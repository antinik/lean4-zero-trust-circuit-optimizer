import json
import subprocess
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from parsers import load_circuit_spec
from exporter import export_boolean_artifacts, export_field_artifacts

FIELD_PRESETS = {
    "bn254": 21888242871839275222246405745257275088548364400416034343698204186575808495617,
    "goldilocks": 18446744069414584321,
    "babybear": 2013265921,
}

# --- BOOLEAN MODE ---
def to_lean_gate(node):
    op = node["op"]
    if op == "const":
        return f"(.const {'true' if node['val'] else 'false'})"
    if op == "var":
        return f"(.var ⟨{node['idx']}, by decide⟩)"
    if op == "not":
        return f"(.not {to_lean_gate(node['a'])})"
    if op in ("and", "xor"):
        return f"(.{op} {to_lean_gate(node['a'])} {to_lean_gate(node['b'])})"
    raise ValueError(f"Unknown boolean op: {op}")

def bool_metrics(node):
    op = node["op"]
    if op in ("const", "var"):
        return 0, 0
    if op == "not":
        return bool_metrics(node["a"])
    da, ca = bool_metrics(node["a"])
    db, cb = bool_metrics(node["b"])
    if op == "and":
        return max(da, db) + 1, ca + cb + 1
    return max(da, db), ca + cb

def optimize_bool(node):
    op = node["op"]
    if op in ("const", "var"):
        return node
    if op == "not":
        a = optimize_bool(node["a"])
        if a["op"] == "const":
            return {"op": "const", "val": not a["val"]}
        if a["op"] == "not":
            return a["a"]
        return {"op": "not", "a": a}
    if op == "and":
        a, b = optimize_bool(node["a"]), optimize_bool(node["b"])
        if (a["op"] == "const" and not a["val"]) or (b["op"] == "const" and not b["val"]):
            return {"op": "const", "val": False}
        if a["op"] == "const" and a["val"]:
            return b
        if b["op"] == "const" and b["val"]:
            return a
        if a["op"] == "and":
            a1, a2 = a["a"], a["b"]
            if bool_metrics(a1)[0] > bool_metrics(b)[0]:
                return {"op": "and", "a": a1, "b": {"op": "and", "a": a2, "b": b}}
            return {"op": "and", "a": a, "b": b}
        if b["op"] == "and":
            b1, b2 = b["a"], b["b"]
            if bool_metrics(b2)[0] > bool_metrics(a)[0]:
                return {"op": "and", "a": {"op": "and", "a": a, "b": b1}, "b": b2}
            return {"op": "and", "a": a, "b": b}
        return {"op": "and", "a": a, "b": b}
    if op == "xor":
        a, b = optimize_bool(node["a"]), optimize_bool(node["b"])
        if a["op"] == "const" and not a["val"]:
            return b
        if b["op"] == "const" and not b["val"]:
            return a
        if a["op"] == "const" and a["val"]:
            return optimize_bool({"op": "not", "a": b})
        if b["op"] == "const" and b["val"]:
            return optimize_bool({"op": "not", "a": a})
        if a["op"] == "and" and b["op"] == "and":
            a1, a2, b1, b2 = a["a"], a["b"], b["a"], b["b"]
            if a1 == b1:
                return {"op": "and", "a": a1, "b": {"op": "xor", "a": a2, "b": b2}}
            if a1 == b2:
                return {"op": "and", "a": a1, "b": {"op": "xor", "a": a2, "b": b1}}
            if a2 == b1:
                return {"op": "and", "a": a2, "b": {"op": "xor", "a": a1, "b": b2}}
            if a2 == b2:
                return {"op": "and", "a": a2, "b": {"op": "xor", "a": a1, "b": b1}}
        return {"op": "xor", "a": a, "b": b}
    raise ValueError(f"Unknown boolean op: {op}")

# --- FINITE FIELD F_p (R1CS) MODE ---
def to_lean_arith(node, p_minus_1):
    op = node["op"]
    if op == "const":
        val = int(node["val"]) % (p_minus_1 + 1)
        return f"(.const ⟨{val}, by decide⟩)"
    if op == "var":
        return f"(.var ⟨{node['idx']}, by decide⟩)"
    if op in ("add", "mul"):
        return f"(.{op} {to_lean_arith(node['a'], p_minus_1)} {to_lean_arith(node['b'], p_minus_1)})"
    raise ValueError(f"Unknown field op: {op}")

def arith_metrics(node):
    op = node["op"]
    if op in ("const", "var"):
        return 0, 0
    da, ca = arith_metrics(node["a"])
    db, cb = arith_metrics(node["b"])
    if op == "add":
        return max(da, db), ca + cb
    if op == "mul":
        return max(da, db) + 1, ca + cb + 1
    raise ValueError(f"Unknown field op: {op}")

def optimize_arith(node, prime):
    op = node["op"]
    if op == "const":
        return {"op": "const", "val": int(node["val"]) % prime}
    if op == "var":
        return node
    if op == "add":
        a, b = optimize_arith(node["a"], prime), optimize_arith(node["b"], prime)
        if a["op"] == "const" and a["val"] == 0:
            return b
        if b["op"] == "const" and b["val"] == 0:
            return a
        if a["op"] == "mul" and b["op"] == "mul":
            a1, a2, b1, b2 = a["a"], a["b"], b["a"], b["b"]
            if a1 == b1:
                return {"op": "mul", "a": a1, "b": {"op": "add", "a": a2, "b": b2}}
            if a1 == b2:
                return {"op": "mul", "a": a1, "b": {"op": "add", "a": a2, "b": b1}}
            if a2 == b1:
                return {"op": "mul", "a": a2, "b": {"op": "add", "a": a1, "b": b2}}
            if a2 == b2:
                return {"op": "mul", "a": a2, "b": {"op": "add", "a": a1, "b": b1}}
        return {"op": "add", "a": a, "b": b}
    if op == "mul":
        a, b = optimize_arith(node["a"], prime), optimize_arith(node["b"], prime)
        if (a["op"] == "const" and a["val"] == 0) or (b["op"] == "const" and b["val"] == 0):
            return {"op": "const", "val": 0}
        if a["op"] == "const" and a["val"] == 1:
            return b
        if b["op"] == "const" and b["val"] == 1:
            return a
        if a["op"] == "mul":
            a1, a2 = a["a"], a["b"]
            if arith_metrics(a1)[0] > arith_metrics(b)[0]:
                return {"op": "mul", "a": a1, "b": {"op": "mul", "a": a2, "b": b}}
            return {"op": "mul", "a": a, "b": b}
        if b["op"] == "mul":
            b1, b2 = b["a"], b["b"]
            if arith_metrics(b2)[0] > arith_metrics(a)[0]:
                return {"op": "mul", "a": {"op": "mul", "a": a, "b": b1}, "b": b2}
            return {"op": "mul", "a": a, "b": b}
        return {"op": "mul", "a": a, "b": b}
    raise ValueError(f"Unknown field op: {op}")

def run_boolean(spec, root):
    n_vars = spec["num_vars"]
    orig = spec["circuit"]
    opt = orig
    for _ in range(bool_metrics(orig)[1] + 2):
        nxt = optimize_bool(opt)
        if nxt == opt:
            break
        opt = nxt
    d_orig, c_orig = bool_metrics(orig)
    d_opt, c_opt = bool_metrics(opt)

    core_code = (root / "core_lean" / "CircuitOptimizerCore.lean").read_text(encoding="utf-8")
    core_code = core_code.replace("end PrivateCircuitOptimizer", "").replace("#print axioms optimize_sound", "")

    cert_lean = f"""{core_code}
def clientOrig : Gate {n_vars} := {to_lean_gate(orig)}
def clientOpt  : Gate {n_vars} := {to_lean_gate(opt)}

theorem client_circuit_verified (x : Env {n_vars}) :
    clientOpt.eval x = clientOrig.eval x := by
  have h : optimize clientOrig = clientOpt := rfl
  rw [← h]
  exact optimize_sound clientOrig x

#print axioms client_circuit_verified
end PrivateCircuitOptimizer
"""
    out_lean = root / "certs" / "client_cert.lean"
    out_olean = root / "certs" / "client_cert.olean"
    out_lean.write_text(cert_lean, encoding="utf-8")

    res = subprocess.run(["lean", "-o", str(out_olean), str(out_lean)], capture_output=True, text=True)
    if res.returncode != 0:
        print("LEAN VERIFICATION FAILED:\n", res.stderr)
        sys.exit(1)

    opt_json, opt_bristol = export_boolean_artifacts(
        root / "certs", n_vars, opt,
        {"orig_mulDepth": d_orig, "opt_mulDepth": d_opt, "orig_andCount": c_orig, "opt_andCount": c_opt}
    )
    print(f"=== BOOLEAN CERTIFICATE GENERATED: {out_olean} ===")
    print(f"Exported JSON    -> {opt_json}")
    print(f"Exported Bristol -> {opt_bristol}")
    print(f"Original  -> mulDepth: {d_orig}, AND-gates: {c_orig}")
    print(f"Optimized -> mulDepth: {d_opt}, AND-gates: {c_opt}")
    print(res.stdout.strip())

def run_field(spec, root):
    n_vars = spec["num_vars"]
    field_spec = spec.get("field", "bn254")
    prime = FIELD_PRESETS[field_spec.lower()] if isinstance(field_spec, str) else int(field_spec)
    p_minus_1 = prime - 1

    orig = spec["circuit"]
    opt = orig
    for _ in range(arith_metrics(orig)[1] + 2):
        nxt = optimize_arith(opt, prime)
        if nxt == opt:
            break
        opt = nxt
    d_orig, r1cs_orig = arith_metrics(orig)
    d_opt, r1cs_opt = arith_metrics(opt)

    core_code = (root / "core_lean" / "FieldCircuitCore.lean").read_text(encoding="utf-8")
    core_code = core_code.replace("end PrivateFieldOptimizer", "").replace("#print axioms optimizeArith_sound", "")

    cert_lean = f"""{core_code}
abbrev ClientP : Nat := {p_minus_1}

def clientArithOrig : ArithGate ClientP {n_vars} := {to_lean_arith(orig, p_minus_1)}
def clientArithOpt  : ArithGate ClientP {n_vars} := {to_lean_arith(opt, p_minus_1)}

theorem client_fp_circuit_verified (w : Witness ClientP {n_vars}) :
    clientArithOpt.eval w = clientArithOrig.eval w := by
  have h : optimizeArith clientArithOrig = clientArithOpt := rfl
  rw [← h]
  exact optimizeArith_sound clientArithOrig w

#print axioms client_fp_circuit_verified
end PrivateFieldOptimizer
"""
    out_lean = root / "certs" / "client_fp_cert.lean"
    out_olean = root / "certs" / "client_fp_cert.olean"
    out_lean.write_text(cert_lean, encoding="utf-8")

    res = subprocess.run(["lean", "-o", str(out_olean), str(out_lean)], capture_output=True, text=True)
    if res.returncode != 0:
        print("LEAN F_p VERIFICATION FAILED:\n", res.stdout, res.stderr)
        sys.exit(1)

    opt_fp_json = export_field_artifacts(
        root / "certs", n_vars, field_spec, prime, opt,
        {"orig_mulDepth": d_orig, "opt_mulDepth": d_opt, "orig_r1cs": r1cs_orig, "opt_r1cs": r1cs_opt}
    )
    print(f"=== FINITE-FIELD (F_p) R1CS CERTIFICATE GENERATED: {out_olean} ===")
    print(f"Exported JSON -> {opt_fp_json}")
    print(f"Field     -> {field_spec} (modulus = {prime})")
    print(f"Original  -> mulDepth: {d_orig}, R1CS quadratic constraints: {r1cs_orig}")
    print(f"Optimized -> mulDepth: {d_opt}, R1CS quadratic constraints: {r1cs_opt}")
    print(res.stdout.strip())

def main():
    spec = load_circuit_spec(Path(sys.argv[1]))
    root = Path(__file__).resolve().parent.parent
    mode = spec.get("mode", "boolean")
    if mode == "field":
        run_field(spec, root)
    else:
        run_boolean(spec, root)

if __name__ == "__main__":
    main()
