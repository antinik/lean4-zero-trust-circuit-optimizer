import json
from pathlib import Path

def ast_to_bristol(node: dict, num_vars: int) -> str:
    """Сериализует булево AST-дерево в линейный формат Bristol Fashion."""
    gates = []
    next_wire = num_vars
    memo = {}

    def emit(n: dict) -> int:
        nonlocal next_wire
        key = json.dumps(n, sort_keys=True)
        if key in memo:
            return memo[key]

        op = n["op"]
        if op == "var":
            w = int(n["idx"])
            memo[key] = w
            return w
        if op == "const":
            # Константа через XOR с нулевым проводом или EQW
            w = next_wire
            next_wire += 1
            val = 1 if n["val"] else 0
            gates.append(f"1 1 {val} {w} EQW")
            memo[key] = w
            return w
        if op == "not":
            wa = emit(n["a"])
            w = next_wire
            next_wire += 1
            gates.append(f"1 1 {wa} {w} INV")
            memo[key] = w
            return w
        if op in ("and", "xor"):
            wa = emit(n["a"])
            wb = emit(n["b"])
            w = next_wire
            next_wire += 1
            gates.append(f"2 1 {wa} {wb} {w} {op.upper()}")
            memo[key] = w
            return w
        raise ValueError(f"Неподдерживаемый узел для экспорта в Bristol: {op}")

    out_wire = emit(node)
    if out_wire < num_vars:
        w = next_wire
        next_wire += 1
        gates.append(f"1 1 {out_wire} {w} EQ")

    header = [
        f"{len(gates)} {next_wire}",
        f"1 {num_vars}",
        "1 1",
        ""
    ]
    return "\n".join(header + gates) + "\n"

def export_boolean_artifacts(certs_dir: Path, n_vars: int, opt_ast: dict, metrics: dict) -> tuple[Path, Path]:
    """Сохраняет оптимизированную булеву схему в .json и .bristol."""
    json_path = certs_dir / "optimized_circuit.json"
    bristol_path = certs_dir / "optimized_circuit.bristol"

    payload = {
        "mode": "boolean",
        "num_vars": n_vars,
        "verified_by": "certs/client_cert.olean",
        "metrics": metrics,
        "circuit": opt_ast,
    }
    json_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    bristol_path.write_text(ast_to_bristol(opt_ast, n_vars), encoding="utf-8")
    return json_path, bristol_path

def export_field_artifacts(certs_dir: Path, n_vars: int, field_name: str, prime: int, opt_ast: dict, metrics: dict) -> Path:
    """Сохраняет оптимизированную арифметическую схему в .json."""
    json_path = certs_dir / "optimized_fp_circuit.json"
    payload = {
        "mode": "field",
        "field": str(field_name),
        "modulus": str(prime),
        "num_vars": n_vars,
        "verified_by": "certs/client_fp_cert.olean",
        "metrics": metrics,
        "circuit": opt_ast,
    }
    json_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return json_path
