# Security Auditor Guide — Verifying Proof Certificates (`Init`-Only)

This guide explains how Ethereum L2 and ZK security auditors can independently verify that an optimized circuit produced by this toolchain is 100% functionally equivalent to the original input circuit over the exact target prime field.

## 1. Zero-Trust Threat Model
In standard ZK pipelines, compiler optimization bugs can silently drop constraints (*under-constrained circuits*). Here, **you do not need to trust the Python optimizer (`engine/*.py`)**. The Python engine acts solely as an untrusted witness/candidate generator; **Lean v4.35.0** acts as the sole mathematical arbiter.

## 2. Inspecting the Trusted Computing Base (TCB)
The entire TCB consists of two self-contained files with zero external imports:
1. `core_lean/FieldCircuitCore.lean` (~220 LOC) — Defines exact modular arithmetic `fpAdd` and `fpMul` over \(\mathbb{F}_p = \mathrm{Fin}(p + 1)\) and proves ring identities (`fpMul_left_distrib`, `fpMul_assoc`, `fpMul_comm`).
2. `core_lean/CircuitOptimizerCore.lean` (~160 LOC) — Defines Boolean gate semantics and proves soundness of algebraic simplifications and associativity rotations (`balanceAnd_sound`).

## 3. Auditing a Generated Certificate
When `./run_verify.sh <input.r1cs.json>` runs, it emits `certs/client_fp_cert.lean` containing:
```lean
theorem client_fp_circuit_verified (w : Witness ClientP <num_vars>) :
    clientArithOpt.eval w = clientArithOrig.eval w := by
  have h : optimizeArith clientArithOrig = clientArithOpt := rfl
  rw [← h]
  exact optimizeArith_sound clientArithOrig w

#print axioms client_fp_circuit_verified
```

### Independent Verification Checklist
1. **Verify the prime modulus:** Confirm `ClientP` in `certs/client_fp_cert.lean` equals p - 1 for your target curve (e.g., `BN254` scalar field).
2. **Re-run the Lean kernel directly:**
   ```bash
   lean certs/client_fp_cert.lean
   ```
3. **Audit the axiom footprint:** Confirm the output prints **only** standard Lean foundational axioms:
   ```text
   'PrivateFieldOptimizer.client_fp_circuit_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
   If `sorryAx` or any custom axiom appears, reject the certificate immediately.
