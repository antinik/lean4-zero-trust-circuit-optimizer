# Zero-Trust ZK-R1CS & FHE Circuit Optimizer in Pure Lean 4 (`Init`-Only)

A zero-dependency, formally verified circuit optimizer and mathematical proof-certificate generator for Zero-Knowledge (`snarkjs` / `circom` R1CS) and Fully Homomorphic Encryption (FHE / Bristol Fashion) pipelines.

Built strictly on **Lean v4.35.0 (`Init`-only)** — zero Mathlib, zero external libraries, zero `sorryAx`, and zero compiler warnings.

## Key Features
- **Minimal Trusted Computing Base (~300 LOC):** The entire formal verification kernel (`FieldCircuitCore.lean` and `CircuitOptimizerCore.lean`) relies only on Lean 4's core `Init` library, allowing security auditors to inspect the complete mathematical kernel in under 15 minutes.
- **Cryptographically Sound R1CS Optimization (`BN254`, `Goldilocks`, `BabyBear`):**
  - Parses native JSON and multi-constraint `snarkjs` R1CS JSON (`snarkjs r1cs export json`).
  - Performs distributive factoring and Schwartz–Zippel multi-constraint folding to reduce quadratic constraints without introducing under-constrained vulnerabilities.
- **FHE Multiplicative Depth Compression (`mulDepth`):**
  - Rebalances deep multiplication trees from O(N) to \(O(\log N)\) multiplicative depth using formally verified associativity lemmas (`fpMul_assoc`, `Bool.and_assoc`).
- **Standalone `.olean` Proof Certificates:**
  - Every optimization pass emits a self-contained Lean 4 theorem (`client_fp_circuit_verified` / `client_circuit_verified`) compiled into an `.olean` certificate verified via `#print axioms`.

## Repository Structure
```text
├── core_lean/
│   ├── FieldCircuitCore.lean       # Finite-field F_p (BN254, Goldilocks, BabyBear) verification kernel
│   └── CircuitOptimizerCore.lean   # Boolean / FHE multiplicative depth balancing kernel
├── engine/
│   ├── certify.py                  # Optimization pass + Lean 4 certificate compiler
│   ├── parsers.py                  # snarkjs R1CS JSON & Bristol Fashion parsers
│   └── exporter.py                 # Optimized JSON & Bristol Fashion circuit exporter
├── examples/                       # Sample BN254 R1CS, Goldilocks CKKS, and Bristol Fashion circuits
└── run_verify.sh                   # Autonomous end-to-end verification & axiom-audit script
```

## Quick Start (Autonomous Local Verification)

### Prerequisites
- **Lean v4.35.0** (`lean` available in `PATH`)
- **Python 3.10+** (standard library only, no `pip` dependencies)

### Run Optimization & Formal Verification
1. **Verify an Ethereum `snarkjs` R1CS JSON circuit over `BN254`:**
   ```bash
   ./run_verify.sh examples/eth_bn254_gadget.json
   ```
2. **Verify an FHE Boolean circuit with `mulDepth` tree rebalancing:**
   ```bash
   ./run_verify.sh examples/demo_fhe_depth.json
   ```

### Output Artifacts (`certs/`)
- `certs/client_fp_cert.lean` & `certs/client_fp_cert.olean` — Machine-checked Lean 4 equivalence proof.
- `certs/optimized_fp_circuit.json` — Optimized circuit ready for downstream proving systems.

## License
This project is licensed under the MIT License - see the [LICENSE](LICENSE) file for details.
