# No Nontrivial Collatz $m$-Cycles for $m \le 122$ via Hybrid 4-Step, 3-Step, and 2-Step $2$-Adic Inverse Launch-Gates

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637571.svg)](https://doi.org/10.5281/zenodo.24637571)

**Author:** Syed Abdur Rehman Ali ([ORCID: 0009-0004-6611-2918](https://orcid.org/0009-0004-6611-2918))  
**Preprint (Zenodo):** https://zenodo.org/records/24637571

## Main Result

Assuming Bařina's (2025) exhaustive verification that every positive integer $n < X_0 = 2^{71}$ converges to $1$, **there is no nontrivial positive integer Collatz ($3n+1$) $m$-cycle for any $m \le 122$**.

This advances the previous unconditional bounds of Simons & de Weger ($m \le 68$, later $75$), Hercher ($m \le 91$, corrigendum 2026), Wang ($m \le 95$, *Integers* 2026), and Alick ($m \le 101$, Lean 4 formalization `justinalick/collatz-m-cycles-101-lean`) by **$+21$ local minima** (and **$+27$** over the latest published journal record), computed on a single consumer **Apple M2 MacBook Air** (8 cores, 16 GB RAM).

### Key Ingredients
1. **Arc-Splitting Theorem ($\Delta = 13$):** Partitions the $m$ local minima by proximity to $x_{\min}$ and eliminates artificial $+\Delta$ penalties on the $r = 1$ arc.
2. **3-Case 2-Adic Step Lemma:** Proves every growing block incurs a drop of at least $2$ bits (ruling out $s_i = 1, h_i \in \{1, 3\}$ via $8 \nmid (3^{t_i} h_i + 1)$).
3. **Hybrid 4-Step, 3-Step, and 2-Step 2-Adic Inverse Launch-Gates ($G_4 + G_3 + G_2$):** Enforces exact 2-adic zero-window vanishing on the compressed odd-multiplier system
   $$2^{t_{i+1}+s_i} h_{i+1} = 3^{t_i} h_i + (2^{s_i} - 1),$$
   compressing 56 consecutive steps from naive growth $\approx 1.11 \times 10^{13}$ down to $L_{56} \le 5{,}144{,}571.136$ (a **$2.16 \times 10^{6}\times$ reduction**).
4. **Analytic 2-Adic Barrier:** Documents why existing 2-adic linear forms in logarithms (Bugeaud–Laurent 1996, Yu 2007) carry a linear-in-$B$ height factor $C_2 (\ln t_i)^2 B(t_i)$ that exceeds the trivial Archimedean bound $\beta L_{\mathrm{cap}}$ and therefore cannot reach the $m \approx 184$ ceiling analytically.

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`paper/main.pdf`](paper/main.pdf) | Standalone 4-page paper (compiled from [`paper/main.tex`](paper/main.tex)) |
| [`lean/CollatzCycles/`](lean/CollatzCycles/) | Zero-dependency Lean 4 (`v4.37.0-rc1`) formalization (7 modules, 0 `sorry`s, standard axioms only) |
| [`verify/launch_gate_4step.c`](verify/launch_gate_4step.c) | Multi-threaded exact 4-Step 2-Adic Inverse Launch-Gate engine ($G_4$) |
| [`verify/launch_gate_3step_iter.c`](verify/launch_gate_3step_iter.c) | Multi-threaded exact 3-Step 2-Adic Inverse Launch-Gate engine ($G_3$) |
| [`verify/launch_gate_fast64.c`](verify/launch_gate_fast64.c) | Branchless 64-bit sliding-window + $f_1$-pruned exact 2-Step Launch-Gate engine ($G_2$) |
| [`verify/launch_gate_l1.c`](verify/launch_gate_l1.c) | Reference L1-streaming $G_2$ engine used for bit-for-bit cross-checking of `launch_gate_fast64.c` |
| [`verify/certify_hybrid_record.py`](verify/certify_hybrid_record.py) | Outward interval-arithmetic (`mpmath.iv`) referee verifier for all $m \le 122$, all $r \in \{1..m\}$, all convergents $j \le 118$, and Laurent's explicit Corollary 2 tail ($k \ge q_{119} > 10^{60}$) |
| [`verify/hybrid_record_certificates.json`](verify/hybrid_record_certificates.json) | Machine-readable certified Launch-Gate chains and $m \le 122$ certificate |

## Certified Launch-Gate Chains

| Chain | Initial $L_{\mathrm{cap}}$ | Gated Steps | Certified Final $L_{\mathrm{end}}$ | Naive Final $L$ |
| :--- | ---: | ---: | ---: | ---: |
| `73.30` hybrid ($2G_4 + 4G_3 + 18G_2$) | `73.300` | `56` | `5,144,571.136` | $\approx 1.1 \times 10^{13}$ |
| `94.00` hybrid ($2G_4 + 3G_3 + 19G_2$) | `94.000` | `55` | `6,437,154.886` | $\approx 9.1 \times 10^{12}$ |
| `110.00` ($21G_2$) | `110.000` | `42` | `1,826,867.037` | $\approx 2.7 \times 10^{10}$ |

## Reproducibility

### 1. Verify the Lean 4 Formalization (0 `sorry`s, standard axioms only)
```bash
cd lean
lake build CollatzCycles
```

### 2. Re-run the Outward-Interval Certification (`mpmath.iv`, ~2 minutes)
```bash
python3 -m pip install mpmath
cd verify
python3 certify_hybrid_record.py
```

### 3. Re-generate the Exact Launch-Gate Chains in C
```bash
cd verify
clang -O3 -march=native -pthread launch_gate_4step.c -lm -o launch_gate_4step
clang -O3 -march=native -pthread launch_gate_3step_iter.c -lm -o launch_gate_3step_iter
clang -O3 -march=native -pthread launch_gate_fast64.c -lm -o launch_gate_fast64

# Example: reproduce the 73.30 hybrid chain (2 x G4 -> 4 x G3 -> 18 x G2)
./launch_gate_4step 73.30 2 8
./launch_gate_3step_iter 196.501528 4 8
./launch_gate_fast64 1283.400961 18 8
```

### Hardware & Environment Used
- **Machine:** Apple MacBook Air (Apple M2, 8-core CPU: 4 performance + 4 efficiency cores, 16 GB unified memory)
- **OS & Compiler:** macOS 27.2.1 (Build 26B131), Apple clang 21.0.0 (`-O3 -march=native -pthread`)
- **Lean 4:** `leanprover/lean4:v4.37.0-rc1`

## Acknowledgments
Assisted by **Gemini Neon** (Google DeepMind) for Lean 4 formalization, C/Python verification engineering, and manuscript preparation. Every structural identity is machine-checked in Lean 4 (`0 sorry`s) and every numerical bound is outward-interval certified (`mpmath.iv`).

## Citation
```bibtex
@misc{ali2026collatz122,
  author       = {Ali, Syed Abdur Rehman},
  title        = {No Nontrivial Collatz $m$-Cycles for $m \le 122$ via Hybrid 4-Step, 3-Step, and 2-Step 2-Adic Inverse Launch-Gates},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24637571},
  url          = {https://doi.org/10.5281/zenodo.24637571}
}
```

## License
MIT License — see [`LICENSE`](LICENSE).
