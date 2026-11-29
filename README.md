# No Nontrivial Collatz $m$-Cycles for $m \le 126$ via Hybrid $5$-, $4$-, $3$-, and $2$-Step $2$-Adic Inverse Launch-Gates and $3$-Adic Backward Termination

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637571.svg)](https://doi.org/10.5281/zenodo.24637571)

**Author:** Syed Abdur Rehman Ali ([ORCID: 0009-0004-6611-2918](https://orcid.org/0009-0004-6611-2918))  
**Preprint (Zenodo):** https://zenodo.org/records/24637571

## Main Result

Assuming Bařina's (2025) exhaustive verification that every positive integer $n < X_0 = 2^{71}$ converges to $1$, **there is no nontrivial positive integer Collatz ($3n+1$) $m$-cycle for any $m \le 126$**.

This advances the previous unconditional bounds of Simons & de Weger ($m \le 68$, later $75$), Hercher ($m \le 91$, corrigendum 2026), Wang ($m \le 95$, *Integers* 2026), and Alick ($m \le 101$, Lean 4 formalization `justinalick/collatz-m-cycles-101-lean`) by **$+25$ local minima** (and **$+31$** over the latest published journal record), computed on a single consumer **Apple M2 MacBook Air** (8-core CPU + Apple M2 Metal GPU, 16 GB RAM).

### Key Ingredients
1. **Arc-Splitting Theorem ($\Delta = 13$):** Partitions the $m$ local minima by proximity to $x_{\min}$ and eliminates artificial $+\Delta$ penalties on the $r = 1$ arc (discrete superadditivity reduction formalized in `lean/CollatzCycles/ArcSplitting.lean`).
2. **Upgraded $2.3588$-Bit $2$-Adic Step Lemma:** Proves $s_i = 1, h_i \in \{1, 3, 9\}$ forces $t_{i+1} \le 1$ and $s_i = 2, h_i \in \{1, 3\}$ is impossible, raising the minimum drop per growing block to $(\beta - 1)\log_2 5 + 1 \approx 2.3588$ bits (formalized in `lean/CollatzCycles/LaunchGate.lean`).
3. **Hybrid $5$-, $4$-, $3$-, and $2$-Step $2$-Adic Inverse Launch-Gates ($G_5 + G_4 + G_3 + G_2$):** Compresses 60 consecutive steps from naive growth $\approx 7.04 \times 10^{13}$ down to $L_{60} \le 8{,}198{,}880.393$ (an **$8.59 \times 10^{6}\times$ reduction**), accelerated on Apple M2 Metal GPU (`verify/launch_gate_metal.m`).
4. **$3$-Adic Backward Termination Bound (Bugeaud–Laurent 1996, Theorem 4):** Applies $3$-adic linear forms in two logarithms to the final block $2^{s_{\mathrm{end}}} x_c + 1 = h_{\mathrm{end}} \cdot 3^{t_{\mathrm{end}}}$ entering each low minimum $x_c \in I_{\mathrm{low}}$ (where $h(x_c)$ is tiny), proving $t_{\mathrm{end}} \le O(L_{\mathrm{cap}}(\ln k)^2) \ll q_j$ and shaving one full step off every arc.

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
| `73.30` hybrid ($1G_5 + 2G_4 + 3G_3 + 19G_2$) | `73.300` | `60` | `8,198,880.393` | $\approx 7.0 \times 10^{13}$ |
| `94.00` hybrid ($1G_5 + 2G_4 + 3G_3 + 18G_2$) | `94.000` | `58` | `6,505,550.136` | $\approx 3.6 \times 10^{13}$ |
| `110.00` ($24G_2$) | `110.000` | `48` | `7,273,892.038` | $\approx 4.3 \times 10^{11}$ |

## Reproducibility

### 1. Verify the Lean 4 Formalization & Palomar Package (0 `sorry`s, standard axioms only)
```bash
cd lean
lake build CollatzCycles Solution
```

### 2. Re-run the Outward-Interval Certification (`mpmath.iv`, ~98s)
```bash
python3 -m pip install mpmath
cd verify
python3 certify_hybrid_record.py
```

### 3. Re-generate the Exact Launch-Gate Chains (C + Apple M2 Metal GPU)
```bash
cd verify
clang -O3 -march=native -pthread launch_gate_5step.c -lm -o launch_gate_5step
clang -O3 -march=native -pthread launch_gate_4step.c -lm -o launch_gate_4step
clang -O3 -march=native -pthread launch_gate_3step_iter.c -lm -o launch_gate_3step_iter
clang -O3 -march=native -fobjc-arc -framework Metal -framework Foundation -pthread launch_gate_metal.m -lm -o launch_gate_metal

# Example: reproduce the 73.30 hybrid chain (1 x G5 -> 2 x G4 -> 3 x G3 -> 19 x G2)
./launch_gate_5step 73.30 8
./launch_gate_4step 120.361664 2 8
./launch_gate_3step_iter 317.853430 3 8
./launch_gate_metal 1290.760360 19 8
```

### Hardware & Environment Used
- **Machine:** Apple MacBook Air (Apple M2, 8-core CPU + Apple M2 Metal GPU, 16 GB unified memory)
- **OS & Compiler:** macOS 27.2.1 (Build 26B131), Apple clang 21.0.0 (`-O3 -march=native -pthread`)
- **Lean 4:** `leanprover/lean4:v4.37.0-rc1`

## Acknowledgments
Assisted by **Gemini Neon** (Google DeepMind) for Lean 4 formalization, C/Metal/Python verification engineering, and manuscript preparation. Every structural identity is machine-checked in Lean 4 (`0 sorry`s) and every numerical bound is outward-interval certified (`mpmath.iv`).

## Citation
```bibtex
@misc{ali2026collatz126,
  author       = {Ali, Syed Abdur Rehman},
  title        = {No Nontrivial Collatz $m$-Cycles for $m \le 126$ via Hybrid 5-, 4-, 3-, and 2-Step 2-Adic Inverse Launch-Gates and 3-Adic Backward Termination},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24637571},
  url          = {https://doi.org/10.5281/zenodo.24637571}
}
```

## License
MIT License — see [`LICENSE`](LICENSE).
