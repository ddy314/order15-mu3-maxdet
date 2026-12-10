# Maximal Determinants of Order 15 over the Third Roots of Unity

This repository accompanies the paper *"The maximal determinant of order 15 over the third roots of unity"* ([paper/paper.tex](paper/paper.tex)) and contains:

1. **`paper/`** — the LaTeX manuscript (`paper/paper.tex`).
2. **`code/`** — self-contained C++17 and Python programs reproducing every computational claim in the paper from scratch.
3. **`outputs/`** — structured JSON outputs of those computations (component summaries, rational maximality certificates, balanced weighing constructions and nonexistence proofs, orthogonality capacity bounds, and all 18 equivalence classes of maximizers).
4. **`lean/`** — Lean 4 / Mathlib formalization (`leanprover/lean4:v4.33.1`); see [`lean/README.md`](lean/README.md) for verified theorems, axiom audits, and remaining open interfaces.

## Quick Verification

Requirements: `g++` (C++17), Python 3 (`numpy`, `scipy`, `sympy`), and `pdflatex` (for building the paper).

```bash
# Reproduce all computational results and regenerate outputs/
make verify

# Build paper/paper.pdf
make paper

# Check the Lean 4 formalization and axiom audit
make lean
```

## Contents

### Computational Verifiers (`code/`)

- `code/run_all.py` — single entry point running all verifiers below and writing `outputs/verification_record.json`.
- `code/enumerate_components.cpp` — exact vertex-by-vertex enumeration of Section 3.4 Hermitian component classes over $\mathbb{Z}[\omega]$ (using `__int128` arithmetic and diagonal $\pm\mu_3$ canonicalization).
- `code/verify_components_alt.cpp` & `code/verify_components_alt.py` — independent graph-first enumeration for Section 3.5 ($\rho_D > 0.697$, $u_D \le 14$) cross-checking the component catalogue.
- `code/verify_maximality.py` — exact rational verification of Sections 3.1–3.3 and 3.5–3.7 ($a \le 13$, $a = 14$, $a = 15$ isolate elimination, and rational dual certificates for equal-spectrum pairs).
- `code/verify_constructions.py` — verification of $W_7$, $H_{15}$ and $\mathrm{Aut}_{\mu_3}(H_{15})$, exhaustive nonexistence of $BW(16,10)$ across all symmetric $(16,6,2)$ designs, $BW(25,16)$ / $H_{51}$, order-51 determinant bounds, and all 18 equivalence classes of order-15 maximizers.
- `code/verify_orthogonality.cpp` — independent C++17 verification of Lampio–Östergård's orthogonality bound $M_3(15) = 9$.

### Structured Outputs (`outputs/`)

- `outputs/components_summary.json` — counts and vertex-order breakdown of all 278,669 nontrivial Hermitian component classes (maximum order 11).
- `outputs/a13_max_bound.json` — Section 3.5 $a \le 13$ certified eigenvalue bounds and global maximum ($4K_2 \sqcup 5K_1$ at $a = 13$).
- `outputs/a14_twelve_supports.json` — the $7K_2$ boundary case and exact list of all 12 supports on 14 vertices exceeding $B$.
- `outputs/a15_spectral_duals.json` — Section 3.7 isolate elimination, 20 no-isolate assemblies, rational LP dual certificates for 21 of 22 equal-spectrum pairs, and the unique surviving pair $K_3 \sqcup 6K_2$ (ruled out by Lemma 3.9).
- `outputs/bw16_10_nonexistence.json` — from-scratch classification of the 3 symmetric $(16,6,2)$ designs and proof that none admits a $BW(16,10)$ signing.
- `outputs/bw25_16.json` — explicit $BW(25,16)$, resulting $H_{51}$ (`|det H_51|^2 = 48^25 54^24 2604`), and order-51 energy/determinant bounds.
- `outputs/extremizers_18.json` — explicit 18 equivalence-class representatives over $\mu_3$, triple-moment signatures, and automorphism-group orders ($2 \times 1008$, $8 \times 144$, $8 \times 36$).
- `outputs/orthogonality_m3_15.json` — case-by-case C++ verification of $M_3(15) = 9$.
- `outputs/verification_record.json` — full run record and timings produced by `python3 code/run_all.py`.
