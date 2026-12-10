# Computational Verification Suite

This directory contains self-contained C++17 and Python programs that reproduce and verify every computational claim in `paper/paper.tex`.

## Dependencies

- `g++` supporting C++17
- Python 3 with `numpy`, `scipy`, and `sympy`

## Entry Point

From the repository root:

```bash
python3 code/run_all.py
```

## Modules

- `enumerate_components.cpp`: Exact vertex-by-vertex enumeration of Section 3.4 component classes over $\mathbb{Z}[\omega]$ (using `__int128` Faddeev–LeVerrier determinants/adjugates and BFS-guided diagonal-unit equivalence checking). Produces `outputs/components_summary.json` (278,669 nontrivial classes, max 11 vertices).
- `verify_components_alt.py` & `verify_components_alt.cpp`: Independent graph-first enumeration for Section 3.5 ($\rho_D > 0.697$, $u_D \le 14$), cross-checking all 505 graphs and 3,771 `(graph, characteristic polynomial)` pairs.
- `verify_maximality.py`: Exact rational arithmetic verification of Sections 3.1–3.3 and 3.5–3.7 ($a \le 13$, $a = 14$, and $a = 15$), writing `outputs/a13_max_bound.json`, `outputs/a14_twelve_supports.json`, and `outputs/a15_spectral_duals.json`.
- `verify_constructions.py`: Exact verification of $W_7$, $H_{15}$ and $\mathrm{Aut}_{\mu_3}(H_{15})$, nonexistence of $BW(16,10)$ across all three symmetric $(16,6,2)$ designs, $W_{25}$ and $H_{51}$, the order-51 energy/determinant bounds, and all 18 equivalence classes of maximizers. Writes `outputs/bw16_10_nonexistence.json`, `outputs/bw25_16.json`, and `outputs/extremizers_18.json`.
- `verify_orthogonality.cpp`: Independent C++17 verification of Lampio–Östergård's orthogonality bound $M_3(15) = 9$, writing `outputs/orthogonality_m3_15.json`.
