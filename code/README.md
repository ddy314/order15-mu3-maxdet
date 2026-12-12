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


## Reproducing the proof at equality

Run the entry point with Python assertions enabled. For each component the census records its size, edge weight, determinant, independence number, leaf flag, characteristic polynomial and Eisenstein labels in `bin/components_all.tsv`. The determinant cut uses the inclusive integer comparison with `B/3^15 = 19365101568`. Adding a vertex is tested by a scalar Schur complement. The hash only selects a bucket for exact switching and permutation comparisons.

At order 14 the search retains the isolate count and singularity of each component during pruning. Increasing the determinant and the upper bound on the largest eigenvalue can only increase the one-sided estimate. The twelve exceptional supports each have a witness with a certified lower estimate above the threshold. Every pair of these supports violates the isolate rank bound.

At order 15 an isolate on one side restricts the other side to singular components without leaves, with any number of isolates including zero. For the isolate-free case, [verify_rectangles.py](verify_rectangles.py) reads the component polynomials from [the assembly list](../outputs/a15_spectral_duals.json). For a degree-`k` defect polynomial `f`, the Gram polynomial is `3^k f((X-15)/3)`. For each pair of unions it computes the monic gcd of their Gram polynomials. The negative of the next-to-leading coefficient is the available spectral mass, with zero for a constant gcd. A mass smaller than the rectangle area excludes the pair. [The output](../outputs/a15_rectangles.json) uses zero-based component indices into the assembly list. The linear programming calculation is a separate cross-check. All exclusions from it use exact arithmetic.

The regular run compares the generated Lean source byte for byte. To update that source after a deliberate change to the census or generator, run `python3 code/verify_rectangles.py --write-lean` followed by `make lean`.

For Section 3.8, [verify_equality.py](verify_equality.py) uses the [Fano search generator](../lean/scripts/generate_fano_factors.py). It checks that the orientation constraints form a spanning tree, reconstructs every normalized matrix and tests the row and column permutations on all entries. Finally it compares the representatives and their conjugates with the [published matrices](../outputs/extremizers_18.json). The Lean replay checks the same classification independently of the Python enumeration.
