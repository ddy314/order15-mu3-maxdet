# Order-15 third-root determinants in Lean

The target is the upper bound `D₃(15) = 120932352√19` and the exhaustive classification of the eighteen attaining classes under third-root monomial equivalence. The exact squared bound is `B = 2^22 * 3^20 * 19`.

The project proves attainment, pairwise inequivalence of the eighteen representatives, and exhaustiveness for equality cases of energy 105. Extending the classification to every equality case requires the exclusion of the remaining determinant branches.

## Build and audit

The project pins Lean and Mathlib to `v4.33.1`. The manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. With elan and Git installed, run from the project directory.

```sh
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get Mathlib.Algebra.QuadraticAlgebra.Basic Mathlib.Analysis.Matrix.Order Mathlib.Tactic.NoncommRing Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.SpecialFunctions.Sqrt Mathlib.Algebra.Order.Chebyshev Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith Mathlib.LinearAlgebra.Matrix.Block Mathlib.Analysis.MeanInequalities Mathlib.Algebra.Polynomial.Roots Mathlib.LinearAlgebra.Matrix.ToLinearEquiv Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.LinearAlgebra.Matrix.Gershgorin
lake build
lake env lean Det15/Audit.lean
```

`Det15/Audit.lean` rejects any dependency outside `propext`, `Classical.choice`, and `Quot.sound`. The listed finite calculations use kernel reduction. The audit covers 166 declarations. [Earlier stage archive](docs/stage-2026-12-09.md)

## Sources and theorem correspondence

The public arXiv v1 contains the upper bound and an extremizer. The local upstream checkout at commit `a65119536b56c24080b0994f386100e6cee77564` also includes the later equality-classification manuscript and replay programs. The equality relation for the eighteen classes permits independent row and column permutations and multiplication by third roots. Transposition and complex conjugation are separate operations in this count. [arXiv:2610.40679v1](https://arxiv.org/html/2610.40679v1) [Research continuation and exact data](https://github.com/ddy314/order15-mu3-maxdet/tree/a65119536b56c24080b0994f386100e6cee77564)

| Source | Lean declarations | Coverage |
| --- | --- | --- |
| v1 Theorem 1.1 and Appendix A | `complex_upper_bound_iff`, `complex_attaining_iff`, `paperWitness_complex_attains` | The exact exponent model expresses the complex upper bound and equality. The witness attains the stated value. |
| v1 §2.2 and continuation Appendix E | `OrthogonalCapacity.normalize_three`, `OrthogonalCapacity.witness_orthogonal`, `OrthogonalCapacity.reducedCaseCheck_four`, `OrthogonalCapacity.orthogonal_rows_card_le_nine_of_reducedCases123` | Nine orthogonal rows exist. The kernel excludes types 0 and 4 of the normalized triple. The capacity-nine theorem takes the three remaining Boolean checks as hypotheses. |
| v1 §§2.3 and 4, continuation Appendix D | `high_energy_excluded`, `energy_seventytwo_excluded`, `at_least_witness_mem_inclusive_shells` | The determinant threshold `B ≤ squaredDet H` leaves the 21 energies below. Capacity nine would also exclude 78 and 87 by `at_least_witness_mem_shells_of_capacity_nine`. |
| v1 §§3.1–3.3 | `competitive_exists_colour_fibre_thirteen`, `det_le_block_schur`, `det_le_two_hub_schur`, `det_le_of_fourth_moment`, `bipartite_component_below_threshold` | At the inclusive threshold, some colour fibre has at least thirteen vertices. The size-11 and size-12 exclusions use the energy budget and a diagonal Schur bound. They are independent of the capacity and component census. |
| v1 §§3.3 and 4.1 | `gram_component_in_quotient_catalogue`, `componentQuotientCatalogue_pairwise`, `componentBucketCatalogue_eq`, `exists_component_partition`, `det_eq_prod_componentBlocks` | Ordered enumeration and permutation/switching quotienting have Lean coverage proofs. Block decomposition preserves the assembly determinant and characteristic polynomial. Weight-five ordered counts are checked. Full-budget concrete computations and their connection to shell exclusion remain open. |
| Section 3, majority orders 11–13 | `small_colour_frontier_assembly_bound`, `small_colour_assembly_excludes_threshold` | The kernel checks exact rational one-sided bounds for assemblies from the 91 supplied profiles under the size, energy and independence budgets. The Schur theorem takes actual component coverage and the spectral and determinant bounds as hypotheses. |
| v1 §3.4, continuation Appendix D | `spectral_rectangle_of_common_factor`, `gram_block_spectral_rectangle`, `no_equal_height_eigenvectors`, `gram_defect_nonsingular_of_attaining` | Spectral and arithmetic tests are verified. A common characteristic factor with coprime cofactors gives a spectral rectangle certificate. |
| Section 3, triangle obstruction | `no_triangle_plus_six_pairs`, `weightedTriangle_det_of_charpoly` | Both supports cannot be `K₃ ⊔ 6K₂` with unit defect edge labels and triangle spectrum `1, 1, −2`. The proof allows separate row and column permutations and arbitrary unit labels. |
| Section 3, majority order 14 | `competitive_pure_or_single_minority_both`, `majority_opposite_isolates_le_one_of_full_rank` | Excluding order 13 on both sides leaves equal colour types. A row isolate and a full-rank union of majority components on at least seven vertices limit the opposite majority support to at most one isolate. |
| Section 3, seven-pair majority and continuation Appendices D and F | `single_minority_matching_complete`, `global_order_fifteen_of_matching_coverage`, `attaining_105_paired` | At the inclusive threshold, a single-minority Gram with seven disjoint nonzero majority edges has determinant `B`, energy 105 and belongs to a listed class. The global results follow if every threshold matrix has this support on at least one side. |
| Continuation Appendix F | `attainingMatrices_attain`, `attainingMatrices_inequivalent` | All eighteen representatives attain `B` and belong to distinct monomial classes. The kernel checks Fano row coverage, forward compatibility, and the 141 stored monomial witnesses. `friendship_factor_complete` classifies every factor of the canonical friendship Gram. `attaining_105_complete` classifies all energy-105 matrices attaining `B`. |
| Section 4 | `exists_bh3`, `exists_bh6`, `complete_orthogonal_rows`, `energy_gap_no_butson` | Explicit Butson matrices exist at orders 3 and 6. At positive orders divisible by three, all but one mutually orthogonal third-root rows imply existence of a Butson matrix. If none exists, the energy is at least $\min(9n/2,\ 3n+9\sqrt{2n}-21)$. |
| Balanced weighing matrices | `weighing7_orth`, `zeroIncidence7_design`, `weighing25_orth_left`, `weighing25_orth_right`, `support25_balanced_left`, `support25_balanced_right`, `zeroIncidence25_design` | The explicit weighing matrices have weights 4 and 16. Lean checks their orthogonality and the stated incidence and support identities. |

```text
78, 81, 87, 90, 96, 99, 105, 108, 114, 117, 123,
126, 132, 135, 141, 144, 150, 153, 159, 162, 168
```

## Certificate generators and measurements

Run from `lean/`. The two generators accept an output path so the checked-in tables can be compared with fresh output.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror scripts/explore_orthogonality_replay.cpp -o .lake/explore_orthogonality_replay
.lake/explore_orthogonality_replay .lake/CapacityReplayData.generated.lean
cmp Det15/CapacityReplayData.lean .lake/CapacityReplayData.generated.lean
python3 scripts/compare_maxdet_replays.py --lean-output .lake/ColourAssemblyData.generated.lean
cmp Det15/ColourAssemblyData.lean .lake/ColourAssemblyData.generated.lean
```

The C++ explorer runs bitset clique search with greedy colour pruning and measures the additional stabilizer search. For type 4, Lean verifies that the generated list is the complete candidate pool and replays the reduced case in 27 chunks. The explorer reports the following search counts.

| Triple type | Candidates | First roots | Accepted second roots | Search nodes |
| --- | ---: | ---: | ---: | ---: |
| 1 | 5184 | 9 | 1347 | 114085 |
| 2 | 5022 | 47 | 6699 | 479657 |
| 3 | 4644 | 148 | 33804 | 619980 |
| 4 | 1764 | 81 | 3708 | 3708 |

The Python profiler reads the census at `../code/bin/components_all.tsv`. The weight and determinant cuts retain 5488 of 278669 entries and group them into 91 profiles. With the per-component integer spectral upper bounds, the profiler finds 0 survivors among 14, 54 and 895 assemblies of orders 11, 12 and 13, respectively, and 23 survivors among 7178 assemblies of order 14. The kernel replays the bounds for orders 11–13 given the profiles. The census enters the formal proof only through the explicit component coverage hypothesis.

## Open Lean interfaces

- `OrthogonalCapacity.reducedCaseCheck` for types 1, 2 and 3. The C++ explorer verifies these cases outside Lean. The unconditional capacity bound, and its exclusion of energies 78 and 87 through `at_least_witness_mem_shells_of_capacity_nine`, still require those three kernel certificates. [Independent C++ verifier](../code/verify_orthogonality.cpp)
- The global order-15 determinant inequalities. At majority order 13, the component coverage, spectral and independence hypotheses for the numerical assembly bound still need proofs for actual Grams. For majority order 14 the nonmatching cases still require isolate and component exclusions. For pure colour, the triangle obstruction proves the last manuscript case given that support and spectrum. The reduction to that case still requires the two-sided component and rational dual certificates. The unconditional determinant bounds and exhaustive equality classification remain open in Lean.
