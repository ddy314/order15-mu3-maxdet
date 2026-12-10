import Det15.Classification
import Det15.Shells
import Det15.Support
import Det15.Triangle
import Det15.GramComponents
import Det15.ComponentCertificates
import Det15.MixedLow
import Det15.IsolateFrame
import Det15.OneSided
import Det15.MixedFrame
import Det15.DualCertificate
import Det15.SpectralSupport
import Det15.PosSemidefCertificate
import Det15.EqualityBoundary
import Det15.CapacityCuts
import Det15.SpectralHeight
import Det15.SpectralRectangle
import Det15.OrthogonalCapacity
import Det15.MatchingHub
import Det15.EqualityCompletion
import Det15.ComponentBuckets
import Det15.ComponentAssembly
import Det15.BipartiteComponent
import Det15.MomentBound
import Det15.ColourSchur
import Det15.PureSmallShells
import Det15.InertTwo
import Det15.SpokeNormalization
import Det15.TwoHub
import Det15.ColourRank
import Det15.PureEightyone
import Det15.FanoFactorReplay

namespace Det15

open Finset

theorem energy_nonneg {n : ℕ} (H : Exponents n) : 0 ≤ energy H := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _

theorem energy_pos_order15 (H : Exponents 15) : 0 < energy H := by
  by_contra! h
  have hz : energy H = 0 := le_antisymm h (energy_nonneg H)
  have hrow := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) =>
    sum_nonneg (s := univ.filter (i < ·)) fun j _ => norm_nonneg (rowGram H i j))).mp hz
  have hoff (i j : Fin 15) (hij : i < j) : rowGram H i j = 0 := by
    apply norm_eq_zero.mp
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => norm_nonneg (rowGram H i j))).mp
      (hrow i (mem_univ i)) j (mem_filter.mpr ⟨mem_univ j, hij⟩)
  apply no_hadamard_order15 H
  apply Matrix.ext
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hoff i j hij, Matrix.one_apply_ne hij.ne]
  · simp
  · rw [← rowGram_star_apply H j i, hoff j i hij, star_zero]
    simp [Matrix.one_apply_ne hij.ne']

/-- The attaining direction of `thm:main` in the complex formulation used in the paper. -/
theorem paperWitness_complex_attains :
    ∃ A : Matrix (Fin 15) (Fin 15) ℂ, (∀ i j, A i j ^ 3 = 1) ∧
      ‖A.det‖ = 2^11 * 3^10 * Real.sqrt 19 := by
  refine ⟨complexMatrix paperWitness, fun i j => complexRoot_cube (paperWitness i j), ?_⟩
  apply (sq_eq_sq₀ (_root_.norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, ← squaredDet_complex, paperWitness_attains]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num [bound]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem paperWitness_energy : energy paperWitness = 105 := by
  unfold energy
  rw [rowGram_paperWitness]
  decide +kernel

/-- Energy shells before applying the colour and support lower bounds. -/
def candidateShells : List ℤ :=
  ((List.range' 1 168).map fun q => (q : ℤ)).filter fun q => q % 9 == 0 || q % 9 == 6

theorem candidateShells_count : candidateShells.length = 37 := by decide

theorem at_least_witness_mem_shells (H : Exponents 15) (h : bound ≤ squaredDet H) :
    energy H ∈ candidateShells := by
  have hrange : (energy H).toNat ∈ List.range' 1 168 := by
    apply List.mem_range'_1.mpr
    have hlo := energy_pos_order15 H
    have hhi := at_least_witness_energy_le H h
    omega
  have hmap := List.mem_map_of_mem (f := fun q : ℕ => (q : ℤ)) hrange
  change ((energy H).toNat : ℤ) ∈ _ at hmap
  rw [Int.toNat_of_nonneg (energy_nonneg H)] at hmap
  apply List.mem_filter.mpr
  refine ⟨hmap, ?_⟩
  rcases energy_residues H with hm | hm <;> simp [hm]

theorem better_than_witness_mem_shells (H : Exponents 15) (h : bound < squaredDet H) :
    energy H ∈ candidateShells :=
  at_least_witness_mem_shells H h.le

/-- Shells left by the exact colour-cut and degree-two obstructions. -/
def remainingShells : List ℤ := candidateShells.filter fun q => decide (42 ≤ q)

theorem remainingShells_count : remainingShells.length = 29 := by decide

theorem better_than_witness_mem_remaining_shells (H : Exponents 15) (h : bound < squaredDet H) :
    energy H ∈ remainingShells :=
  List.mem_filter.mpr ⟨better_than_witness_mem_shells H h, decide_eq_true (energy_at_least_42 H)⟩

/-- Shells left by the pure and mixed flat-frame arguments. -/
def refinedShells : List ℤ :=
  remainingShells.filter fun q => decide (72 ≤ q)

theorem refinedShells_values : refinedShells =
    [72, 78, 81, 87, 90, 96, 99, 105, 108, 114,
     117, 123, 126, 132, 135, 141, 144, 150, 153, 159, 162, 168] := by decide +kernel

theorem refinedShells_count : refinedShells.length = 22 := by
  rw [refinedShells_values]
  rfl

theorem at_least_witness_mem_refined_shells (H : Exponents 15) (h : bound ≤ squaredDet H) :
    energy H ∈ refinedShells :=
  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨at_least_witness_mem_shells H h,
    decide_eq_true (energy_at_least_42 H)⟩, decide_eq_true (energy_at_least_72 H)⟩

theorem better_than_witness_mem_refined_shells (H : Exponents 15) (h : bound < squaredDet H) :
    energy H ∈ refinedShells :=
  at_least_witness_mem_refined_shells H h.le

/-- Inclusive energy frontier after the unconditional exclusion of energy 72. -/
def inclusiveShells : List ℤ := refinedShells.filter (· != 72)

theorem at_least_witness_mem_inclusive_shells (H : Exponents 15) (h : bound ≤ squaredDet H) :
    energy H ∈ inclusiveShells := by
  have hne : energy H ≠ 72 := fun hq => (energy_seventytwo_excluded H hq).not_ge h
  exact List.mem_filter.mpr ⟨at_least_witness_mem_refined_shells H h, by simpa using hne⟩

/-- With capacity nine, the mixed energies 78 and 87 are also impossible.
The capacity argument is used for both the row and column Gram. -/
theorem at_least_witness_mem_shells_of_capacity_nine (H : Exponents 15)
    (hcap : ∀ K : Exponents 15, ∀ t : Finset (Fin 15),
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram K i j = 0) → t.card ≤ 9)
    (h : bound ≤ squaredDet H) :
    energy H ∈ inclusiveShells.filter (fun q => q != 78 && q != 87) := by
  have h78 : energy H ≠ 78 := by
    intro hq
    have hn : ¬ PureRows H := by
      intro hp
      obtain ⟨k,hk⟩ := pure_energy_dvd_nine H hp
      omega
    have he := (mixed_energy_of_capacity_nine H (hcap H) hn (by omega)).2
    omega
  have h87 := mixed_energy_ne_87_of_capacity_nine H hcap
  exact List.mem_filter.mpr ⟨at_least_witness_mem_inclusive_shells H h, by simp [h78,h87]⟩

/-- Exact anchored catalogue counts across all possible orders in budget five. -/
theorem componentCatalogue_weight_five_counts :
    (List.range' 1 6).map (fun n => (componentCatalogueWithBudget 5 n).length) =
      [1, 3, 34, 258, 456, 120] := by
  change [(componentCatalogueWithBudget 5 1).length, (componentCatalogueWithBudget 5 2).length,
    (componentCatalogueWithBudget 5 3).length, (componentCatalogueWithBudget 5 4).length,
    (componentCatalogueWithBudget 5 5).length, (componentCatalogueWithBudget 5 6).length] = _
  rw [componentCatalogue_four_weight_five_count, componentCatalogue_five_weight_five_count,
    componentCatalogue_six_weight_five_count]
  decide +kernel

private theorem requested_bound_sq : (120932352 * Real.sqrt 19 : ℝ)^2 = bound := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num [bound]

/-- The universal upper bound can be checked in the exact exponent model. -/
theorem complex_upper_bound_iff :
    (∀ A : Matrix (Fin 15) (Fin 15) ℂ, (∀ i j, A i j ^ 3 = 1) →
      ‖A.det‖ ≤ 120932352 * Real.sqrt 19) ↔
      ∀ H : Exponents 15, squaredDet H ≤ bound := by
  have hiff (H : Exponents 15) :
      ‖(complexMatrix H).det‖ ≤ 120932352 * Real.sqrt 19 ↔ squaredDet H ≤ bound := by
    rw [← sq_le_sq₀ (_root_.norm_nonneg _) (by positivity), requested_bound_sq,
      Complex.sq_norm, ← squaredDet_complex]
    exact Int.cast_le
  constructor
  · intro h H
    exact (hiff H).mp (h (complexMatrix H) fun i j => complexRoot_cube (H i j))
  · intro h A hA
    obtain ⟨H, rfl⟩ := complex_roots_represented A hA
    exact (hiff H).mpr (h H)

/-- Equality of the complex determinant magnitude is exactly equality of the
Eisenstein squared determinant. -/
theorem complex_attaining_iff (H : Exponents 15) :
    ‖(complexMatrix H).det‖ = 120932352 * Real.sqrt 19 ↔ squaredDet H = bound := by
  rw [← sq_eq_sq₀ (_root_.norm_nonneg _) (by positivity), requested_bound_sq,
    Complex.sq_norm, ← squaredDet_complex]
  exact Int.cast_inj

/-- The inclusive equality branch at energy 105 reduces to canonical paired
blocks, with the orientation tracked without enlarging monomial equivalence. -/
theorem attaining_105_paired (H : Exponents 15) (hq : energy H = 105) (ht : squaredDet H = bound) :
    ∃ (K : Exponents 15) (b : Bool),
      FriendshipPairedFactor K ∧ MonomialEquivalent H (if b then conjugateExponents K else K) := by
  obtain ⟨h,c,hs⟩ := attaining_105_single_minority H hq ht
  obtain ⟨p,e,z,hh,he,hz,hG⟩ := attaining_mixed_105_matching H hs hq ht
  exact matching_attaining_monomial_paired H p e z he hz hG ⟨c,hh.symm ▸ hs⟩ ht

end Det15
