import Det15.FlatFrame
import Det15.LowShells

namespace Det15

open scoped Matrix
open Finset

private theorem rank_lt_card_of_row_relation {d r : Type*} [Fintype d] [Fintype r]
    (Z : Matrix d r ℂ) {x : d → ℂ} (hx : x ≠ 0) (hker : Zᵀ *ᵥ x = 0) :
    Z.rank < Fintype.card d := by
  classical
  let A := Zᵀ.mulVecLin
  have hmem : x ∈ LinearMap.ker A := hker
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker A) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hmem⟩, fun h => hx (congrArg Subtype.val h)⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker A
  have hrank : Module.finrank ℂ (LinearMap.range A) = Z.rank := Matrix.rank_transpose Z
  rw [hrank, Module.finrank_fintype_fun_eq_card] at hdim
  omega

private theorem isolate_of_not_active (H : Exponents 15) {i : Fin 15}
    (hi : i ∉ activeRows H) : neighbours H i = ∅ := by
  apply card_eq_zero.mp
  by_contra hh
  apply hi
  exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hh⟩

/-- On the coordinates adjacent to one row, the opposite isolated columns
have a nontrivial row relation. The frame inequality bounds their number. -/
theorem degree_mul_opposite_active_ge_order (H : Exponents 15) (i : Fin 15)
    (hi : i ∈ activeRows H) :
    15 ≤ (neighbours H i).card * (activeRows (adjointExponents H)).card := by
  let s := (activeRows (adjointExponents H))ᶜ
  let t := neighbours H i
  let Y : Matrix (Fin 15) s ℂ := (complexMatrix H).submatrix id Subtype.val
  let f : t ↪ Fin 15 := Function.Embedding.subtype _
  let Z := Y.submatrix f id
  have hYY : Yᴴ * Y = (15 : ℂ) • 1 := by
    apply Matrix.ext
    intro j k
    have hsub : (Yᴴ * Y) j k = toComplex (columnGram H j.val k.val) := by
      change ((complexMatrix H)ᴴ * complexMatrix H) j.val k.val = _
      rw [← complexColumnGram]
      rfl
    rw [hsub]
    by_cases he : j = k
    · subst k
      rw [columnGram_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact map_natCast toComplex 15
    · have hk : neighbours (adjointExponents H) k.val = ∅ := isolate_of_not_active _ (mem_compl.mp k.2)
      have hjk : j.val ≠ k.val := fun h => he (Subtype.ext h)
      rw [column_isolate_zero H hjk hk, map_zero, Matrix.smul_apply, Matrix.one_apply_ne he, smul_zero]
  have hflat (j k) : Complex.normSq (Y j k) = 1 := complex_root_normSq (H j k.val)
  let x : t → ℂ := fun j => toComplex (rowGram H i j.val)
  have hx : x ≠ 0 := by
    obtain ⟨j, hj⟩ := card_pos.mp (mem_filter.mp hi).2
    intro hz
    exact toComplex_ne_zero (mem_neighbours.mp hj).2 (congr_fun hz ⟨j,hj⟩)
  have hk : Zᵀ *ᵥ x = 0 := by
    funext l
    have hs := neighbour_sum_zero_at_isolated_column H i l.val
      (isolate_of_not_active _ (mem_compl.mp l.2))
    have h := congrArg toComplex hs
    simp only [map_sum, map_mul, map_zero] at h
    rw [← Finset.sum_coe_sort] at h
    change (∑ j : t, toComplex (root (H j.val l.val)) * toComplex (rowGram H i j.val)) = 0
    simpa only [mul_comm] using h
  have hframe := flat_frame_rank_bound Y (a := 15) (by norm_num) hYY hflat f
  have hrank : Z.rank < t.card := by simpa only [Fintype.card_coe] using rank_lt_card_of_row_relation Z hx hk
  simp only [Fintype.card_coe] at hframe
  have hLn : t.card * s.card ≤ 15 * Z.rank := by exact_mod_cast hframe
  have hc : s.card = 15 - (activeRows (adjointExponents H)).card := by simp [s, card_compl]
  have he : s.card + (activeRows (adjointExponents H)).card = 15 := by
    have hh : (activeRows (adjointExponents H)).card ≤ 15 := by
      simpa using card_le_univ (s := activeRows (adjointExponents H))
    omega
  have ht : t.card * s.card + t.card * (activeRows (adjointExponents H)).card = 15 * t.card := by
    rw [← Nat.mul_add, he, Nat.mul_comm]
  change 15 ≤ t.card * (activeRows (adjointExponents H)).card
  omega

private theorem pure_energy_gap_of_active_le (H : Exponents 15) (hp : PureRows H)
    (hcard : (activeRows (adjointExponents H)).card ≤ (activeRows H).card) : 72 ≤ energy H := by
  let s := activeRows H
  let v : ℤ := s.card
  let w : ℤ := (activeRows (adjointExponents H)).card
  let d : Fin 15 → ℤ := fun i => (neighbours H i).card
  have hv : 0 < v := by
    obtain ⟨i,j,hn,hh⟩ := exists_row_edge H
    have h : i ∈ s := mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨j, mem_neighbours.mpr ⟨hn,hh⟩⟩⟩
    have hs := card_pos.mpr ⟨i,h⟩
    change (0 : ℤ) < (s.card : ℤ)
    exact_mod_cast hs
  have hle : w ≤ v := by
    dsimp [v, w, s]
    exact_mod_cast hcard
  have hl (i) (hi : i ∈ s) : (15 : ℤ) ≤ d i * v := by
    have hh : (15 : ℤ) ≤ d i * w := by
      dsimp [d, w]
      exact_mod_cast degree_mul_opposite_active_ge_order H i hi
    exact hh.trans (mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg _))
  have hleft := sum_le_sum hl
  rw [← sum_mul, sum_const, nsmul_eq_mul] at hleft
  change v * 15 ≤ (∑ i ∈ s, d i) * v at hleft
  rw [mul_comm v 15] at hleft
  have hd : 15 ≤ ∑ i ∈ s, d i := le_of_mul_le_mul_right hleft hv
  have hb : 9 * (∑ i ∈ s, d i) ≤ 2 * energy H := by
    calc
      _ = ∑ i ∈ s, 9 * d i := mul_sum _ _ _
      _ ≤ ∑ i ∈ s, rowEnergy H i := sum_le_sum fun i _ => rowEnergy_ge_degree H hp i
      _ ≤ ∑ i, rowEnergy H i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      _ = _ := (sum_rowEnergy_eq_twiceEnergy H).trans (twiceEnergy_eq_two_mul H)
  obtain ⟨q, hq⟩ := pure_energy_dvd_nine H hp
  omega

/-- A matrix whose row and column colourings are both pure has energy at least 72. -/
theorem pure_pure_energy_at_least_72 (H : Exponents 15) (hr : PureRows H)
    (hc : PureRows (adjointExponents H)) : 72 ≤ energy H := by
  rcases le_total (activeRows (adjointExponents H)).card (activeRows H).card with h | h
  · exact pure_energy_gap_of_active_le H hr h
  · have hadj : adjointExponents (adjointExponents H) = H := Matrix.ext fun _ _ => neg_neg _
    have hb := pure_energy_gap_of_active_le (adjointExponents H) hc (by rwa [hadj])
    rwa [energy_adjoint] at hb

end Det15
