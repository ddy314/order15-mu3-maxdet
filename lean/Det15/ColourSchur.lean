import Det15.OneSided
import Det15.CapacityCuts

namespace Det15

open Finset
open scoped Matrix ComplexOrder

private theorem colour_orthogonal_numeric (a : ℕ) (hlo : 3 ≤ a) (hhi : a ≤ 12) :
    (15 : ℚ)^a * (15 - a/5)^(15-a) < (bound : ℚ) := by
  interval_cases a <;> norm_num [bound]

set_option maxHeartbeats 1000000 in
/-- A colour fibre of size three through twelve contributes a nonzero
internal pair whenever the determinant meets the witness threshold. -/
theorem internal_edge_of_largeDet_colour_fibre (H : Exponents 15) (hdet : bound ≤ squaredDet H)
    (c : Phase) (hlo : 3 ≤ (colourFibre H c).card) (hhi : (colourFibre H c).card ≤ 12) :
    (internalEdges H (colourFibre H c)).Nonempty := by
  classical
  let s := colourFibre H c
  by_contra hex
  let G := (rowGram H).map toComplex
  have hdetG : G.det = (squaredDet H : ℂ) := by
    change ((rowGram H).map toComplex).det = _
    have hm : ((rowGram H).map toComplex).det = toComplex (rowGram H).det :=
      (RingHom.map_det toComplex.toRingHom (rowGram H)).symm
    rw [hm, det_rowGram, AlgHom.commutes]
    rfl
  have hG : G.PosDef := by
    have hpsd : G.PosSemidef := by
      change ((rowGram H).map toComplex).PosSemidef
      rw [complexGram]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    refine hpsd.posDef_iff_det_ne_zero.mpr ?_
    rw [hdetG]
    have hb : 0 < bound := by decide
    exact_mod_cast (lt_of_lt_of_le hb hdet).ne'
  let p : s ⊕ {i : Fin 15 // i ∉ s} ≃ Fin 15 := Equiv.sumCompl (· ∈ s)
  let A : Matrix s s ℂ := (15 : ℂ) • 1
  let X : Matrix s {i : Fin 15 // i ∉ s} ℂ := fun i j => G i j
  let C : Matrix {i : Fin 15 // i ∉ s} {i : Fin 15 // i ∉ s} ℂ := fun i j => G i j
  have hoff {i j : Fin 15} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : rowGram H i j = 0 := by
    by_contra hn
    apply hex
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨(i,j), mem_internalEdges.mpr ⟨hi,hj,h,hn⟩⟩
    · have hn' : rowGram H j i ≠ 0 := by
        rw [← rowGram_star_apply, star_ne_zero]
        exact hn
      exact ⟨(j,i), mem_internalEdges.mpr ⟨hj,hi,h,hn'⟩⟩
  have herm (i j : Fin 15) : star (G i j) = G j i := by
    change star (toComplex (rowGram H i j)) = toComplex (rowGram H j i)
    rw [← toComplex_star, rowGram_star_apply]
  have h15 : toComplex (15 : Eisenstein) = (15 : ℂ) := map_natCast toComplex 15
  have hbG : G.submatrix p p = Matrix.fromBlocks A X Xᴴ C := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · by_cases h : i = j
      · subst j
        change toComplex (rowGram H i.val i.val) = A i i
        simp [A, h15]
      · change toComplex (rowGram H i.val j.val) = A i j
        rw [hoff i.property j.property (Subtype.val_injective.ne h), map_zero]
        simp [A, Matrix.one_apply_ne h]
    · rfl
    · exact (herm j i).symm
    · rfl
  have hblocks : (Matrix.fromBlocks A X Xᴴ C).PosDef := hbG ▸ hG.submatrix p.injective
  have hA : A.PosDef := hblocks.submatrix Sum.inl_injective
  have hC (j : {i : Fin 15 // i ∉ s}) : (C j j).re = 15 := by
    change (toComplex (rowGram H j.val j.val)).re = 15
    simp [h15]
  have hnorm (i : s) (j : {i : Fin 15 // i ∉ s}) : (3 : ℝ) ≤ Complex.normSq (X i j) := by
    have hic : rowColour H i.val = c := (mem_filter.mp i.property).2
    have hne : rowColour H i.val ≠ rowColour H j.val := by
      intro he
      exact j.property (mem_filter.mpr ⟨mem_univ _, he.symm.trans hic⟩)
    have hn := gram_different_colours H (by decide) i.val j.val hne
    change (3 : ℝ) ≤ Complex.normSq (toComplex (rowGram H i.val j.val))
    have hcast := congrArg Complex.re (toComplex_norm (rowGram H i.val j.val))
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hcast
    rw [← hcast]
    exact_mod_cast hn
  have hquad (j : {i : Fin 15 // i ∉ s}) : (s.card : ℝ) / 5 ≤ ((Xᴴ * A⁻¹ * X) j j).re := by
    have hup : ((15 : ℂ) • 1 - A).PosSemidef := by simpa only [A, sub_self] using (Matrix.PosSemidef.zero : (0 : Matrix s s ℂ).PosSemidef)
    apply le_trans _ (cross_quadratic_lower_of_upper X hA (by norm_num) hup j)
    have hs := sum_le_sum (s := (univ : Finset s)) (fun i _ => hnorm i j)
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hs
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 15)).2
    linarith
  have hle := det_le_schur_diagonal hblocks hC hquad
  rw [← hbG, Matrix.det_submatrix_equiv_self, hdetG, Complex.intCast_re] at hle
  have hdA : A.det.re = (15 : ℝ)^s.card := by
    simp only [A, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_coe]
    change ((Complex.ofReal 15)^s.card).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hdA, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at hle
  have hcR := (Rat.cast_lt (K := ℝ)).mpr (colour_orthogonal_numeric s.card hlo hhi)
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast,
    Rat.cast_sub, Rat.cast_div] at hcR
  exact (not_lt_of_ge hdet) (by exact_mod_cast hle.trans_lt hcR)

end Det15
