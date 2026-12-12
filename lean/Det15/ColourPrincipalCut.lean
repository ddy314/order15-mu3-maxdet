import Det15.ColourSmall

namespace Det15

open Finset
open scoped Matrix ComplexOrder

open private gram_positive_of_competitive from Det15.GramComponents
open private energy_ge_cut_add_weight psd_of_real_diagonal_dominance from Det15.ColourBranch
open private cross_quadratic_lower_of_diagonal fibre_total_radius from Det15.ColourSmall

/-- The real principal determinant of the Gram on one colour fibre. -/
noncomputable def colourPrincipalDet (H : Exponents 15) (c : Phase) : ℝ :=
  let s := colourFibre H c
  (((rowGram H).map toComplex).submatrix (Subtype.val : s → Fin 15) Subtype.val).det.re

/-- The diagonal-dominance radius of one row within its colour fibre. -/
noncomputable def colourRadius (H : Exponents 15) (c : Phase) (i : colourFibre H c) : ℝ :=
  ∑ j ∈ univ.erase i, ‖toComplex (rowGram H i.val j.val)‖

set_option maxHeartbeats 1000000 in
/-- Lower bounds on the sum of individual diagonal reciprocals control the
Schur complement after splitting off a colour fibre. -/
theorem competitive_colour_principal_bound_of_radii (H : Exponents 15)
    (ht : bound ≤ squaredDet H) (c : Phase) (t : ℝ)
    (hRadius : t ≤ ∑ i : colourFibre H c, 3 / (15 + colourRadius H c i)) :
    (squaredDet H : ℝ) ≤ colourPrincipalDet H c *
      (15 - t)^(15 - (colourFibre H c).card) := by
  classical
  let s := colourFibre H c
  let G := (rowGram H).map toComplex
  have hdetG : G.det = (squaredDet H : ℂ) := by
    change ((rowGram H).map toComplex).det = _
    have hm : ((rowGram H).map toComplex).det = toComplex (rowGram H).det :=
      (RingHom.map_det toComplex.toRingHom (rowGram H)).symm
    rw [hm, det_rowGram, AlgHom.commutes]
    rfl

  have hG : G.PosDef := gram_positive_of_competitive H ht
  let p : s ⊕ {i : Fin 15 // i ∉ s} ≃ Fin 15 := Equiv.sumCompl (· ∈ s)
  let A : Matrix s s ℂ := G.submatrix Subtype.val Subtype.val
  let X : Matrix s {i : Fin 15 // i ∉ s} ℂ := fun i j => G i j
  let C : Matrix {i : Fin 15 // i ∉ s} {i : Fin 15 // i ∉ s} ℂ := fun i j => G i j
  have herm (i j : Fin 15) : star (G i j) = G j i := by
    change star (toComplex (rowGram H i j)) = toComplex (rowGram H j i)
    rw [← toComplex_star, rowGram_star_apply]
  have h15 : toComplex (15 : Eisenstein) = (15 : ℂ) := map_natCast toComplex 15
  have hbG : G.submatrix p p = Matrix.fromBlocks A X Xᴴ C := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · rfl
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

  have hi (i : s) : A i i = 15 := by
    change toComplex (rowGram H i.val i.val) = 15
    rw [rowGram_diag]
    exact map_natCast toComplex 15
  let R (i : s) := ∑ j ∈ univ.erase i, ‖A i j‖
  have hR_nonneg (i : s) : 0 ≤ R i := sum_nonneg fun _ _ => _root_.norm_nonneg _
  let d (i : s) := 15 + R i
  have hd (i : s) : 0 < d i := by dsimp [d]; linarith [hR_nonneg i]
  let D : Matrix s s ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hD : (D - A).PosSemidef := by
    apply psd_of_real_diagonal_dominance
    · have hh : D.IsHermitian := by
        apply Matrix.isHermitian_diagonal_of_self_adjoint
        change star (fun i : s => (d i : ℂ)) = _
        funext i
        simp
      exact hh.sub hA.isHermitian
    · intro i
      have hdiag : ((D - A) i i).re = R i := by
        simp [D, d, Matrix.sub_apply, hi]
      rw [hdiag]
      apply (sum_congr rfl _).le
      intro j hj
      have hne := (mem_erase.mp hj).1.symm
      simp [D, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hne]
  have hcross (j : {i : Fin 15 // i ∉ s}) : t ≤ ((Xᴴ * A⁻¹ * X) j j).re := by
    have hlow : t ≤ ∑ i : s, 3 / d i := hRadius
    exact hlow.trans ((sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (hnorm i j) (hd i).le).trans
        (cross_quadratic_lower_of_diagonal X hA d hd hD j))
  have hle := det_le_schur_diagonal hblocks hC hcross
  rw [← hbG, Matrix.det_submatrix_equiv_self, hdetG, Complex.intCast_re,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at hle
  exact hle

private noncomputable def fibrePenalty (a : Nat) : ℝ :=
  (21 * (a : ℝ) - (2/3) * (168 - 3 * (a : ℝ) * (15 - (a : ℝ)))) / 108

set_option maxHeartbeats 1000000 in
/-- The total off-diagonal radius of a colour block gives a diagonal lower
bound on its Schur penalty. The bound uses the energy left after the cut. -/
theorem competitive_colour_principal_bound (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (c : Phase) :
    (squaredDet H : ℝ) ≤ colourPrincipalDet H c *
      (15 - fibrePenalty (colourFibre H c).card)^(15 - (colourFibre H c).card) := by
  let s := colourFibre H c
  let R := colourRadius H c
  let d (i : s) := 15 + R i
  apply competitive_colour_principal_bound_of_radii H ht c
  have hR_nonneg (i : s) : 0 ≤ R i := sum_nonneg fun _ _ => _root_.norm_nonneg _
  have hd (i : s) : 0 < d i := by dsimp [d]; linarith [hR_nonneg i]
  have htan (i : s) : (36 - d i) / 108 ≤ 3 / d i := by
    apply (le_div_iff₀ (hd i)).mpr
    nlinarith [sq_nonneg (d i - 18)]
  have hr := fibre_total_radius H c
  change (∑ i : s, R i) ≤ _ at hr
  have hw := energy_ge_cut_add_weight H (by decide) c
  change 3 * (s.card : ℤ) * (15 - s.card) +
    (∑ p ∈ internalEdges H s, (rowGram H p.1 p.2).norm) ≤ energy H at hw
  have hbudget := hw.trans (at_least_witness_energy_le H ht)
  have hcast : 3 * (s.card : ℝ) * (15 - s.card) +
    (∑ p ∈ internalEdges H s, ((rowGram H p.1 p.2).norm : ℝ)) ≤ 168 := by
    exact_mod_cast hbudget
  have hsum := sum_le_sum (s := (univ : Finset s)) (fun i _ => htan i)
  simp only [d, show ∀ x : ℝ, 36 - (15 + x) = 21 - x by intro x; ring, ← sum_div,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum
  apply le_trans _ hsum
  unfold fibrePenalty
  change (21 * (s.card : ℝ) - 2 / 3 * (168 - 3 * (s.card : ℝ) * (15 - s.card))) / 108 ≤ _
  linarith

/-- The threshold forces a normalized majority principal determinant of at
least (225874544689152/268507080078125) at order thirteen. -/
theorem competitive_colour_thirteen_principal_ratio (H : Exponents 15)
    (ht : bound ≤ squaredDet H) (c : Phase) (hc : (colourFibre H c).card = 13) :
    (225874544689152 : ℝ) / 268507080078125 ≤ colourPrincipalDet H c / 15^13 := by
  have h := competitive_colour_principal_bound H ht c
  rw [hc] at h
  have ht' : (bound : ℝ) ≤ squaredDet H := by exact_mod_cast ht
  norm_num [fibrePenalty, bound] at h ht' ⊢
  linarith

/-- The corresponding principal determinant cutoff at order fourteen. -/
theorem competitive_colour_fourteen_principal_ratio (H : Exponents 15)
    (ht : bound ≤ squaredDet H) (c : Phase) (hc : (colourFibre H c).card = 14) :
    (1045715484672 : ℝ) / 1434326171875 ≤ colourPrincipalDet H c / 15^14 := by
  have h := competitive_colour_principal_bound H ht c
  rw [hc] at h
  have ht' : (bound : ℝ) ≤ squaredDet H := by exact_mod_cast ht
  norm_num [fibrePenalty, bound] at h ht' ⊢
  linarith

/-- The normalized determinant can only increase when restricting a
positive colour block to a principal slice. -/
theorem competitive_colour_minor_ratio {n : ℕ} (H : Exponents 15)
    (ht : bound ≤ squaredDet H) (c : Phase) (f : Fin n ↪ (colourFibre H c : Finset (Fin 15))) :
    colourPrincipalDet H c / (15 : ℝ)^(colourFibre H c).card ≤
      (((rowGram H).map toComplex).submatrix (fun i => (f i).val) (fun i => (f i).val)).det.re /
        (15 : ℝ)^n := by
  let s := colourFibre H c
  let A : Matrix s s ℂ := ((rowGram H).map toComplex).submatrix Subtype.val Subtype.val
  let e := Fintype.equivFin s
  have hA : A.PosDef := (gram_positive_of_competitive H ht).submatrix Subtype.val_injective
  have hdiag (i : Fin (Fintype.card s)) : ((A.submatrix e.symm e.symm) i i).re = 15 := by
    change (toComplex (rowGram H (e.symm i).val (e.symm i).val)).re = 15
    rw [rowGram_diag, map_natCast]
    norm_num
  have hdet := det_le_principal_of_const_diag (hA.submatrix e.symm.injective)
    (by norm_num) hdiag (e.injective.comp f.injective)
  have he : (⇑e.symm ∘ (⇑e ∘ ⇑f)) = ⇑f := by funext i; simp
  rw [Matrix.det_submatrix_equiv_self, Matrix.submatrix_submatrix, he, Fintype.card_coe] at hdet
  have hsize : n ≤ s.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f f.injective
  have hh : (15 : ℝ)^s.card = (15:ℝ)^n * (15:ℝ)^(s.card-n) := by
    rw [← pow_add, Nat.add_sub_of_le hsize]
  change A.det.re / (15:ℝ)^s.card ≤ (A.submatrix f f).det.re / (15:ℝ)^n
  rw [hh, mul_comm ((15:ℝ)^n), ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hdet) (by positivity)

end Det15
