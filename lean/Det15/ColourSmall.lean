import Det15.ColourBranch

namespace Det15

open Finset
open scoped Matrix ComplexOrder MatrixOrder

open private gram_positive_of_competitive from Det15.GramComponents
open private energy_ge_cut_add_weight psd_of_real_diagonal_dominance from Det15.ColourBranch

private theorem cross_quadratic_lower_of_diagonal {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m m ℂ} (X : Matrix m n ℂ) (hA : A.PosDef)
    (d : m → ℝ) (hd : ∀ i, 0 < d i)
    (hup : (Matrix.diagonal (fun i => (d i : ℂ)) - A).PosSemidef) (j : n) :
    (∑ i, Complex.normSq (X i j) / d i) ≤ ((Xᴴ * A⁻¹ * X) j j).re := by
  classical
  let D := Matrix.diagonal (fun i => (d i : ℂ))
  have hD : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    exact prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hd i).ne'
  let _ := hA.isUnit.invertible
  let _ := hD.invertible
  let P := D - A
  have hP : P.PosSemidef := hup
  have hPA : P * A⁻¹ = D * A⁻¹ - 1 := by
    simp only [P, Matrix.sub_mul, Matrix.mul_inv_of_invertible]
  have hQ : (D * A⁻¹ * D - D).PosSemidef := by
    have h := (hA.inv.posSemidef.conjTranspose_mul_mul_same P).add hP
    rw [hP.isHermitian.eq, hPA, show P = D - A by rfl] at h
    have he : (D * A⁻¹ - 1) * (D - A) + (D - A) = D * A⁻¹ * D - D := by
      calc
        _ = D * A⁻¹ * D - D * (A⁻¹ * A) := by noncomm_ring
        _ = _ := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
    rwa [he] at h
  have hDinv : D⁻¹ = Matrix.diagonal (fun i => ((d i : ℂ)⁻¹)) := by
    let D' : Matrix m m ℂ := Matrix.diagonal (fun i => ((d i : ℂ)⁻¹))
    have he : D * D' = 1 := by
      rw [show D * D' = Matrix.diagonal (fun i => (d i : ℂ) * (d i : ℂ)⁻¹) from
        Matrix.diagonal_mul_diagonal _ _]
      have hz (i : m) : (d i : ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
      rw [show (fun i => (d i : ℂ) * (d i : ℂ)⁻¹) = (1 : m → ℂ) by
        funext i
        exact mul_inv_cancel₀ (hz i)]
      exact Matrix.diagonal_one
    have h := congrArg (D⁻¹ * ·) he
    rwa [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_one, eq_comm] at h
  have hL : (A⁻¹ - D⁻¹).PosSemidef := by
    have h := hQ.conjTranspose_mul_mul_same D⁻¹
    have hHerm : (D⁻¹)ᴴ = D⁻¹ := by
      rw [hDinv, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      simp [← Complex.ofReal_inv]
    have he : D⁻¹ * (D * A⁻¹ * D - D) * D⁻¹ = A⁻¹ - D⁻¹ := by
      have hs : D⁻¹ * (D * A⁻¹ * D) = A⁻¹ * D := by
        rw [← Matrix.mul_assoc D⁻¹ (D * A⁻¹) D, ← Matrix.mul_assoc D⁻¹ D A⁻¹,
          Matrix.inv_mul_of_invertible, Matrix.one_mul]
      rw [Matrix.mul_sub, hs, Matrix.inv_mul_of_invertible, Matrix.sub_mul,
        Matrix.mul_assoc A⁻¹ D D⁻¹, Matrix.mul_inv_of_invertible,
        Matrix.mul_one, Matrix.one_mul]
    rwa [hHerm, he] at h
  have hp := hL.conjTranspose_mul_mul_same X
  rw [Matrix.mul_sub, Matrix.sub_mul] at hp
  have h := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := j))).1
  rw [Matrix.sub_apply, Complex.sub_re] at h
  have hdiag : ((Xᴴ * D⁻¹ * X) j j).re = ∑ i, Complex.normSq (X i j) / d i := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, hDinv]
    simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm (star (X i j))]
    change (((d i : ℂ)⁻¹) * ((starRingEnd ℂ) (X i j) * X i j)).re = _
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, div_eq_mul_inv, mul_comm]
  rw [hdiag] at h
  exact sub_nonneg.mp h

set_option maxHeartbeats 1000000 in
private theorem fibre_total_radius (H : Exponents 15) (c : Phase) :
    let s := colourFibre H c
    (∑ i : s, ∑ j ∈ univ.erase i, ‖toComplex (rowGram H i.val j.val)‖) ≤
      (2 : ℝ) / 3 * (∑ p ∈ internalEdges H s, ((rowGram H p.1 p.2).norm : ℝ)) := by
  classical
  dsimp only
  let s := colourFibre H c
  let w (i j : s) : ℝ := ‖toComplex (rowGram H i.val j.val)‖
  let z (i j : s) : ℝ := if i < j then w i j else 0
  have hsym (i j : s) : w i j = w j i := by
    dsimp only [w]
    rw [← rowGram_star_apply H i.val j.val, toComplex_star, norm_star]
  have hsplit (i j : s) : (if j ≠ i then w i j else 0) = z i j + z j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [z, h, h.not_gt, h.ne']
    · simp [z]
    · simp [z, h, h.not_gt, h.ne, hsym i j]
  have hdouble : (∑ i, ∑ j ∈ univ.erase i, w i j) = 2 * ∑ i, ∑ j, z i j := by
    simp only [show ∀ i : s, univ.erase i = univ.filter (· ≠ i) by intro i; ext; simp,
      sum_filter, hsplit, sum_add_distrib]
    rw [sum_comm (f := fun i j => z j i)]
    ring
  change (∑ i, ∑ j ∈ univ.erase i, w i j) ≤ _
  rw [hdouble]
  have hpoint (i j : s) :
      z i j ≤ if i < j ∧ rowGram H i.val j.val ≠ 0
        then ((rowGram H i.val j.val).norm : ℝ) / 3 else 0 := by
    by_cases h : i < j
    · by_cases hv : rowGram H i.val j.val = 0
      · simp [z, w, h, hv]
      · rw [if_pos ⟨h, hv⟩]
        simp only [z, if_pos h, w]
        let v := rowGram H i.val j.val
        have hcolour := (mem_filter.mp i.2).2.trans (mem_filter.mp j.2).2.symm
        have hn : (9 : ℝ) ≤ v.norm := by
          have hm := (gram_colour_arithmetic H (by decide) i.val j.val).2
          rw [if_pos hcolour] at hm
          change v.norm % 9 = 0 at hm
          have hp : 0 ≤ v.norm := norm_nonneg v
          have hz : v.norm ≠ 0 := mt norm_eq_zero.mp hv
          exact_mod_cast (show 9 ≤ v.norm by omega)
        have he := congrArg Complex.re (toComplex_norm v)
        simp only [Complex.intCast_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at he
        have hsq : ‖toComplex v‖^2 = (v.norm : ℝ) := (Complex.sq_norm _).trans he.symm
        change ‖toComplex v‖ ≤ (v.norm : ℝ) / 3
        apply (sq_le_sq₀ (_root_.norm_nonneg _) (by linarith)).mp
        nlinarith [mul_nonneg (show 0 ≤ (v.norm : ℝ) by linarith)
          (show 0 ≤ (v.norm : ℝ) - 9 by linarith)]
    · simp [z, h]
  have hs : (∑ i : s, ∑ j : s, if i < j ∧ rowGram H i.val j.val ≠ 0 then
      ((rowGram H i.val j.val).norm : ℝ) / 3 else 0) =
      (∑ p ∈ internalEdges H s, ((rowGram H p.1 p.2).norm : ℝ)) / 3 := by
    let g (i j : Fin 15) : ℝ := if i < j ∧ rowGram H i j ≠ 0
      then ((rowGram H i j).norm : ℝ) / 3 else 0
    have hsum (i : Fin 15) : (∑ j : s, g i j.val) = ∑ j ∈ s, g i j := sum_coe_sort s _
    change (∑ i : s, ∑ j : s, g i.val j.val) = _
    simp_rw [hsum]
    let w' (p : Fin 15 × Fin 15) : ℝ := ((rowGram H p.1 p.2).norm : ℝ)
    let g' (p : Fin 15 × Fin 15) : ℝ := g p.1 p.2
    have hp : (∑ p ∈ s ×ˢ s, g' p) = ∑ i ∈ s, ∑ j ∈ s, g i j :=
      sum_product s s g'
    have hw : (∑ p ∈ internalEdges H s, w' p) / 3 = ∑ p ∈ internalEdges H s, w' p / 3 :=
      sum_div _ _ _
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, g i j := sum_coe_sort s _
      _ = ∑ p ∈ s ×ˢ s, g' p := hp.symm
      _ = (∑ p ∈ internalEdges H s, w' p) / 3 := by
        rw [hw]
        simp only [internalEdges, sum_filter, g', g, w']
  have hh := sum_le_sum (s := (univ : Finset s)) fun i _ =>
    sum_le_sum (s := (univ : Finset s)) fun j _ => hpoint i j
  rw [hs] at hh
  linarith

set_option maxHeartbeats 1000000 in
/-- The competitive determinant threshold rules out colour fibres of order
eleven and twelve using only their weighted energy and a diagonal Schur bound. -/
theorem competitive_no_small_majority_fibre (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (c : Phase) (hlo : 11 ≤ (colourFibre H c).card) (hhi : (colourFibre H c).card ≤ 12) :
    False := by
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
  have hs : s.card = 11 ∨ s.card = 12 := by
    change 11 ≤ s.card at hlo
    change s.card ≤ 12 at hhi
    omega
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
  have htan (i : s) : (36 - d i) / 108 ≤ 3 / d i := by
    apply (le_div_iff₀ (hd i)).mpr
    nlinarith [sq_nonneg (d i - 18)]
  let t : ℝ := if s.card = 11 then 23/12 else 53/27
  have hcross (j : {i : Fin 15 // i ∉ s}) : t ≤ ((Xᴴ * A⁻¹ * X) j j).re := by
    have hr := fibre_total_radius H c
    change ∑ i : s, R i ≤ _ at hr
    have hw := energy_ge_cut_add_weight H (by decide) c
    change 3 * (s.card : ℤ) * (15 - s.card) +
      (∑ p ∈ internalEdges H s, (rowGram H p.1 p.2).norm) ≤ energy H at hw
    have hsum := sum_le_sum (s := (univ : Finset s)) (fun i _ => htan i)
    simp only [d, show ∀ x : ℝ, 36 - (15 + x) = 21 - x by intro x; ring, ← sum_div,
      sum_sub_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum
    have hbudget := at_least_witness_energy_le H ht
    have hlow : t ≤ ∑ i : s, 3 / d i := by
      apply le_trans _ hsum
      rcases hs with hs | hs
      · rw [hs] at hw ⊢
        have hi : (∑ p ∈ internalEdges H s, (rowGram H p.1 p.2).norm) ≤ 36 := by omega
        have hii : (∑ p ∈ internalEdges H s, ((rowGram H p.1 p.2).norm : ℝ)) ≤ 36 := by exact_mod_cast hi
        have ht' : t = 23/12 := by simp [t, hs]
        rw [ht']
        linarith
      · rw [hs] at hw ⊢
        have hi : (∑ p ∈ internalEdges H s, (rowGram H p.1 p.2).norm) ≤ 60 := by omega
        have hii : (∑ p ∈ internalEdges H s, ((rowGram H p.1 p.2).norm : ℝ)) ≤ 60 := by exact_mod_cast hi
        have ht' : t = 53/27 := by simp [t, hs]
        rw [ht']
        linarith
    exact hlow.trans ((sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (hnorm i j) (hd i).le).trans
        (cross_quadratic_lower_of_diagonal X hA d hd hD j))
  have hle := det_le_schur_diagonal hblocks hC hcross
  rw [← hbG, Matrix.det_submatrix_equiv_self, hdetG, Complex.intCast_re,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at hle
  have ht' : (bound : ℝ) ≤ squaredDet H := by exact_mod_cast ht
  let e := Fintype.equivFin s
  have he : Fintype.card s = s.card := Fintype.card_coe _
  have hdiag (i : Fin (Fintype.card s)) : ((A.submatrix e.symm e.symm) i i).re = 15 := by
    change (A (e.symm i) (e.symm i)).re = 15
    rw [hi]
    norm_num
  rcases hs with hs | hs
  · have hdet := det_le_diag_product (hA.submatrix e.symm.injective)
    rw [Matrix.det_submatrix_equiv_self, prod_congr rfl (fun i _ => hdiag i), prod_const,
      card_univ, Fintype.card_fin, he, hs] at hdet
    rw [hs, show t = 23/12 by simp [t, hs]] at hle
    have hfin := hle.trans (mul_le_mul_of_nonneg_right hdet
      (by norm_num : 0 ≤ ((15 : ℝ) - 23/12)^(15-11)))
    norm_num [bound] at hfin ht'
    linarith
  · obtain ⟨⟨u,v⟩, huv⟩ := internal_edge_of_largeDet_colour_fibre H ht c (by omega) hhi
    obtain ⟨hu,hv,huv,hne⟩ := mem_internalEdges.mp huv
    let x : s := ⟨u, hu⟩
    let y : s := ⟨v, hv⟩
    let f : Fin 2 → s := ![x, y]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (huv.ne (congrArg Subtype.val hij)).elim
      · exact (huv.ne' (congrArg Subtype.val hij)).elim
      · rfl
    have hmin := det_le_principal_of_const_diag (hA.submatrix e.symm.injective)
      (by norm_num) hdiag (e.injective.comp hf)
    rw [Matrix.det_submatrix_equiv_self, Matrix.submatrix_submatrix,
      show (⇑e.symm ∘ (⇑e ∘ f)) = f by funext i; simp, he, hs] at hmin
    have hnormxy : (9 : ℝ) ≤ Complex.normSq (A x y) := by
      have hc := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      have hm := (gram_colour_arithmetic H (by decide) u v).2
      rw [if_pos hc] at hm
      have hn := norm_nonneg (rowGram H u v)
      have hz := mt norm_eq_zero.mp hne
      have h9 : 9 ≤ (rowGram H u v).norm := by omega
      change (9 : ℝ) ≤ Complex.normSq (toComplex (rowGram H u v))
      have hcast := congrArg Complex.re (toComplex_norm (rowGram H u v))
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.intCast_re] at hcast
      rw [← hcast]
      exact_mod_cast h9
    have hfdet : (A.submatrix f f).det.re = 225 - Complex.normSq (A x y) := by
      rw [Matrix.det_fin_two]
      change (A x x * A y y - A x y * A y x).re = _
      rw [hi, hi, ← hA.isHermitian.apply y x, Complex.star_def, Complex.mul_conj,
        Complex.sub_re, Complex.ofReal_re]
      norm_num
    rw [hfdet] at hmin
    have hdet : A.det.re ≤ 216 * (15 : ℝ)^10 := hmin.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [hs, show t = 53/27 by simp [t, hs]] at hle
    have hfin := hle.trans (mul_le_mul_of_nonneg_right hdet
      (by norm_num : 0 ≤ ((15 : ℝ) - 53/27)^(15-12)))
    norm_num [bound] at hfin ht'
    linarith

/-- At the determinant threshold, the largest colour fibre has at least
thirteen vertices, independently of any orthogonality capacity certificate. -/
theorem competitive_exists_colour_fibre_thirteen (H : Exponents 15) (ht : bound ≤ squaredDet H) :
    ∃ c : Phase, 13 ≤ (colourFibre H c).card := by
  obtain ⟨c, hc⟩ := competitive_exists_colour_fibre_eleven H ht
  by_cases h : 13 ≤ (colourFibre H c).card
  · exact ⟨c, h⟩
  · exact (competitive_no_small_majority_fibre H ht c hc (by omega)).elim

/-- The three remaining colour cases for a competitive Gram. -/
theorem competitive_colour_fibre_cases (H : Exponents 15) (ht : bound ≤ squaredDet H) :
    (∃ c : Phase, (colourFibre H c).card = 13) ∨
      (∃ h c, SingleMinority H h c) ∨ PureRows H := by
  classical
  obtain ⟨c, h⟩ := competitive_exists_colour_fibre_thirteen H ht
  let s := colourFibre H c
  have htop : s.card ≤ 15 := by simpa using card_le_univ (s := s)
  change 13 ≤ s.card at h
  have hc : s.card = 13 ∨ s.card = 14 ∨ s.card = 15 := by omega
  rcases hc with hc | hc | hc
  · exact Or.inl ⟨c, hc⟩
  · have hcompl : (sᶜ : Finset (Fin 15)).card = 1 := by simp [card_compl, hc]
    obtain ⟨i, hi⟩ := card_eq_one.mp hcompl
    refine Or.inr (Or.inl ⟨i, c, ?_, ?_⟩)
    · intro he
      have hm : i ∈ sᶜ := by simp [hi]
      exact (mem_compl.mp hm) (mem_filter.mpr ⟨mem_univ _, he⟩)
    · intro j hj
      have hm : j ∉ sᶜ := by simp [hi, hj]
      have hmj : j ∈ s := by simpa using hm
      exact (mem_filter.mp hmj).2
  · have hU : s = univ := eq_univ_of_card s (by simpa using hc)
    have he (i : Fin 15) : rowColour H i = c :=
      (mem_filter.mp (show i ∈ s by rw [hU]; exact mem_univ _)).2
    exact Or.inr (Or.inr (fun i j => (he i).trans (he j).symm))

end Det15
