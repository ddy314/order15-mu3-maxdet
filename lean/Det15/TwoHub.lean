import Det15.OneSided

namespace Det15

open scoped Matrix ComplexOrder

private theorem det_re_two_of_hermitian {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) :
    A.det.re = (A 0 0).re * (A 1 1).re - ‖A 0 1‖^2 := by
  have hreal (i : Fin 2) : (A i i).im = 0 := by
    have he := congrArg Complex.im (hA.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at he
    linarith
  rw [Matrix.det_fin_two, Complex.sub_re, Complex.mul_re, hreal, zero_mul, sub_zero,
    ← hA.apply 1 0, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- The two-hub determinant factor as a function of the magnitude and trace bounds. -/
noncomputable def twoHubFactor (r s : ℝ) : ℝ :=
  (15-s/2)^2 - (max 0 (r-s/2))^2

private theorem twoHubFactor_antitone {r s t : ℝ}
    (hr : r ≤ 15) (hs : s ≤ t) (ht : t ≤ 30) : twoHubFactor r t ≤ twoHubFactor r s := by
  unfold twoHubFactor
  rcases le_or_gt r (s/2) with hl | hl
  · have hl' : r ≤ t/2 := by linarith
    rw [max_eq_left (by linarith : r-t/2 ≤ 0), max_eq_left (by linarith : r-s/2 ≤ 0)]
    nlinarith [mul_nonneg (show 0 ≤ (t-s) by linarith) (show 0 ≤ 30 - (s+t)/2 by linarith)]
  · rcases le_or_gt r (t/2) with ht' | ht'
    · rw [max_eq_left (by linarith : r-t/2 ≤ 0), max_eq_right (by linarith : 0 ≤ r-s/2)]
      have hsq : (15-t/2)^2 ≤ (15-r)^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg (show 0 ≤ 15-r by linarith) (show 0 ≤ 2*r-s by linarith)]
    · rw [max_eq_right (by linarith : 0 ≤ r-t/2), max_eq_right (by linarith : 0 ≤ r-s/2)]
      nlinarith [mul_nonneg (show 0 ≤ 15-r by linarith) (show 0 ≤ t-s by linarith)]

/-- The two-hub Schur bound with an explicit lower bound on the trace of the
correction and an explicit lower bound on the cross-hub entry magnitude. -/
theorem det_le_two_hub_schur {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} {X : Matrix m (Fin 2) ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : (Matrix.fromBlocks A X Xᴴ C).PosDef) (hd : ∀ i, (C i i).re = 15)
    {r s : ℝ} (hr : r ≤ ‖C 0 1‖) (hr15 : r ≤ 15)
    (hs : s ≤ (Xᴴ * A⁻¹ * X).trace.re) :
    s ≤ 30 ∧ (Matrix.fromBlocks A X Xᴴ C).det.re ≤ A.det.re * twoHubFactor r s := by
  let G := Matrix.fromBlocks A X Xᴴ C
  have hA : A.PosDef := hG.submatrix Sum.inl_injective
  let _ := hA.isUnit.invertible
  let Z := Xᴴ * A⁻¹ * X
  let S := C-Z
  let u := (Z 0 0).re + (Z 1 1).re
  have hZ : Z.PosSemidef := hA.inv.posSemidef.conjTranspose_mul_mul_same X
  have hdet : G.det = A.det * S.det := by
    change (Matrix.fromBlocks A X Xᴴ C).det = _
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have hS : S.PosSemidef := (Matrix.PosDef.fromBlocks₁₁ X C hA).mp hG.posSemidef
  have hs' : s ≤ u := by
    change s ≤ Z.trace.re at hs
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re, u] using hs
  have hdiag (i : Fin 2) : (S i i).re = 15 - (Z i i).re := by
    change ((C i i) - Z i i).re = _
    rw [Complex.sub_re, hd]
  have hs0 := (Complex.nonneg_iff.mp (hS.diag_nonneg (i := 0))).1
  have hs1 := (Complex.nonneg_iff.mp (hS.diag_nonneg (i := 1))).1
  rw [hdiag] at hs0 hs1
  have hu : u ≤ 30 := by dsimp [u]; linarith
  have hZ0 := (Complex.nonneg_iff.mp (hZ.det_nonneg)).1
  rw [det_re_two_of_hermitian hZ.isHermitian] at hZ0
  have hu0 : 0 ≤ u := by
    exact add_nonneg (Complex.nonneg_iff.mp (hZ.diag_nonneg (i := 0))).1
      (Complex.nonneg_iff.mp (hZ.diag_nonneg (i := 1))).1
  have hz : ‖Z 0 1‖ ≤ u/2 := by
    apply (sq_le_sq₀ (_root_.norm_nonneg _) (by linarith)).mp
    dsimp [u]
    nlinarith [sq_nonneg ((Z 0 0).re - (Z 1 1).re)]
  have hn : max 0 (r-u/2) ≤ ‖S 0 1‖ := by
    apply max_le (_root_.norm_nonneg _) _
    have hh := norm_sub_norm_le (C 0 1) (Z 0 1)
    change ‖C 0 1‖ - ‖Z 0 1‖ ≤ ‖S 0 1‖ at hh
    linarith
  have hq := pow_le_pow_left₀ (le_max_left 0 (r-u/2)) hn 2
  have hSD : S.det.re ≤ twoHubFactor r u := by
    rw [det_re_two_of_hermitian hS.isHermitian, hdiag, hdiag]
    unfold twoHubFactor
    dsimp [u] at hq ⊢
    nlinarith [sq_nonneg ((Z 0 0).re - (Z 1 1).re)]
  have ha := Complex.nonneg_iff.mp hA.posSemidef.det_nonneg
  refine ⟨hs'.trans hu, ?_⟩
  change G.det.re ≤ _
  rw [hdet, Complex.mul_re, ← ha.2, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (hSD.trans (twoHubFactor_antitone hr15 hs' hu)) ha.1

end Det15
