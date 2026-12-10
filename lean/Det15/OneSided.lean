import Det15.PrincipalMinors
import Mathlib.Data.Complex.BigOperators

namespace Det15

open Finset
open scoped Matrix ComplexOrder MatrixOrder

/-- The determinant bound from the diagonal of the Schur complement, with a
uniform lower bound on the cross-block quadratic forms. -/
theorem det_le_schur_diagonal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix m n ℂ} {C : Matrix n n ℂ}
    (hG : (Matrix.fromBlocks A B Bᴴ C).PosDef) {d t : ℝ}
    (hdiag : ∀ j, (C j j).re = d) (ht : ∀ j, t ≤ ((Bᴴ * A⁻¹ * B) j j).re) :
    (Matrix.fromBlocks A B Bᴴ C).det.re ≤ A.det.re * (d-t)^Fintype.card n := by
  classical
  let G := Matrix.fromBlocks A B Bᴴ C
  have hA : A.PosDef := hG.submatrix Sum.inl_injective
  let _ := hA.isUnit.invertible
  let S := C - Bᴴ * A⁻¹ * B
  have hdet : G.det = A.det * S.det := by
    change (Matrix.fromBlocks A B Bᴴ C).det = _
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have hS : S.PosDef := by
    apply ((Matrix.PosDef.fromBlocks₁₁ B C hA).mp hG.posSemidef).posDef_iff_det_ne_zero.mpr
    intro hz
    exact hG.det_pos.ne' (hdet.trans (by rw [hz, mul_zero]))
  let e := Fintype.equivFin n
  have hSh : S.det.re ≤ ∏ j, (S j j).re := by
    have h := det_le_diag_product (hS.submatrix e.symm.injective)
    rw [Matrix.det_submatrix_equiv_self] at h
    exact h.trans_eq (e.symm.prod_comp (fun j => (S j j).re))
  have hdiag' (j : n) : (S j j).re ≤ d-t := by
    rw [show (S j j).re = (C j j).re - ((Bᴴ * A⁻¹ * B) j j).re from Complex.sub_re _ _,
      hdiag]
    exact sub_le_sub_left (ht j) _
  have hnonneg (j : n) : 0 ≤ (S j j).re :=
    (Complex.nonneg_iff.mp hS.posSemidef.diag_nonneg).1
  have hprod : ∏ j, (S j j).re ≤ (d-t)^Fintype.card n := by
    have h := prod_le_prod (s := (univ : Finset n)) (fun j _ => hnonneg j) (fun j _ => hdiag' j)
    rw [prod_const, card_univ] at h
    exact h
  have hA0 := Complex.nonneg_iff.mp hA.posSemidef.det_nonneg
  rw [show (Matrix.fromBlocks A B Bᴴ C) = G by rfl, hdet, Complex.mul_re,
    ← hA0.2, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (hSh.trans hprod) hA0.1

/-- A positive definite matrix bounded above by a positive scalar matrix has
an inverse bounded below by the reciprocal scalar matrix. -/
theorem inverse_lower_of_upper {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.PosDef) {l : ℝ} (hl : 0 < l) (hup : ((l : ℂ) • 1 - A).PosSemidef) :
    (A⁻¹ - (l⁻¹ : ℂ) • 1).PosSemidef := by
  let _ := hA.isUnit.invertible
  let D := (l : ℂ) • (1 : Matrix m m ℂ) - A
  have hD : Dᴴ = D := hup.isHermitian.eq
  have hDA : D * A⁻¹ = (l : ℂ) • A⁻¹ - 1 := by
    change (((l : ℂ) • 1) - A) * A⁻¹ = _
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_inv_of_invertible]
  have he : Dᴴ * A⁻¹ * D + D = (l : ℂ)^2 • A⁻¹ - (l : ℂ) • 1 := by
    rw [hD, hDA]
    change ((l : ℂ) • A⁻¹ - 1) * ((l : ℂ) • 1 - A) + ((l : ℂ) • 1 - A) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.inv_mul_of_invertible, Matrix.one_mul, sub_add_cancel, smul_sub, smul_smul, pow_two]
  have hp := (hA.inv.posSemidef.conjTranspose_mul_mul_same D).add hup
  change (Dᴴ * A⁻¹ * D + D).PosSemidef at hp
  rw [he] at hp
  let r := (l^2)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have he₁ : (r : ℂ) * (l : ℂ)^2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, show r * l^2 = 1 by
      exact inv_mul_cancel₀ (pow_ne_zero _ hl.ne'), Complex.ofReal_one]
  have he₂ : (r : ℂ) * (l : ℂ) = (l⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    dsimp [r]
    field_simp [hl.ne']
  have hS := hp.smul hr
  change ((r : ℂ) • ((l : ℂ)^2 • A⁻¹ - (l : ℂ) • 1)).PosSemidef at hS
  rwa [smul_sub, smul_smul, smul_smul, he₁, he₂, one_smul] at hS

/-- A scalar upper bound on the principal block gives a lower bound on every
cross-block quadratic form. -/
theorem cross_quadratic_lower_of_upper {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m m ℂ} (B : Matrix m n ℂ) (hA : A.PosDef)
    {l : ℝ} (hl : 0 < l) (hup : ((l : ℂ) • 1 - A).PosSemidef) (j : n) :
    (∑ i, Complex.normSq (B i j)) / l ≤ ((Bᴴ * A⁻¹ * B) j j).re := by
  have h := (inverse_lower_of_upper hA hl hup).conjTranspose_mul_mul_same B
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h
  have hh := (Complex.nonneg_iff.mp (h.diag_nonneg (i := j))).1
  rw [Matrix.sub_apply, Complex.sub_re, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_inv] at hh
  have hb : (Bᴴ * B) j j = Complex.ofReal (∑ i, Complex.normSq (B i j)) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    exact Complex.normSq_eq_conj_mul_self.symm
  rw [hb, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm l⁻¹, ← div_eq_mul_inv] at hh
  exact sub_nonneg.mp hh

private theorem blockDiagonal_psd {ι : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (A : ∀ i, Matrix (m i) (m i) ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (Matrix.blockDiagonal' A).PosSemidef := by
  choose F hF using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
  have h : Matrix.blockDiagonal' A = (Matrix.blockDiagonal' F)ᴴ * Matrix.blockDiagonal' F := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    exact congrArg _ (funext hF)
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- A separate scalar upper bound for each principal block yields the
component-wise Schur determinant inequality. -/
theorem det_le_block_schur {ι n : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (A : ∀ i, Matrix (m i) (m i) ℂ) (B : Matrix (Sigma m) n ℂ) (C : Matrix n n ℂ)
    (hG : (Matrix.fromBlocks (Matrix.blockDiagonal' A) B Bᴴ C).PosDef)
    (hA : ∀ i, (A i).PosDef) (l : ι → ℝ) (hl : ∀ i, 0 < l i)
    (hup : ∀ i, ((l i : ℂ) • 1 - A i).PosSemidef)
    (d b : ℝ) (hd : ∀ j, (C j j).re = d) (hb : ∀ i j, b ≤ Complex.normSq (B i j)) :
    (Matrix.fromBlocks (Matrix.blockDiagonal' A) B Bᴴ C).det.re ≤
      (Matrix.blockDiagonal' A).det.re * (d - ∑ i : Sigma m, b / l i.1)^Fintype.card n := by
  classical
  let T := Matrix.blockDiagonal' A
  have hT : T.PosDef := hG.submatrix Sum.inl_injective
  let _ := hT.isUnit.invertible
  let Ainv : ∀ i, Matrix (m i) (m i) ℂ := fun i => (A i)⁻¹
  have hAi (i : ι) : Ainv i * A i = 1 := by
    let _ := (hA i).isUnit.invertible
    exact Matrix.inv_mul_of_invertible _
  have hInv : T⁻¹ = Matrix.blockDiagonal' Ainv := by
    have hmul : Matrix.blockDiagonal' Ainv * T = 1 := by
      change Matrix.blockDiagonal' Ainv * Matrix.blockDiagonal' A = 1
      rw [← Matrix.blockDiagonal'_mul, funext hAi]
      exact Matrix.blockDiagonal'_one
    have h := congrArg (· * T⁻¹) hmul
    rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.one_mul] at h
    exact h.symm
  let L : Matrix (Sigma m) (Sigma m) ℂ := Matrix.diagonal fun i => (l i.1 : ℂ)⁻¹
  have hLow : (T⁻¹ - L).PosSemidef := by
    have hs := blockDiagonal_psd _ (fun i => inverse_lower_of_upper (hA i) (hl i) (hup i))
    let S : ∀ i, Matrix (m i) (m i) ℂ := fun i => (l i : ℂ)⁻¹ • 1
    change (Matrix.blockDiagonal' (Ainv - S)).PosSemidef at hs
    have hS : S = fun i => Matrix.diagonal (fun _ : m i => (l i : ℂ)⁻¹) := by
      funext i
      apply Matrix.ext
      intro a b
      by_cases hab : a = b
      · subst b; simp [S]
      · simp [S, Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    rw [Matrix.blockDiagonal'_sub, hS] at hs
    rw [Matrix.blockDiagonal'_diagonal] at hs
    rw [hInv]
    exact hs
  apply det_le_schur_diagonal hG hd
  intro j
  have hh := hLow.conjTranspose_mul_mul_same B
  rw [Matrix.mul_sub, Matrix.sub_mul] at hh
  have he := (Complex.nonneg_iff.mp (hh.diag_nonneg (i := j))).1
  rw [Matrix.sub_apply, Complex.sub_re] at he
  have hL : ((Bᴴ * L * B) j j).re = ∑ i : Sigma m, Complex.normSq (B i j) / l i.1 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [L, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm (star (B i j))]
    change (((l i.1 : ℂ)⁻¹) * ((starRingEnd ℂ) (B i j) * B i j)).re =
      Complex.normSq (B i j) / l i.1
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, div_eq_mul_inv, mul_comm]
  rw [hL] at he
  exact (sum_le_sum fun i _ => div_le_div_of_nonneg_right (hb i j) (hl i.1).le).trans (sub_nonneg.mp he)

end Det15
