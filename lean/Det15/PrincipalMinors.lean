import Det15.ComplexModel
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Det15

open scoped Matrix ComplexOrder

/-- The principal submatrix obtained by dropping the last index. -/
def dropLast {R : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R := A.submatrix Fin.castSucc Fin.castSucc

/-- A one-index version of the principal-minor bound for a positive definite matrix. -/
theorem det_le_dropLast_mul {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : A.PosDef) : A.det.re ≤ (dropLast A).det.re * (A (Fin.last n) (Fin.last n)).re := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let D := dropLast A
  let B : Matrix (Fin n) (Fin 1) ℂ := fun i _ => A i.castSucc (Fin.last n)
  let C : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => A (Fin.last n) (Fin.last n)
  have hD : D.PosDef := hA.submatrix (Fin.castSucc_injective n)
  let _ := hD.isUnit.invertible
  have hblock : A.submatrix e e = Matrix.fromBlocks D B Bᴴ C := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact (hA.isHermitian.apply (Fin.last n) j.castSucc).symm
    · have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      rfl
  let Q := Bᴴ * D⁻¹ * B
  have hQ : Q.PosSemidef := hD.inv.posSemidef.conjTranspose_mul_mul_same B
  have hQ0 : 0 ≤ (Q 0 0).re := (Complex.nonneg_iff.mp (hQ.diag_nonneg (i := 0))).1
  have hD0 : 0 ≤ D.det.re := (Complex.nonneg_iff.mp hD.posSemidef.det_nonneg).1
  have hDim : D.det.im = 0 := (Complex.nonneg_iff.mp hD.posSemidef.det_nonneg).2.symm
  have hdet := congrArg Matrix.det hblock
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_fin_one] at hdet
  change A.det = D.det * (C 0 0 - Q 0 0) at hdet
  rw [hdet, Complex.mul_re, hDim, zero_mul, sub_zero, Complex.sub_re]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hQ0) hD0

/-- Hadamard's diagonal bound, proved by successive Schur complements. -/
theorem det_le_diag_product {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    A.det.re ≤ ∏ i, (A i i).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hD : (dropLast A).PosDef := hA.submatrix (Fin.castSucc_injective n)
    rw [Fin.prod_univ_castSucc]
    exact (det_le_dropLast_mul hA).trans
      (mul_le_mul_of_nonneg_right (ih hD) (Complex.nonneg_iff.mp hA.diag_pos.le).1)

/-- At each addition of a row and column, the determinant can grow by at most
the new diagonal entry. This is the pruning rule for the component search. -/
theorem det_le_prefix_of_const_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) {d : ℝ} (hd : 0 ≤ d) (hdiag : ∀ i, (A i i).re = d)
    {m : ℕ} (hm : m ≤ n) :
    A.det.re ≤ (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det.re * d^(n-m) := by
  induction n with
  | zero =>
    have he : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    simp
  | succ n ih =>
    rcases eq_or_ne m (n+1) with rfl | hne
    · simp
    have hm' : m ≤ n := by omega
    have hD : (dropLast A).PosDef := hA.submatrix (Fin.castSucc_injective n)
    have hi := ih hD (fun i => hdiag i.castSucc) hm'
    have hsub : (dropLast A).submatrix (Fin.castLE hm') (Fin.castLE hm') =
        A.submatrix (Fin.castLE hm) (Fin.castLE hm) := rfl
    rw [hsub] at hi
    rw [show n + 1 - m = (n - m) + 1 by omega, pow_succ, ← mul_assoc]
    have hborder := det_le_dropLast_mul hA
    rw [hdiag] at hborder
    exact hborder.trans (mul_le_mul_of_nonneg_right hi hd)

theorem extends_prefix {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (hm : m ≤ n) : ∃ p : Equiv.Perm (Fin n), ∀ i, p (Fin.castLE hm i) = f i := by
  classical
  let g (i : Fin n) := if hi : i.val < m then f ⟨i.val, hi⟩ else i
  let s : Set (Fin n) := {i | i.val < m}
  have hmaps : s.MapsTo g (↑(Finset.univ : Finset (Fin n))) := by simp [Set.MapsTo]
  have hinj : s.InjOn g := by
    intro i hi j hj hij
    change i.val < m at hi
    change j.val < m at hj
    simp only [g, dif_pos hi, dif_pos hj] at hij
    exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hf hij))
  obtain ⟨q, hq⟩ := hmaps.exists_equiv_extend_of_card_eq Finset.card_univ.symm hinj
  let p := q.trans (Equiv.subtypeUnivEquiv (Finset.mem_univ : ∀ i : Fin n, i ∈ Finset.univ))
  refine ⟨p, fun i => ?_⟩
  have hi : Fin.castLE hm i ∈ s := i.isLt
  change (q (Fin.castLE hm i) : Fin n) = f i
  rw [hq _ hi]
  simp [g, i.isLt]

/-- The principal-minor bound for any injection into an equal-diagonal matrix. -/
theorem det_le_principal_of_const_diag {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) {d : ℝ} (hd : 0 ≤ d) (hdiag : ∀ i, (A i i).re = d)
    {f : Fin m → Fin n} (hf : Function.Injective f) :
    A.det.re ≤ (A.submatrix f f).det.re * d^(n-m) := by
  have hm : m ≤ n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  obtain ⟨p, hp⟩ := extends_prefix hf hm
  have hdiag' i : ((A.submatrix p p) i i).re = d := hdiag (p i)
  have h := det_le_prefix_of_const_diag (hA.submatrix p.injective) hd hdiag' hm
  rwa [Matrix.det_submatrix_equiv_self, Matrix.submatrix_submatrix,
    show (⇑p ∘ Fin.castLE hm) = f from funext hp] at h

end Det15
