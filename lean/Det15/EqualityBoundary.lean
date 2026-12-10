import Det15.HubEnergy
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Div

namespace Det15

open scoped Matrix

/-- The energy cutoff applies at equality as well as to strict improvements. -/
theorem at_least_witness_energy_le (H : Exponents 15) (h : bound ≤ squaredDet H) :
    energy H ≤ 168 := by
  have hm := energy_residues H
  have he := twiceEnergy_eq_two_mul H
  have hc : twiceEnergy H < 342 := by
    by_contra! hn
    exact (high_energy_excluded H hn).not_ge h
  omega

/-- An integral Gram eigenvalue divides the squared determinant. -/
theorem eigenvalue_dvd_squaredDet {n : ℕ} (H : Exponents n) (k : ℤ)
    (hk : (rowGram H - (algebraMap ℤ Eisenstein k) • 1).det = 0) :
    k ∣ squaredDet H := by
  let t := algebraMap ℤ Eisenstein k
  let G := rowGram H
  have hs : Matrix.scalar (Fin n) t = t • 1 := by simp [Matrix.scalar, Matrix.smul_one_eq_diagonal]
  have hroot : G.charpoly.eval t = 0 := by
    rw [Matrix.eval_charpoly, hs, ← neg_sub, Matrix.det_neg]
    change (-1) ^ Fintype.card (Fin n) * (G - t • 1).det = 0
    rw [hk, mul_zero]
  have hd := Polynomial.sub_dvd_eval_sub t 0 G.charpoly
  rw [sub_zero, hroot, Matrix.eval_charpoly, map_zero, zero_sub, dvd_neg, zero_sub,
    Matrix.det_neg, ((isUnit_one (M := Eisenstein)).neg.pow _).dvd_mul_left] at hd
  change t ∣ (rowGram H).det at hd
  rw [det_rowGram] at hd
  obtain ⟨z, hz⟩ := hd
  refine ⟨z.re, ?_⟩
  simpa [t, QuadraticAlgebra.re_mul] using congrArg QuadraticAlgebra.re hz

theorem gram_defect_nonsingular_of_attaining (H : Exponents 15) (h : squaredDet H = bound) :
    (rowGram H - (15 : Eisenstein) • 1).det ≠ 0 := by
  intro hz
  have hd := eigenvalue_dvd_squaredDet H 15 hz
  rw [h] at hd
  exact (by decide : ¬ (15 : ℤ) ∣ bound) hd

/-- Square Gram matrices have identical defect characteristic polynomials in
the Eisenstein model, including all multiplicities. -/
theorem gram_defect_charpoly_eq {n : ℕ} (H : Exponents n) (t : Eisenstein) :
    (rowGram H - t • 1).charpoly = (columnGram H - t • 1).charpoly := by
  have hs : t • (1 : Matrix (Fin n) (Fin n) Eisenstein) = Matrix.scalar (Fin n) t := by
    simp [Matrix.scalar, Matrix.smul_one_eq_diagonal]
  rw [hs, Matrix.charpoly_sub_scalar, Matrix.charpoly_sub_scalar]
  rw [rowGram, columnGram, Matrix.charpoly_mul_comm (matrix H) (matrix H)ᴴ]

/-- A diagonal row of either Gram gives the eigenvalue fifteen, so a
matrix attaining the witness determinant cannot have a Gram isolate. -/
theorem no_row_isolate_of_attaining (H : Exponents 15) (h : squaredDet H = bound) (i : Fin 15) :
    (neighbours H i).Nonempty := by
  by_contra hn
  apply gram_defect_nonsingular_of_attaining H h
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  by_cases hj : i = j
  · subst j
    simp [Matrix.sub_apply]
  · have hz : rowGram H i j = 0 := by
      by_contra hne
      exact hn ⟨j, mem_neighbours.mpr ⟨fun hji => hj hji.symm, hne⟩⟩
    simp [Matrix.sub_apply, Matrix.one_apply_ne hj, hz]

/-- If a block matrix is nonsingular, the lower-left block is injective on
the kernel of the upper-left block. -/
theorem block_kernel_finrank_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix m n ℂ}
    {C : Matrix n m ℂ} {D : Matrix n n ℂ}
    (h : (Matrix.fromBlocks A B C D).det ≠ 0) :
    Module.finrank ℂ (LinearMap.ker A.mulVecLin) ≤ Fintype.card n := by
  let f := C.mulVecLin.comp (LinearMap.ker A.mulVecLin).subtype
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp (by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have ha : A *ᵥ (x : m → ℂ) = 0 := x.property
    have hc : C *ᵥ (x : m → ℂ) = 0 := hx
    let y : m ⊕ n → ℂ := Sum.elim (x : m → ℂ) 0
    have hy : Matrix.fromBlocks A B C D *ᵥ y = 0 := by
      rw [Matrix.fromBlocks_mulVec]
      funext i
      cases i <;> simp [y, Function.comp_def, ha, hc, Matrix.mulVec, dotProduct]
    have hu := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    have hz : y = 0 := hu (hy.trans (Matrix.mulVec_zero _).symm)
    apply Subtype.ext
    funext i
    exact congr_fun hz (Sum.inl i))
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective hinj

end Det15
