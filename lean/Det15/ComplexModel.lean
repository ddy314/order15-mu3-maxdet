import Det15.Colours
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt

namespace Det15

open scoped Matrix

/-- The root `exp (2πi/3)`, specified by its exact Cartesian coordinates. -/
noncomputable def complexRoot : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

private theorem root_relation : complexRoot * complexRoot = (-1 : ℤ) • (1 : ℂ) + (-1 : ℤ) • complexRoot := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;> simp [complexRoot, Complex.mul_re, Complex.mul_im] <;> nlinarith

noncomputable def toComplex : Eisenstein →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨complexRoot, root_relation⟩

theorem toComplex_star (z : Eisenstein) : toComplex (star z) = star (toComplex z) := by
  apply Complex.ext <;>
    simp [toComplex, QuadraticAlgebra.lift, Complex.mul_re, Complex.mul_im, complexRoot]; ring

theorem toComplex_norm (z : Eisenstein) : (z.norm : ℂ) = toComplex z * star (toComplex z) := by
  have h := congrArg toComplex (QuadraticAlgebra.algebraMap_norm_eq_mul_star z)
  rw [AlgHom.commutes, map_mul, toComplex_star] at h
  exact h

theorem toComplex_ne_zero {z : Eisenstein} (hz : z ≠ 0) : toComplex z ≠ 0 := by
  intro h
  have hn := toComplex_norm z
  rw [h, zero_mul] at hn
  exact hz (norm_eq_zero.mp (by exact_mod_cast hn))

theorem complex_root_normSq (e : Phase) : Complex.normSq (toComplex (root e)) = 1 := by
  have hn : (root e).norm = 1 := by fin_cases e <;> decide
  have hc := toComplex_norm (root e)
  rw [hn, Int.cast_one] at hc
  change (1 : ℂ) = toComplex (root e) * (starRingEnd ℂ) (toComplex (root e)) at hc
  rw [Complex.mul_conj] at hc
  exact_mod_cast hc.symm

noncomputable def complexMatrix {n : ℕ} (H : Exponents n) : Matrix (Fin n) (Fin n) ℂ :=
  (matrix H).map toComplex

theorem complexGram {n : ℕ} (H : Exponents n) :
    (rowGram H).map toComplex = complexMatrix H * (complexMatrix H)ᴴ := by
  change toComplex.toRingHom.mapMatrix (rowGram H) = _
  rw [rowGram, map_mul]
  congr 1
  ext i j
  exact toComplex_star _

theorem complexColumnGram {n : ℕ} (H : Exponents n) :
    (columnGram H).map toComplex = (complexMatrix H)ᴴ * complexMatrix H := by
  change toComplex.toRingHom.mapMatrix (columnGram H) = _
  rw [columnGram, map_mul]
  congr 1
  ext i j
  exact toComplex_star _

theorem squaredDet_complex {n : ℕ} (H : Exponents n) :
    (squaredDet H : ℝ) = Complex.normSq (complexMatrix H).det := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  have hd : (complexMatrix H).det = toComplex (matrix H).det := by
    exact (RingHom.map_det toComplex.toRingHom _).symm
  rw [hd, Complex.ofReal_intCast, squaredDet, toComplex_norm]
  rfl

theorem complexRoot_cube (e : Phase) : toComplex (root e) ^ 3 = 1 := by
  have h : root e ^ 3 = 1 := by fin_cases e <;> decide
  simpa using congrArg toComplex h

theorem exists_phase {z : ℂ} (hz : z^3 = 1) : ∃ e : Phase, toComplex (root e) = z := by
  have h1 : toComplex (root 1) = complexRoot := by
    simp [root, toComplex, QuadraticAlgebra.lift]
  have h2 : toComplex (root 2) = -1 - complexRoot := by
    simp [root, toComplex, QuadraticAlgebra.lift, sub_eq_add_neg]
  have hc : complexRoot ^ 2 = -1 - complexRoot := by
    simpa [pow_two, sub_eq_add_neg] using root_relation
  have h : (z-1) * (z-complexRoot) * (z-(-1-complexRoot)) = 0 := by
    calc
      _ = z^3 - 1 - (z - 1) * (complexRoot^2 + complexRoot + 1) := by ring
      _ = 0 := by rw [hz, hc]; ring
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨0, by simpa using (sub_eq_zero.mp h).symm⟩
    · exact ⟨1, h1.trans (sub_eq_zero.mp h).symm⟩
  · exact ⟨2, h2.trans (sub_eq_zero.mp h).symm⟩

theorem complex_roots_represented {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, A i j ^ 3 = 1) : ∃ H : Exponents n, complexMatrix H = A := by
  choose H hH using fun i j => exists_phase (h i j)
  exact ⟨H, Matrix.ext hH⟩

end Det15
