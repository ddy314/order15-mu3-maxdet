import Det15.ComplexModel
import Mathlib.Analysis.Matrix.Order

namespace Det15

open scoped Matrix ComplexOrder

/-- Verify positive semidefiniteness from an exact, scaled Eisenstein
factorization with nonnegative diagonal weights. -/
theorem posSemidef_of_scaled_eisenstein_factor {m n : ℕ}
    (M : Matrix (Fin n) (Fin n) Eisenstein) (F : Matrix (Fin m) (Fin n) Eisenstein)
    (d : Fin m → ℕ) (a : ℕ) (ha : 0 < a)
    (h : (a : Eisenstein) • M = Fᴴ * Matrix.diagonal (fun i => (d i : Eisenstein)) * F) :
    (M.map toComplex).PosSemidef := by
  let S := F.map toComplex
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i => (d i : ℂ)
  have hd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i =>
    Complex.nonneg_iff.mpr ⟨by simp, by simp⟩
  have hdiag : (Matrix.diagonal (fun i => (d i : Eisenstein))).map toComplex = D := by
    apply Matrix.ext
    intro i j
    by_cases he : i = j
    · subst j
      simp [D]
    · simp [D, Matrix.diagonal_apply_ne _ he]
  have hstar : (Fᴴ).map toComplex = Sᴴ := Matrix.ext fun _ _ => toComplex_star _
  have hs : (((a : Eisenstein) • M).map toComplex) = (a : ℂ) • M.map toComplex := by
    apply Matrix.ext
    intro i j
    change toComplex ((a : Eisenstein) * M i j) = (a : ℂ) * toComplex (M i j)
    rw [map_mul, map_natCast]
  have hh := congrArg (fun N : Matrix (Fin n) (Fin n) Eisenstein => N.map toComplex) h
  change (((a : Eisenstein) • M).map toComplex) =
    (Fᴴ * Matrix.diagonal (fun i => (d i : Eisenstein)) * F).map toComplex at hh
  rw [hs, Matrix.map_mul, Matrix.map_mul, hdiag, hstar] at hh
  have hp : ((a : ℂ) • M.map toComplex).PosSemidef :=
    hh ▸ hd.conjTranspose_mul_mul_same S
  have hscale := hp.smul (inv_nonneg.mpr (Nat.cast_nonneg a : (0 : ℝ) ≤ (a : ℝ)))
  change (Complex.ofReal ((a : ℝ)⁻¹) • ((a : ℂ) • M.map toComplex)).PosSemidef at hscale
  have hcast : Complex.ofReal ((a : ℝ)⁻¹) = (a : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rwa [hcast, smul_smul, inv_mul_cancel₀ hane, one_smul] at hscale

/-- The normalized two-vertex block with a unit edge has spectrum at most six. -/
theorem unit_edge_six_upper (z : Eisenstein) (hz : z.norm = 1) :
    Matrix.PosSemidef (Matrix.map
      ((6 : Eisenstein) • (1 : Matrix (Fin 2) (Fin 2) Eisenstein) - !![5, z; star z, 5]) toComplex) := by
  let F : Matrix (Fin 1) (Fin 2) Eisenstein := !![1, -z]
  apply posSemidef_of_scaled_eisenstein_factor _ F (fun _ => 1) 1 (by decide)
  have hunit : star z * z = 1 := by
    rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz, map_one]
  rw [Nat.cast_one, one_smul, Matrix.diagonal_one, Matrix.mul_one]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply, hunit]
  all_goals decide

end Det15
