import Det15.SpectralSupport

namespace Det15

open Finset
open scoped Matrix

/-- The sum of the squared magnitudes of Eisenstein coordinates. -/
def eisensteinHeight {ι : Type*} [Fintype ι] (x : ι → Eisenstein) : ℤ :=
  ∑ i, (x i).norm

private theorem height_cast {ι : Type*} [Fintype ι] (x : ι → Eisenstein) :
    algebraMap ℤ Eisenstein (eisensteinHeight x) = star x ⬝ᵥ x := by
  simp only [eisensteinHeight, map_sum, dotProduct, Pi.star_apply,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star, mul_comm]

/-- An integral eigenvector of the row Gram rescales in squared length by its
eigenvalue under multiplication by the adjoint of the third-root matrix. -/
theorem height_adjoint_mulVec {n : ℕ} (H : Exponents n) (x : Fin n → Eisenstein)
    (t : ℤ) (hx : rowGram H *ᵥ x = (algebraMap ℤ Eisenstein t) • x) :
    eisensteinHeight ((matrix H)ᴴ *ᵥ x) = t * eisensteinHeight x := by
  have h : algebraMap ℤ Eisenstein (eisensteinHeight ((matrix H)ᴴ *ᵥ x)) =
      algebraMap ℤ Eisenstein (t * eisensteinHeight x) := by
    rw [height_cast, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← rowGram, hx, map_mul, height_cast]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  exact congrArg QuadraticAlgebra.re h

/-- A shared nonzero kernel height and an Eisenstein generator on the column
side at eigenvalue fifteen would force fifteen to be an Eisenstein norm. -/
theorem no_equal_height_eigenvectors (H : Exponents 15) (x y : Fin 15 → Eisenstein)
    (hx : rowGram H *ᵥ x = (15 : Eisenstein) • x)
    (hh : eisensteinHeight x = eisensteinHeight y) (hn : eisensteinHeight y ≠ 0)
    (hgen : ∀ v : Fin 15 → Eisenstein, columnGram H *ᵥ v = (15 : Eisenstein) • v →
      ∃ z : Eisenstein, v = z • y) : False := by
  let w := (matrix H)ᴴ *ᵥ x
  have hw : columnGram H *ᵥ w = (15 : Eisenstein) • w := by
    change ((matrix H)ᴴ * matrix H) *ᵥ ((matrix H)ᴴ *ᵥ x) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← rowGram, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_smul]
  obtain ⟨z, hz⟩ := hgen w hw
  have hs : eisensteinHeight (z • y) = z.norm * eisensteinHeight y := by
    simp [eisensteinHeight, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  have hlen : eisensteinHeight w = 15 * eisensteinHeight x :=
    height_adjoint_mulVec H x 15 hx
  rw [hz, hs, hh] at hlen
  have hnorm := mul_right_cancel₀ hn hlen
  exact no_odd_five_norm 3 (by decide) 0 z hnorm

end Det15
