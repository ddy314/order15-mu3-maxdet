import Det15.SpectralRectangle
import Det15.IsolateFrame

namespace Det15

open Finset Polynomial
open scoped Matrix ComplexOrder

/-- Principal restrictions to two unions of support components. The two
polynomials are for the Grams themselves, with eigenvalues 15 + 3λ. -/
structure RectangleShape where
  rows : ℕ
  cols : ℕ
  left : Polynomial ℂ
  right : Polynomial ℂ

def RectangleShape.occurs (d : RectangleShape) (H : Exponents 15) : Prop :=
  ∃ s t : Finset (Fin 15), s.card = d.rows ∧ t.card = d.cols ∧
    (∀ i ∈ s, ∀ j ∉ s, rowGram H i j = 0) ∧
    (∀ j ∈ t, ∀ i ∉ t, columnGram H i j = 0) ∧
    (((rowGram H).map toComplex).submatrix (Subtype.val : s → Fin 15) (Subtype.val : s → Fin 15)).charpoly = d.left ∧
    (((columnGram H).map toComplex).submatrix (Subtype.val : t → Fin 15) (Subtype.val : t → Fin 15)).charpoly = d.right

def RectangleShape.obstructed (d : RectangleShape) : Prop :=
  ∃ p q r : Polynomial ℂ, d.left = p*q ∧ d.right = p*r ∧
    IsCoprime q r ∧ p.roots.sum.re < (d.rows : ℝ) * d.cols

private theorem slice_psd (M : Matrix (Fin 15) (Fin 15) ℂ) (s t : Finset (Fin 15)) :
    let X := M.submatrix (Subtype.val : s → Fin 15) (Subtype.val : t → Fin 15)
    ((M * Mᴴ).submatrix (Subtype.val : s → Fin 15) (Subtype.val : s → Fin 15) - X * Xᴴ).PosSemidef := by
  let Y := M.submatrix (Subtype.val : s → Fin 15) (Subtype.val : ↥(tᶜ) → Fin 15)
  let X := M.submatrix (Subtype.val : s → Fin 15) (Subtype.val : t → Fin 15)
  have h : (M * Mᴴ).submatrix (Subtype.val : s → Fin 15) (Subtype.val : s → Fin 15) = X * Xᴴ + Y * Yᴴ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply, X, Y,
      Matrix.conjTranspose_apply]
    have e := sum_add_sum_compl t (fun k => M i.val k * star (M j.val k))
    rw [← sum_coe_sort t, ← sum_coe_sort tᶜ] at e
    exact e.symm
  dsimp only
  rw [h, add_comm, add_sub_cancel_right]
  exact Matrix.posSemidef_self_mul_conjTranspose Y

/-- A common factor bounds the mass of the entire rectangle, including
unions of several components on either side. -/
theorem RectangleShape.exclude {d : RectangleShape} (hd : d.obstructed)
    (H : Exponents 15) (h : d.occurs H) : False := by
  obtain ⟨p,q,r,hp,hq,hcop,hlt⟩ := hd
  obtain ⟨s,t,hs,ht,hs0,ht0,ha,hb⟩ := h
  rw [complexGram] at ha
  rw [complexColumnGram] at hb
  let M := complexMatrix H
  let A := (M * Mᴴ).submatrix (Subtype.val : s → Fin 15) (Subtype.val : s → Fin 15)
  let B := (Mᴴ * M).submatrix (Subtype.val : t → Fin 15) (Subtype.val : t → Fin 15)
  let X := M.submatrix (Subtype.val : s → Fin 15) (Subtype.val : t → Fin 15)
  have hcomm : A * X = X * B := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    erw [sum_coe_sort s (fun k => (M * Mᴴ) i.val k * M k j.val),
      sum_coe_sort t (fun k => M i.val k * (Mᴴ * M) k j.val)]
    have hfull := congrFun (congrFun (Matrix.mul_assoc M Mᴴ M) i.val) j.val
    change (∑ k, (M * Mᴴ) i.val k * M k j.val) = ∑ k, M i.val k * (Mᴴ * M) k j.val at hfull
    refine Eq.trans (sum_subset (subset_univ s) ?_) (hfull.trans (sum_subset (subset_univ t) ?_).symm)
    · intro k _ hk
      have he : (M * Mᴴ) i.val k = 0 := by
        rw [← show (rowGram H).map toComplex = M * Mᴴ from complexGram H]
        simp [hs0 i.val i.property k hk]
      rw [he, zero_mul]
    · intro k _ hk
      have he : (Mᴴ * M) k j.val = 0 := by
        rw [← show (columnGram H).map toComplex = Mᴴ * M from complexColumnGram H]
        simp [ht0 j.val j.property k hk]
      rw [he, mul_zero]
  have hpB : (B - Xᴴ * X).PosSemidef := by
    simpa only [B,X,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_conjTranspose]
      using slice_psd Mᴴ t s
  have hle := spectral_rectangle_of_common_factor X
    ((Matrix.isHermitian_mul_conjTranspose_self M).submatrix (Subtype.val : s → Fin 15))
    ((Matrix.isHermitian_conjTranspose_mul_self M).submatrix (Subtype.val : t → Fin 15))
    (slice_psd M s t) hpB hcomm (ha.trans hp) (hb.trans hq) hcop
  have hflat (i : s) (j : t) : Complex.normSq (X i j) = 1 :=
    complex_root_normSq (H i.val j.val)
  exact hlt.not_ge (by simpa [hflat, hs, ht, mul_comm] using hle)

/-- Bézout certificates may clear all rational denominators. -/
theorem coprime_of_integer_identity {f g : Polynomial ℂ}
    (a b : Polynomial ℂ) (d : ℕ) (hd : d ≠ 0) (h : a*f + b*g = ↑d) : IsCoprime f g := by
  refine ⟨C (d : ℂ)⁻¹ * a, C (d : ℂ)⁻¹ * b, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_natCast (C : ℂ →+* Polynomial ℂ),
    ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hd), map_one]

end Det15
