import Det15.ComplexModel
import Det15.Envelope

namespace Det15

open scoped Matrix ComplexOrder
open Finset

/-- Twice the energy `Q`. This expression uses all ordered row pairs. -/
def twiceEnergy {n : ℕ} (H : Exponents n) : ℤ :=
  (∑ i, ∑ j, (rowGram H i j).norm) - (n : ℤ)^3

theorem rowGram_star_apply {n : ℕ} (H : Exponents n) (i j : Fin n) :
    star (rowGram H i j) = rowGram H j i := by
  have h : (rowGram H)ᴴ = rowGram H := by simp [rowGram]
  exact congr_fun (congr_fun h j) i

theorem twiceEnergy_eq_sum {n : ℕ} (H : Exponents n) :
    twiceEnergy H = 2 * ∑ i, ∑ j ∈ univ.filter (i < ·), (rowGram H i j).norm := by
  let m := fun i j => (rowGram H i j).norm
  let a := fun i j => if i < j then m i j else 0
  have hm i j : m i j = m j i := by
    have h := congrArg QuadraticAlgebra.norm (rowGram_star_apply H i j)
    simpa only [QuadraticAlgebra.norm_star] using h
  have he i j : m i j = a i j + a j i + (if i = j then (n : ℤ)^2 else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [a, h, h.ne, h.not_gt]
    · simp [m, a]
    · simp [a, h, h.ne', h.not_gt, hm i j]
  have ha : ∑ i, ∑ j, a i j = ∑ i, ∑ j ∈ univ.filter (i < ·), m i j := by
    simp only [a, sum_filter]
  change (∑ i, ∑ j, m i j) - (n : ℤ)^3 = _
  have hsum : (∑ i, ∑ j, m i j) = (∑ i, ∑ j,
      (a i j + a j i + (if i = j then (n : ℤ)^2 else 0))) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
  rw [hsum]
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := fun i j => a j i), ha]
  simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem trace_gram_sq {n : ℕ} (H : Exponents n) :
    Matrix.trace (((rowGram H).map toComplex) * ((rowGram H).map toComplex)) =
      ((twiceEnergy H + (n : ℤ)^3 : ℤ) : ℂ) := by
  simp only [twiceEnergy, sub_add_cancel, Int.cast_sum, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.map_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [toComplex_norm, ← rowGram_star_apply H i j, toComplex_star]

/-- Exponents of the conjugate transpose. -/
def adjointExponents {n : ℕ} (H : Exponents n) : Exponents n := fun i j => -H j i

theorem matrix_adjointExponents {n : ℕ} (H : Exponents n) :
    matrix (adjointExponents H) = (matrix H)ᴴ := by
  exact Matrix.ext fun i j => (star_root (H j i)).symm

theorem rowGram_adjointExponents {n : ℕ} (H : Exponents n) :
    rowGram (adjointExponents H) = columnGram H := by
  simp [rowGram, columnGram, matrix_adjointExponents]

theorem twiceEnergy_adjoint {n : ℕ} (H : Exponents n) :
    twiceEnergy (adjointExponents H) = twiceEnergy H := by
  let A := complexMatrix H
  have hA : complexMatrix (adjointExponents H) = Aᴴ := by
    apply Matrix.ext
    intro i j
    change toComplex (root (-H j i)) = star (toComplex (root (H j i)))
    rw [← toComplex_star, star_root]
  have h₁ := trace_gram_sq (adjointExponents H)
  have h₂ := trace_gram_sq H
  rw [complexGram, hA, Matrix.conjTranspose_conjTranspose] at h₁
  rw [complexGram] at h₂
  have ht : ((Aᴴ * A) * (Aᴴ * A)).trace = ((A * Aᴴ) * (A * Aᴴ)).trace := by
    calc
      _ = ((Aᴴ * A * Aᴴ) * A).trace := by simp only [Matrix.mul_assoc]
      _ = (A * (Aᴴ * A * Aᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hc := h₁.symm.trans (ht.trans h₂)
  have he : twiceEnergy (adjointExponents H) + (n : ℤ)^3 = twiceEnergy H + (n : ℤ)^3 := by
    exact_mod_cast hc
  exact add_right_cancel he

private theorem trace_sq_spectrum {G : Matrix (Fin 15) (Fin 15) ℂ} (h : G.IsHermitian) :
    (G * G).trace = ∑ i, ((h.eigenvalues i : ℂ)^2) := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix (Fin 15) (Fin 15) ℂ) h.eigenvectorUnitary
  let D : Matrix (Fin 15) (Fin 15) ℂ := Matrix.diagonal fun i => (h.eigenvalues i : ℂ)
  have he : G = e D := h.spectral_theorem
  rw [show G * G = e (D * D) by rw [map_mul, ← he]]
  change ((h.eigenvectorUnitary : Matrix (Fin 15) (Fin 15) ℂ) * (D * D) *
    star (h.eigenvectorUnitary : Matrix (Fin 15) (Fin 15) ℂ)).trace = _
  rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem h.eigenvectorUnitary.2,
    Matrix.one_mul]
  simp [D, Matrix.diagonal_mul_diagonal, pow_two]

/-- The order-15 energy cutoff of Section 3.1, expressed without floating-point arithmetic. -/
theorem high_energy_excluded (H : Exponents 15) (hE : 342 ≤ twiceEnergy H) :
    squaredDet H < bound := by
  let G := (rowGram H).map toComplex
  have hpsd : G.PosSemidef := by
    change ((rowGram H).map toComplex).PosSemidef
    rw [complexGram]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  let e := hpsd.isHermitian.eigenvalues
  have hsum : ∑ i, e i = 225 := by
    have h := hpsd.isHermitian.trace_eq_sum_eigenvalues
    have ht : G.trace = 225 := by
      have h15 : toComplex (15 : Eisenstein) = 15 := map_natCast toComplex 15
      norm_num [G, Matrix.trace, Matrix.diag_apply, h15]
    rw [ht] at h
    have hh := congrArg Complex.re h
    simpa [e] using hh.symm
  have hsq : ∑ i, (e i)^2 = (twiceEnergy H : ℝ) + 3375 := by
    have h : (∑ i, ((e i : ℂ)^2)) = ((twiceEnergy H + (15 : ℤ)^3 : ℤ) : ℂ) :=
      (trace_sq_spectrum hpsd.isHermitian).symm.trans (trace_gram_sq H)
    have hh := congrArg Complex.re h
    push_cast at hh
    norm_num at hh
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hh
  have hV : ∑ i, (e i - 15)^2 = (twiceEnergy H : ℝ) := by
    simp_rw [show ∀ u : ℝ, (u - 15)^2 = u^2 - 30*u + 225 by intro; ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, hsq]
    norm_num
    ring
  have hp := spectrum_high_energy (x := e) hpsd.eigenvalues_nonneg hsum (by
    rw [hV]
    exact_mod_cast hE)
  have hdet : G.det = (squaredDet H : ℂ) := by
    rw [show G.det = toComplex (rowGram H).det from (RingHom.map_det toComplex.toRingHom _).symm,
      det_rowGram, AlgHom.commutes]
    rfl
  have hd := hpsd.isHermitian.det_eq_prod_eigenvalues
  rw [hdet] at hd
  have hd' : (squaredDet H : ℝ) = ∏ i, e i := by
    apply Complex.ofReal_injective
    push_cast
    exact hd
  rw [← hd'] at hp
  exact_mod_cast hp

end Det15
