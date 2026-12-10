import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Det15

open Finset

/-- Verify a rational dual certificate for infeasibility of a linear system
with a nonnegative real unknown vector. -/
theorem rational_dual_excludes_nonnegative_solution {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (b y : m → ℚ)
    (hnonneg : ∀ j, 0 ≤ ∑ i, y i * A i j)
    (hnegative : ∑ i, y i * b i < 0) :
    ¬ ∃ x : n → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ i, ∑ j, (A i j : ℝ) * x j = b i) := by
  rintro ⟨x,hx,hAx⟩
  have hid : (∑ i, (y i : ℝ) * b i) = ∑ j, (∑ i, (y i : ℝ) * A i j) * x j := by
    simp_rw [← hAx, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [sum_mul]
  have hpos : ∀ j, 0 ≤ ∑ i, (y i : ℝ) * A i j := by
    intro j
    have h : (0 : ℝ) ≤ ((∑ i, y i * A i j : ℚ) : ℝ) := Rat.cast_nonneg.mpr (hnonneg j)
    simpa only [Rat.cast_sum, Rat.cast_mul] using h
  have hn : (((∑ i, y i * b i) : ℚ) : ℝ) < 0 := Rat.cast_lt_zero.mpr hnegative
  have hneg : (∑ i, (y i : ℝ) * b i) < 0 := by simpa only [Rat.cast_sum, Rat.cast_mul] using hn
  rw [hid] at hneg
  exact hneg.not_ge (sum_nonneg fun j _ => mul_nonneg (hpos j) (hx j))

end Det15
