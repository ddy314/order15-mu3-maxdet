import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Det15

open scoped Matrix

/-- An exact model of the Eisenstein integers, with basis `1, ω`. -/
abbrev Eisenstein := QuadraticAlgebra ℤ (-1) (-1)

abbrev Phase := ZMod 3
abbrev Exponents (n : ℕ) := Matrix (Fin n) (Fin n) Phase

def root (e : Phase) : Eisenstein := ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩] e

@[simp] theorem root_zero : root 0 = 1 := rfl

theorem root_mul (a b : Phase) : root (a + b) = root a * root b := by
  fin_cases a <;> fin_cases b <;> decide

@[simp] theorem star_root (a : Phase) : star (root a) = root (-a) := by
  fin_cases a <;> decide

theorem root_sub (a b : Phase) : root (a - b) = root a * star (root b) := by
  rw [sub_eq_add_neg, root_mul, star_root]

def matrix {n : ℕ} (H : Exponents n) : Matrix (Fin n) (Fin n) Eisenstein :=
  fun i j => root (H i j)

def rowGram {n : ℕ} (H : Exponents n) : Matrix (Fin n) (Fin n) Eisenstein :=
  matrix H * (matrix H)ᴴ

def columnGram {n : ℕ} (H : Exponents n) : Matrix (Fin n) (Fin n) Eisenstein :=
  (matrix H)ᴴ * matrix H

def squaredDet {n : ℕ} (H : Exponents n) : ℤ := (matrix H).det.norm

def bound : ℤ := 2 ^ 22 * 3 ^ 20 * 19

theorem gram_intertwines {n : ℕ} (H : Exponents n) :
    rowGram H * matrix H = matrix H * columnGram H := by
  exact Matrix.mul_assoc _ _ _

theorem det_rowGram {n : ℕ} (H : Exponents n) :
    (rowGram H).det = algebraMap ℤ Eisenstein (squaredDet H) := by
  rw [rowGram, Matrix.det_mul, Matrix.det_conjTranspose, squaredDet,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star]

theorem rowGram_apply {n : ℕ} (H : Exponents n) (i j : Fin n) :
    rowGram H i j = ∑ k : Fin n, root (H i k - H j k) := by
  simp [rowGram, matrix, Matrix.mul_apply, root_sub]

@[simp] theorem rowGram_diag {n : ℕ} (H : Exponents n) (i : Fin n) :
    rowGram H i i = (n : Eisenstein) := by
  simp [rowGram_apply]

end Det15
