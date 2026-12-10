import Det15.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Det15

open Finset

def rowColour {n : ℕ} (H : Exponents n) (i : Fin n) : Phase := ∑ k, H i k

private def reMod : Eisenstein →+ Phase where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := by simp

private def imMod : Eisenstein →+ Phase where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := by simp

private theorem root_imMod (e : Phase) : imMod (root e) = e := by
  fin_cases e <;> rfl

private theorem root_sumMod (e : Phase) : reMod (root e) + imMod (root e) = 1 := by
  fin_cases e <;> decide

theorem gram_imMod_eq_colour {n : ℕ} (H : Exponents n) (i j : Fin n) :
    ((rowGram H i j).im : Phase) = rowColour H i - rowColour H j := by
  change imMod (rowGram H i j) = _
  simp [rowGram_apply, rowColour, sum_sub_distrib, root_imMod]

theorem gram_coords_mod {n : ℕ} (H : Exponents n) (i j : Fin n) :
    ((rowGram H i j).re + (rowGram H i j).im : ℤ) % 3 = n % 3 := by
  have h : (reMod + imMod) (rowGram H i j) = (n : Phase) := by
    simp [rowGram_apply, root_sumMod]
  change ((rowGram H i j).re : Phase) + ((rowGram H i j).im : Phase) = (n : Phase) at h
  rw [← Int.cast_add, ← Int.cast_natCast] at h
  exact (ZMod.intCast_eq_intCast_iff' _ _ 3).mp h

theorem norm_nonneg (z : Eisenstein) : 0 ≤ z.norm := by
  simp only [QuadraticAlgebra.norm_def]
  nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]

theorem norm_eq_zero {z : Eisenstein} : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    simp only [QuadraticAlgebra.norm_def] at h
    have h₁ : z.re ^ 2 = 0 := by
      nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]
    have h₂ : z.im ^ 2 = 0 := by
      nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]
    exact QuadraticAlgebra.ext (sq_eq_zero_iff.mp h₁) (sq_eq_zero_iff.mp h₂)
  · rintro rfl
    exact QuadraticAlgebra.norm_zero

private theorem norm_mod_nine (z : Eisenstein) (h : (z.re + z.im) % 3 = 0) :
    z.norm % 9 = if z.im % 3 = 0 then 0 else 3 := by
  let k := (z.re + z.im) / 3
  let l := z.im / 3
  let r := z.im % 3
  have hk : z.re + z.im = 3 * k := by dsimp [k]; omega
  have hl : z.im = 3 * l + r := by dsimp [l, r]; omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
  have hnorm : z.norm = 9 * (k ^ 2 - k * z.im + 3 * l ^ 2 + 2 * l * r) + 3 * r ^ 2 := by
    simp only [QuadraticAlgebra.norm_def]
    linear_combination (z.re - 2 * z.im + 3 * k) * hk + 3 * (z.im + 3 * l + r) * hl
  change z.norm % 9 = if r = 0 then 0 else 3
  rw [hnorm, Int.add_emod, Int.mul_emod]
  rcases hr with hr | hr | hr <;> simp [hr]

/-- The local congruences and the same-colour divisibility from `lem:colours`. -/
theorem gram_colour_arithmetic {n : ℕ} (H : Exponents n) (hn : n % 3 = 0) (i j : Fin n) :
    (rowColour H i = rowColour H j → ∃ z : Eisenstein, rowGram H i j = 3 * z) ∧
    (rowGram H i j).norm % 9 = (if rowColour H i = rowColour H j then 0 else 3) := by
  let g := rowGram H i j
  have hn' : (n : ℤ) % 3 = 0 := by exact_mod_cast hn
  have hsum : (g.re + g.im) % 3 = 0 := (gram_coords_mod H i j).trans hn'
  have him : g.im % 3 = 0 ↔ rowColour H i = rowColour H j := by
    change g.im % (3 : ℕ) = (0 : ℤ) % (3 : ℕ) ↔ _
    rw [← ZMod.intCast_eq_intCast_iff' g.im 0 3]
    rw [gram_imMod_eq_colour, Int.cast_zero, sub_eq_zero]
  refine ⟨?_, ?_⟩
  swap
  · change g.norm % 9 = _
    simpa only [him] using norm_mod_nine g hsum
  intro he
  have hi := him.mpr he
  have hr : g.re % 3 = 0 := by omega
  use ⟨g.re / 3, g.im / 3⟩
  change g = 3 * _
  apply QuadraticAlgebra.ext <;>
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat, mul_zero, zero_mul, add_zero] <;> omega

theorem gram_different_colours {n : ℕ} (H : Exponents n) (hn : n % 3 = 0) (i j : Fin n)
    (h : rowColour H i ≠ rowColour H j) : 3 ≤ (rowGram H i j).norm := by
  have hm := (gram_colour_arithmetic H hn i j).2
  rw [if_neg h] at hm
  have hp := norm_nonneg (rowGram H i j)
  omega

end Det15
