import Det15.PrincipalMinors
import Mathlib.Analysis.MeanInequalities

namespace Det15

open Finset
open scoped Matrix ComplexOrder

private theorem prod_le_mean_pow {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) : (∏ i, z i) ≤ ((∑ i, z i) / n)^n := by
  have hm : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean (univ : Finset (Fin n)) (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simpa using hm) (fun i _ => hz i)
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at h
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg (prod_nonneg fun i _ => hz i) _) h hm.le
  rw [← Real.rpow_mul (prod_nonneg fun i _ => hz i), inv_mul_cancel₀ hm.ne',
    Real.rpow_one, Real.rpow_natCast] at hp
  exact hp

/-- Schur complementation and AM–GM bound the determinant of a positive definite
bipartite component using its cross energy and the size of one side. -/
theorem det_bipartite_le {m n : ℕ} (hn : 0 < n) (X : Matrix (Fin m) (Fin n) ℂ)
    (hG : (Matrix.fromBlocks ((5 : ℂ) • 1) X Xᴴ ((5 : ℂ) • 1)).PosDef) :
    (∑ j, ∑ i, Complex.normSq (X i j)) ≤ 25 * n ∧
    (Matrix.fromBlocks ((5 : ℂ) • 1) X Xᴴ ((5 : ℂ) • 1)).det.re ≤
      (5 : ℝ)^m * (5 - (∑ j, ∑ i, Complex.normSq (X i j)) / (5*n))^n := by
  let A : Matrix (Fin m) (Fin m) ℂ := (5 : ℂ) • 1
  let C : Matrix (Fin n) (Fin n) ℂ := (5 : ℂ) • 1
  let G := Matrix.fromBlocks A X Xᴴ C
  have hA : A.PosDef := hG.submatrix Sum.inl_injective
  let _ := hA.isUnit.invertible
  let S := C - Xᴴ * A⁻¹ * X
  have hdet : G.det = A.det * S.det := by
    change (Matrix.fromBlocks A X Xᴴ C).det = _
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have hS : S.PosDef := by
    apply ((Matrix.PosDef.fromBlocks₁₁ X C hA).mp hG.posSemidef).posDef_iff_det_ne_zero.mpr
    intro hz
    exact hG.det_pos.ne' (hdet.trans (by rw [hz, mul_zero]))
  have hAinv : A⁻¹ = ((5 : ℂ)⁻¹) • 1 := by
    have hM : (((5 : ℂ)⁻¹) • 1 : Matrix (Fin m) (Fin m) ℂ) * A = 1 := by
      change ((5 : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ)) * (5 : ℂ) • 1 = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ (by norm_num), one_smul]
    exact Matrix.inv_eq_left_inv hM
  have hd (j : Fin n) : (S j j).re = 5 - (∑ i, Complex.normSq (X i j)) / 5 := by
    simp only [S, hAinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.sub_apply,
      Complex.sub_re, Matrix.smul_apply, smul_eq_mul, C, Matrix.one_apply_eq, mul_one]
    congr 1
    rw [Matrix.mul_apply, show (5 : ℂ)⁻¹ = Complex.ofReal ((5 : ℝ)⁻¹) by norm_num]
    rw [Complex.re_ofReal_mul, Complex.re_sum, div_eq_mul_inv, mul_comm]
    refine congrArg (· * (5 : ℝ)⁻¹) (sum_congr rfl fun i _ => ?_)
    change ((starRingEnd ℂ (X i j)) * X i j).re = Complex.normSq (X i j)
    rw [← Complex.normSq_eq_conj_mul_self]
    rfl
  have hd0 (j : Fin n) : 0 ≤ (S j j).re := (Complex.nonneg_iff.mp hS.posSemidef.diag_nonneg).1
  have hdSum : (∑ j, (S j j).re) / n = 5 - (∑ j, ∑ i, Complex.normSq (X i j)) / (5*n) := by
    simp_rw [hd]
    rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hSbound := (det_le_diag_product hS).trans (prod_le_mean_pow hn _ hd0)
  rw [hdSum] at hSbound
  have hAdet : A.det = Complex.ofReal ((5 : ℝ)^m) := by
    simp [A]
  have hmean : 0 ≤ (∑ j, (S j j).re) / n := by
    exact div_nonneg (sum_nonneg fun j _ => hd0 j) (Nat.cast_nonneg n)
  rw [hdSum] at hmean
  have hmul := (div_le_iff₀ (show 0 < (5 : ℝ) * n by positivity)).mp (sub_nonneg.mp hmean)
  refine ⟨by linarith only [hmul], ?_⟩
  change G.det.re ≤ _
  rw [hdet, hAdet, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left hSbound (by positivity)

private theorem bipartite_numbers (m n : ℕ) (hn : 0 < n) (hmn : n ≤ m)
    (hlo : 12 ≤ m+n) (hhi : m+n ≤ 15) :
    (5 : ℚ)^m * (5 - (max 11 (m+n-1) : ℕ) / (5*n : ℚ))^n * 15^15 < (bound : ℚ) * 5^(m+n) := by
  have hn' : n ≤ 7 := by omega
  have hmLo : 6 ≤ m := by omega
  have hmHi : m ≤ 14 := by omega
  interval_cases n <;> interval_cases m <;> norm_num [bound] at *

/-- A connected bipartite component of order twelve through fifteen with
integral positive edge weights fails the principal-minor test. The numerical
hypothesis is the lower bound on the weight from connectivity. -/
theorem bipartite_component_below_threshold {m n : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (hlo : 12 ≤ m+n) (hhi : m+n ≤ 15) (X : Matrix (Fin m) (Fin n) ℂ)
    (hG : (Matrix.fromBlocks ((5 : ℂ) • 1) X Xᴴ ((5 : ℂ) • 1)).PosDef)
    (hweight : (max 11 (m+n-1) : ℕ) ≤ ∑ j, ∑ i, Complex.normSq (X i j)) :
    (Matrix.fromBlocks ((5 : ℂ) • 1) X Xᴴ ((5 : ℂ) • 1)).det.re * 15^15 <
      (bound : ℝ) * 5^(m+n) := by
  let q := ∑ j, ∑ i, Complex.normSq (X i j)
  obtain ⟨hcap, hb⟩ := det_bipartite_le hn X hG
  change q ≤ 25 * n at hcap
  have hd : 0 < (5 : ℝ) * n := by positivity
  have hl : 0 ≤ 5 - q / (5*n) := by
    apply sub_nonneg.mpr ((div_le_iff₀ hd).mpr _)
    linarith
  have hs := sub_le_sub_left (div_le_div_of_nonneg_right hweight hd.le) (5 : ℝ)
  have hle := hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hs n) (by positivity))
  refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_lt ?_
  have hq := (Rat.cast_lt (K := ℝ)).mpr (bipartite_numbers m n hn hmn hlo hhi)
  simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_intCast] using hq

end Det15
