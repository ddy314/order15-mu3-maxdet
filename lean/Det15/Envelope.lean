import Det15.Model
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Det15

open Finset Set

/-- A quadratic majorant of the logarithm on `(0,r]`, tangent at `1` and exact at `r`. -/
private theorem log_quadratic {r x : ℝ} (hr : 2 ≤ r) (hx : 0 < x) (hxr : x ≤ r) :
    Real.log x ≤ (x - 1) - ((r - 1 - Real.log r) / (r - 1)^2) * (x - 1)^2 := by
  let c := (r - 1 - Real.log r) / (r - 1)^2
  let f := fun u : ℝ => Real.log u - (u - 1) + c * (u - 1)^2
  have hr' : 1 < r := by linarith
  have hc : 0 < c :=
    div_pos (sub_pos.mpr (Real.log_lt_sub_one_of_pos (by linarith) hr'.ne'))
      (sq_pos_of_ne_zero (by linarith))
  have hc' : c ≤ 1 / r := by
    apply (div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hr'.ne'))).2
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < r by linarith)
    have hir : r * r⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    rw [one_div, mul_comm]
    linarith only [h, show (r - 1)^2 * r⁻¹ = r - 2 + r⁻¹ by
      calc
        (r - 1)^2 * r⁻¹ = (r - 2) * (r * r⁻¹) + r⁻¹ := by ring
        _ = _ := by rw [hir, mul_one]]
  have hc'' : c ≤ 1 / 2 := hc'.trans (one_div_le_one_div_of_le (by norm_num) hr)
  let m := (2 * c)⁻¹
  have hcm : 2 * c * m = 1 := mul_inv_cancel₀ (by positivity)
  have hm : 1 ≤ m := by
    by_contra! h
    nlinarith [mul_pos (show 0 < 2*c by positivity) (sub_pos.mpr h)]
  have hd (u : ℝ) (hu : 0 < u) :
      HasDerivAt f ((u - 1) * (2 * c * u - 1) / u) u := by
    have h₁ := (Real.hasDerivAt_log hu.ne').sub ((hasDerivAt_id u).sub_const 1)
    have h₂ := (((hasDerivAt_id u).sub_const 1).pow 2).const_mul c
    convert h₁.add h₂ using 1 <;> first | rfl | (dsimp; field_simp; ring)
  have mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
      (hs : ∀ u ∈ Icc a b, 0 ≤ (u - 1) * (2 * c * u - 1) / u) : f a ≤ f b := by
    have hpos : ∀ u ∈ Icc a b, 0 < u := fun u hu => ha.trans_le hu.1
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun u hu => (hd u (hpos u hu)).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (hpos u (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    rw [(hd u (hpos u (interior_subset hu))).deriv]
    exact hs u (interior_subset hu)
  have anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
      (hs : ∀ u ∈ Icc a b, (u - 1) * (2 * c * u - 1) / u ≤ 0) : f b ≤ f a := by
    have hpos : ∀ u ∈ Icc a b, 0 < u := fun u hu => ha.trans_le hu.1
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun u hu => (hd u (hpos u hu)).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (hpos u (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    rw [(hd u (hpos u (interior_subset hu))).deriv]
    exact hs u (interior_subset hu)
  have hf1 : f 1 = 0 := by simp [f]
  have hfr : f r = 0 := by
    change Real.log r - (r - 1) + (r - 1 - Real.log r) / (r - 1)^2 * (r - 1)^2 = 0
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hr'.ne'))]
    ring
  have hfx : f x ≤ 0 := by
    rcases le_or_gt x 1 with h | h
    · rw [← hf1]
      apply mono hx h
      intro u hu
      have hu' : 2 * c * u ≤ 2 * c * m :=
        mul_le_mul_of_nonneg_left (hu.2.trans hm) (by positivity)
      rw [hcm] at hu'
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu.2)
        (sub_nonpos.mpr hu')) (hx.le.trans hu.1)
    rcases le_or_gt x m with h' | h'
    · rw [← hf1]
      apply anti (by norm_num) h.le
      intro u hu
      have hu' : 2 * c * u ≤ 2 * c * m :=
        mul_le_mul_of_nonneg_left (hu.2.trans h') (by positivity)
      rw [hcm] at hu'
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.1]) (by linarith)) (by linarith [hu.1])
    · rw [← hfr]
      apply mono hx hxr
      intro u hu
      have hu' : 2 * c * m ≤ 2 * c * u :=
        mul_le_mul_of_nonneg_left (h'.le.trans hu.1) (by positivity)
      rw [hcm] at hu'
      exact div_nonneg (mul_nonneg (by linarith [hu.1]) (by linarith)) (by linarith [hu.1])
  change Real.log x - (x - 1) + c * (x - 1)^2 ≤ 0 at hfx
  change Real.log x ≤ (x - 1) - c * (x - 1)^2
  linarith

private def envelope (t : ℝ) : ℝ := (15 - t)^14 * (15 + 14 * t)

private theorem envelope_antitone : AntitoneOn envelope (Icc 0 15) := by
  have hd (t : ℝ) : HasDerivAt envelope (-(210 : ℝ) * t * (15 - t)^13) t := by
    have hp := ((hasDerivAt_id t).const_sub 15).pow 14
    have hq := ((hasDerivAt_id t).const_mul 14).const_add 15
    convert hp.mul hq using 1 <;> first | rfl | (dsimp; ring)
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 15)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  intro t ht
  have h := interior_subset ht
  have ht₀ : 0 ≤ t := h.1
  have ht₁ : 0 ≤ 15 - t := sub_nonneg.mpr h.2
  rw [(hd t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (pow_nonneg ht₁ _)

/-- The order-15 spectral cutoff in `sec:energyQ`, stated using the centred second moment. -/
theorem spectrum_high_energy {x : Fin 15 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 225) (henergy : 342 ≤ ∑ i, (x i - 15)^2) :
    (∏ i, x i) < (bound : ℝ) := by
  by_cases hzero : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [prod_eq_zero (mem_univ i) hi]
    norm_num [bound]
  have hpos i : 0 < x i := lt_of_le_of_ne (hx i) (fun h => hzero ⟨i, h.symm⟩)
  let v := ∑ i, (x i - 15)^2
  let t := Real.sqrt (v / 210)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htv : 210 * t^2 = v := by
    have h := Real.sq_sqrt (show 0 ≤ v / 210 by positivity)
    dsimp [t]
    linarith
  have htlow : 319 / 250 ≤ t := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < t + 319 / 250 by linarith)
    change 342 ≤ v at henergy
    nlinarith
  have hxlt i : x i < 225 := by
    have hi : (univ.erase i : Finset (Fin 15)).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem (mem_univ i)]
      norm_num
    have h := sum_pos (s := univ.erase i) (f := x)
      (fun j _ => hpos j) hi
    have hh := sum_erase_add (s := univ) x (mem_univ i)
    linarith
  have hv' : v < 47250 := by
    have hsq : ∑ i, x i^2 < ∑ i, 225 * x i :=
      sum_lt_sum_of_nonempty (by simp) fun i _ => by nlinarith [mul_pos (hpos i) (sub_pos.mpr (hxlt i))]
    rw [← mul_sum, hsum] at hsq
    have hv : v = (∑ i, x i^2) - 30 * (∑ i, x i) + 3375 := by
      dsimp [v]
      simp_rw [show ∀ u : ℝ, (u - 15)^2 = u^2 - 30 * u + 225 by intro; ring,
        sum_add_distrib, sum_sub_distrib, ← mul_sum]
      norm_num
    linarith
  have hthi : t < 15 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t + 15 by positivity)]
  let p := 15 - t
  let q := 15 + 14 * t
  have hp : 0 < p := sub_pos.mpr hthi
  have hq : 0 < q := by dsimp [q]; positivity
  have hqp : 2 ≤ q / p := by
    apply (le_div_iff₀ hp).2
    dsimp [p, q]
    linarith
  have hmax (i : Fin 15) : x i ≤ q := by
    have hc := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := fun j => x j - 15)
    have hcard : (univ.erase i : Finset (Fin 15)).card = 14 := by simp
    have h₁ := sum_erase_add (s := univ) (fun j => x j - 15) (mem_univ i)
    have h₂ := sum_erase_add (s := univ) (fun j => (x j - 15)^2) (mem_univ i)
    have hs : ∑ j, (x j - 15) = 0 := by rw [sum_sub_distrib, hsum]; norm_num
    rw [hs] at h₁
    rw [hcard] at hc
    norm_num only [Nat.cast_ofNat] at hc
    change _ + _ = v at h₂
    have hsq : (x i - 15)^2 ≤ (14*t)^2 := by
      rw [show (∑ j ∈ univ.erase i, (x j - 15)) = -(x i - 15) by linarith] at hc
      nlinarith
    dsimp [q]
    by_contra! hh
    have h₃ : 0 < (x i - 15 - 14*t) * (x i - 15 + 14*t) := by
      apply mul_pos <;> linarith
    nlinarith
  let r := q/p
  have hmom₁ : ∑ i, (x i / p - 1) = r - 1 := by
    rw [sum_sub_distrib, ← sum_div, hsum]
    norm_num
    dsimp [r, q, p]
    field_simp [show 15 - t ≠ 0 from hp.ne']
    ring
  have hmom₂ : ∑ i, (x i / p - 1)^2 = (r - 1)^2 := by
    have he (u : ℝ) : (u / p - 1)^2 = ((u-15)^2 + 2*t*(u-15) + t^2) / p^2 := by
      field_simp
      dsimp [p]
      ring
    simp_rw [he]
    rw [← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, hsum]
    norm_num
    change (v + 15 * t^2) / p^2 = _
    rw [← htv]
    dsimp [r, q]
    field_simp [hp.ne']
    dsimp [p]
    ring
  let c := (r - 1 - Real.log r) / (r - 1)^2
  have hl (i : Fin 15) : Real.log (x i / p) ≤ (x i/p - 1) - c*(x i/p - 1)^2 :=
    log_quadratic hqp (div_pos (hpos i) hp) (div_le_div_of_nonneg_right (hmax i) hp.le)
  have hl' := sum_le_sum (s := univ) fun i _ => hl i
  rw [sum_sub_distrib, ← mul_sum, hmom₁, hmom₂] at hl'
  have hr : 1 < r := by change 1 < q / p; linarith
  have hc : c * (r - 1)^2 = r - 1 - Real.log r :=
    div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hr.ne'))
  rw [hc] at hl'
  simp_rw [Real.log_div (hpos _).ne' hp.ne'] at hl'
  rw [sum_sub_distrib, ← Real.log_prod (fun i _ => (hpos i).ne')] at hl'
  norm_num at hl'
  have hlog : Real.log (∏ i, x i) ≤ Real.log (envelope t) := by
    change Real.log (∏ i, x i) ≤ Real.log (p^14*q)
    rw [Real.log_mul (pow_ne_zero _ hp.ne') hq.ne', Real.log_pow]
    have hrlog : Real.log r = Real.log q - Real.log p := Real.log_div hq.ne' hp.ne'
    norm_num
    linarith
  have hp' : 0 < envelope t := by change 0 < p^14*q; positivity
  have hprod := (Real.log_le_log_iff (prod_pos fun i _ => hpos i) hp').mp hlog
  refine (hprod.trans (envelope_antitone ?_ ⟨ht0, hthi.le⟩ htlow)).trans_lt ?_
  · norm_num
  · norm_num [envelope, bound]

end Det15
