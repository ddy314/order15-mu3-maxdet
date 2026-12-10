import Det15.Envelope
import Mathlib.Analysis.Matrix.Order

namespace Det15

open Finset Set

private theorem log_fourth_majorant (L x : ℝ) (hL : 1 ≤ L)
    (hx : -1 < x) (hcap : 1+x ≤ L) :
    Real.log (1+x) ≤ x - x^2/2 + x^3/3 - x^4/(4*L) := by
  let f (t : ℝ) := t - t^2/2 + t^3/3 - t^4/(4*L) - Real.log (1+t)
  have hL' : 0 < L := by linarith
  have hderiv {t : ℝ} (ht : -1 < t) :
      HasDerivAt f (t^3 * (L - (1+t)) / ((1+t)*L)) t := by
    have hpos : 0 < 1+t := by linarith
    have h := hasDerivAt_id t
    have hlog := (h.const_add 1).log hpos.ne'
    convert (((h.sub ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).sub
      ((h.pow 4).div_const (4*L))).sub hlog using 1 <;>
      first | rfl | (dsimp; field_simp [hpos.ne', hL'.ne']; ring)
  have hsign {t : ℝ} (ht : -1 < t) (ht' : 1+t ≤ L) :
      0 ≤ (L - (1+t)) / ((1+t)*L) := by
    exact div_nonneg (sub_nonneg.mpr ht') (mul_nonneg (by linarith) hL'.le)
  have h0 : f 0 = 0 := by simp [f]
  have hfx : f 0 ≤ f x := by
    rcases le_or_gt x 0 with hneg | hpos
    · apply antitoneOn_of_deriv_nonpos (D := Icc x 0) (convex_Icc _ _)
        (fun t ht => (hderiv (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv (hx.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_) (left_mem_Icc.mpr hneg) (right_mem_Icc.mpr hneg) hneg
      have hs : -1 < t := hx.trans_le (interior_subset ht).1
      have ht0 : t ≤ 0 := (interior_subset ht).2
      rw [(hderiv hs).deriv, mul_div_assoc]
      have hneg : t^3 ≤ 0 := by
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht0
      exact mul_nonpos_of_nonpos_of_nonneg hneg (hsign hs (by linarith))
    · apply monotoneOn_of_deriv_nonneg (D := Icc 0 x) (convex_Icc _ _)
        (fun t ht => (hderiv (by have := ht.1; linarith)).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv (by have := (interior_subset ht).1; linarith)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_) (left_mem_Icc.mpr hpos.le) (right_mem_Icc.mpr hpos.le) hpos.le
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have htX : t ≤ x := (interior_subset ht).2
      have hs : -1 < t := by linarith
      rw [(hderiv hs).deriv, mul_div_assoc]
      exact mul_nonneg (pow_nonneg ht0 _) (hsign hs (by linarith))
  rw [h0] at hfx
  exact sub_nonneg.mp hfx

private theorem log_shifted_majorant (L y : ℝ) (hL : 15 ≤ L) (hy : 0 < y) (hcap : y ≤ L) :
    Real.log (y/15) ≤ (y-15)/15 - (y-15)^2/450 + (y-15)^3/10125 -
      (y-15)^4/(13500*L) := by
  have hL' : 1 ≤ L / 15 := by linarith
  have hx : -1 < (y-15)/15 := by linarith
  have hl : 1 + (y-15)/15 = y/15 := by ring
  have hh := log_fourth_majorant (L/15) ((y-15)/15) hL' hx
    (by rw [hl]; linarith)
  rw [hl] at hh
  convert hh using 1
  field_simp [show L ≠ 0 by linarith]
  ring

/-- A fourth-moment bound for a positive spectrum of mean fifteen. Here
`u` is the normalized energy, `W` bounds the cubic term, and `d` bounds
the number of eigenvalues different from fifteen. -/
theorem spectrum_product_fourth_moment {ι : Type*} [Fintype ι] (y : ι → ℝ)
    (hy : ∀ i, 0 < y i) {L W u : ℝ} {d : ℕ} (hd : 0 < d) (hL : 15 ≤ L)
    (hcap : ∀ i, y i ≤ L) (hsum : ∑ i, (y i-15) = 0)
    (h2 : ∑ i, (y i-15)^2 = 18*u) (h3 : ∑ i, (y i-15)^3 ≤ 162*W)
    (hrank : (univ.filter fun i => y i ≠ 15).card ≤ d) :
    (∏ i, y i) ≤ (15 : ℝ)^Fintype.card ι *
      Real.exp (-u/25 + 2*W/125 - 3*u^2/(125*L*d)) := by
  classical
  let z := fun i => y i - 15
  let s := univ.filter fun i => y i ≠ 15
  have hrestrict (k : ℕ) (hk : k ≠ 0) : ∑ i ∈ s, z i ^ k = ∑ i, z i ^ k := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have he : y i = 15 := by
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_univ _, hn⟩)
    simp [z, he, zero_pow hk]
  have hj : (∑ i, z i ^ 2)^2 ≤ (d : ℝ) * ∑ i, z i ^ 4 := by
    have hc := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => z i ^ 2)
    rw [hrestrict 2 (by decide), show (∑ i ∈ s, (z i ^ 2)^2) = ∑ i ∈ s, z i ^ 4 by
      simp_rw [← pow_mul], hrestrict 4 (by decide)] at hc
    have hn : 0 ≤ ∑ i, z i ^ 4 := sum_nonneg fun _ _ => by positivity
    exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hrank) hn)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmom4 : 324*u^2/d ≤ ∑ i, z i^4 := by
    apply (div_le_iff₀ hdR).mpr
    change (∑ i, z i ^ 2) = 18*u at h2
    rw [h2] at hj
    nlinarith
  have hp4 : 3*u^2/(125*L*d) ≤ (∑ i, z i^4)/(13500*L) := by
    calc
      _ = (324*u^2/(d : ℝ))/(13500*L) := by
        field_simp [hdR.ne', show L ≠ 0 by linarith]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hmom4 (by linarith)
  have hh := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    log_shifted_majorant L (y i) hL (hy i) (hcap i)
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_div] at hh
  rw [sum_sub_distrib] at hsum
  rw [hsum, h2] at hh
  have huu : (∑ i, Real.log (y i / 15)) ≤ -u/25 + 2*W/125 - 3*u^2/(125*L*d) := by
    change 3*u^2/(125*L*d) ≤ (∑ i, (y i-15)^4)/(13500*L) at hp4
    linarith
  have he := Real.exp_le_exp.mpr huu
  rw [Real.exp_sum] at he
  simp_rw [Real.exp_log (div_pos (hy _) (by norm_num : (0 : ℝ) < 15))] at he
  rw [prod_div_distrib, prod_const, card_univ] at he
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 15^Fintype.card ι)).mp he |>.trans_eq (mul_comm _ _)

/-- Taking a finite Taylor sum for `exp a` gives a rational upper certificate
for `exp (-a)` when the exponent `a` is nonnegative. -/
theorem exp_neg_le_inv_taylor (a : ℝ) (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) :
    Real.exp (-a) ≤ (∑ k ∈ range n, a^k / (k.factorial : ℝ))⁻¹ := by
  rw [Real.exp_neg]
  have hp : 0 < ∑ k ∈ range n, a^k / (k.factorial : ℝ) := by
    have h := single_le_sum (f := fun k => a^k / (k.factorial : ℝ))
      (s := range n) (fun k _ => by positivity) (mem_range.mpr hn)
    norm_num at h
    linarith
  exact inv_anti₀ hp (Real.sum_le_exp_of_nonneg ha n)

open scoped Matrix ComplexOrder

private theorem trace_defect_pow_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) :
    (((A - (15 : ℂ) • 1)^k).trace).re = ∑ i, (hA.eigenvalues i-15)^k := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => (hA.eigenvalues i - 15 : ℝ)
  have he : A - (15 : ℂ) • 1 = e D := by
    have hd :
        D = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) - (15 : ℂ) • 1 := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
      apply congrArg Matrix.diagonal
      funext i
      push_cast
      simp [Pi.smul_apply, smul_eq_mul]
    rw [hd, map_sub, map_smul, map_one]
    exact congrArg (fun M => M - (15 : ℂ) • 1) hA.spectral_theorem
  rw [he, ← map_pow]
  change (((hA.eigenvectorUnitary : Matrix ι ι ℂ) * D^k *
    star (hA.eigenvectorUnitary : Matrix ι ι ℂ)).trace).re = _
  rw [Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2,
    Matrix.one_mul]
  simp only [D, Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum,
    ← Complex.ofReal_pow, Complex.ofReal_re, Pi.pow_apply]

/-- Apply the fourth-moment certificate to a matrix. The moment constraints
are traces of exact matrix powers. A positive semidefinite certificate for
the scalar upper bound supplies the eigenvalue cap. -/
theorem det_le_of_fourth_moment {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {L W u a : ℝ}
    (hL : 15 ≤ L) (hcap : ((L : ℂ) • 1 - A).PosSemidef)
    (hdiag : ∀ i, (A i i).re = 15)
    (h2 : (((A - (15 : ℂ) • 1)^2).trace).re = 18*u)
    (h3 : (((A - (15 : ℂ) • 1)^3).trace).re ≤ 162*W)
    (ha : a ≤ u/25 - 2*W/125 + 3*u^2/(125*L*Fintype.card ι)) (ha' : 0 ≤ a)
    (q : ℕ) (hq : 0 < q) :
    A.det.re ≤ (15 : ℝ)^Fintype.card ι * (∑ k ∈ range q, a^k / (k.factorial : ℝ))⁻¹ := by
  let E := hA.isHermitian
  let V : Matrix ι ι ℂ := E.eigenvectorUnitary
  have hu : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem E.eigenvectorUnitary.2
  have hdiagV : Vᴴ * A * V = Matrix.diagonal fun i => (E.eigenvalues i : ℂ) := by
    change star V * A * V = Matrix.diagonal (RCLike.ofReal ∘ E.eigenvalues)
    simpa only [Unitary.conjStarAlgAut_star_apply] using E.conjStarAlgAut_star_eigenvectorUnitary
  have hcapE (i : ι) : E.eigenvalues i ≤ L := by
    have hp := hcap.conjTranspose_mul_mul_same V
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hu, hdiagV] at hp
    have hi := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).1
    simpa only [Matrix.sub_apply, Complex.sub_re, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply_eq, Complex.ofReal_re, sub_nonneg] using hi
  have htrace : ∑ i, (E.eigenvalues i - 15) = 0 := by
    have he := congrArg Complex.re E.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, hdiag] at he
    change (∑ _ : ι, (15 : ℝ)) = ∑ i, (Complex.ofReal (E.eigenvalues i)).re at he
    simp only [Complex.ofReal_re] at he
    rw [sum_sub_distrib, ← he, sub_self]
  rw [trace_defect_pow_spectrum E] at h2 h3
  have hp := spectrum_product_fourth_moment E.eigenvalues hA.eigenvalues_pos
    (Fintype.card_pos : 0 < Fintype.card ι) hL hcapE htrace h2 h3 (card_le_univ _)
  have hdet : A.det.re = ∏ i, E.eigenvalues i := by
    rw [E.det_eq_prod_eigenvalues]
    change (∏ i, Complex.ofReal (E.eigenvalues i)).re = _
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hdet]
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply le_trans _ (exp_neg_le_inv_taylor a ha' hq)
  apply Real.exp_le_exp.mpr
  linarith

end Det15
