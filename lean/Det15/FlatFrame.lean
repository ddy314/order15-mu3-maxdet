import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

namespace Det15

open Finset
open scoped Matrix ComplexOrder

/-- The trace of a positive semidefinite contraction is at most its rank. -/
theorem trace_le_rank_of_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hC : (1 - A).PosSemidef) :
    A.trace.re ≤ (A.rank : ℝ) := by
  let e := hA.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  have hdiag : Uᴴ * A * U = Matrix.diagonal (fun i => (e i : ℂ)) := by
    change star U * A * U = _
    rw [show (fun i => (e i : ℂ)) = RCLike.ofReal ∘ e by rfl]
    simpa only [Unitary.conjStarAlgAut_star_apply] using hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hb := hC.conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu, hdiag] at hb
  have hle (i : ι) : e i ≤ 1 := by
    have hh := (Complex.nonneg_iff.mp (hb.diag_nonneg (i := i))).1
    simpa [Matrix.sub_apply, Complex.sub_re, sub_nonneg] using hh
  have ht : A.trace.re = ∑ i, e i := by
    have h := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    simpa [e] using h
  let s : Finset ι := univ.filter (fun i => e i ≠ 0)
  have hsum : (∑ i, e i) = ∑ i ∈ s, e i := by
    rw [show (∑ i ∈ s, e i) = ∑ i, if e i ≠ 0 then e i else 0 by simp only [s, sum_filter]]
    exact sum_congr rfl fun i _ => by by_cases h : e i = 0 <;> simp [h]
  have hcard : A.rank = s.card := by
    rw [hA.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [ht, hsum, hcard]
  calc
    _ ≤ ∑ _i ∈ s, (1 : ℝ) := sum_le_sum fun i _ => hle i
    _ = _ := by simp

/-- A flat matrix with orthogonal columns has the frame rank bound on every row restriction. -/
theorem flat_frame_rank_bound {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    [DecidableEq m] [DecidableEq r] [DecidableEq d] (Y : Matrix m r ℂ)
    {a : ℝ} (ha : 0 < a) (hY : Yᴴ * Y = (a : ℂ) • 1)
    (hflat : ∀ i j, Complex.normSq (Y i j) = 1) (f : d ↪ m) :
    (Fintype.card d : ℝ) * Fintype.card r ≤ a * (Y.submatrix f id).rank := by
  let G := Y * Yᴴ
  let P : Matrix m m ℂ := (a⁻¹ : ℝ) • G
  let Z := Y.submatrix f id
  let D := P.submatrix f f
  have hG : G * G = (a : ℂ) • G := by
    calc
      _ = Y * (Yᴴ * Y) * Yᴴ := by simp only [G, Matrix.mul_assoc]
      _ = _ := by rw [hY, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hp : P.PosSemidef := by
    exact (Matrix.posSemidef_self_mul_conjTranspose Y).smul (inv_nonneg.mpr ha.le)
  have hp2 : P * P = P := by
    have hP : P = ((a : ℂ)⁻¹ • G) := by
      change (a⁻¹ : ℝ) • G = ((a : ℂ)⁻¹ • G)
      rw [← Complex.ofReal_inv]
      rfl
    rw [hP]
    rw [Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul, smul_smul]
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [mul_assoc, inv_mul_cancel₀ ha', mul_one]
  have hpc : (1 - P).PosSemidef := by
    have he : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp.isHermitian.eq]
      noncomm_ring [hp2]
    rw [← he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hD : D.PosSemidef := hp.submatrix f
  have hdc : (1 - D).PosSemidef := by
    have h := hpc.submatrix f
    rw [Matrix.submatrix_sub] at h
    change (((1 : Matrix m m ℂ).submatrix f f) - D).PosSemidef at h
    rwa [Matrix.submatrix_one f f.injective] at h
  have heD : D = (a⁻¹ : ℂ) • (Z * Zᴴ) := by
    apply Matrix.ext
    intro i j
    simp [D, P, G, Z, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hr : D.rank ≤ Z.rank := by
    rw [heD, Matrix.rank_smul_of_mem_nonZeroDivisors]
    · exact Matrix.rank_mul_le_left _ _
    · exact mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (inv_ne_zero ha.ne'))
  have hdiag (i : d) : (D i i).re = (Fintype.card r : ℝ) / a := by
    have hinner (j : r) : Z i j * (starRingEnd ℂ) (Z i j) = 1 := by
      rw [show Z i j = Y (f i) j by rfl, Complex.mul_conj, hflat]
      rfl
    have hc : (Z * Zᴴ) i i = (Fintype.card r : ℂ) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hinner]
    rw [heD, Matrix.smul_apply, smul_eq_mul, hc]
    have hcard : (Fintype.card r : ℂ) = Complex.ofReal (Fintype.card r : ℝ) := by exact_mod_cast rfl
    rw [← Complex.ofReal_inv, hcard, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  have htr : D.trace.re = (Fintype.card d : ℝ) * (Fintype.card r : ℝ) / a := by
    simp [Matrix.trace, Matrix.diag_apply, hdiag, mul_div_assoc]
  have hb := (trace_le_rank_of_contraction hD hdc).trans (by exact_mod_cast hr : (D.rank : ℝ) ≤ Z.rank)
  rw [htr] at hb
  simpa only [mul_comm a] using (div_le_iff₀ ha).mp hb

end Det15
