import Det15.Colours
import Det15.Triangle
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Block

namespace Det15

open Finset
open scoped Matrix

/-- The principal Gram block for one matched pair. -/
def matchingPair (e : Eisenstein) : Matrix (Fin 2) (Fin 2) Eisenstein :=
  !![15, 3 * e; 3 * star e, 15]

private def matchingAdjugate (e : Eisenstein) : Matrix (Fin 2) (Fin 2) Eisenstein :=
  !![15, -3 * e; -3 * star e, 15]

/-- A majority matching with seven unit edges and a single hub. -/
def matchingHubGram (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein) :
    Matrix ((Fin 2 × Fin 7) ⊕ Fin 1) ((Fin 2 × Fin 7) ⊕ Fin 1) Eisenstein :=
  let B : Matrix (Fin 2 × Fin 7) (Fin 1) Eisenstein := fun i _ => z i
  Matrix.fromBlocks (Matrix.blockDiagonal fun i => matchingPair (e i))
    B Bᴴ ((15 : Eisenstein) • 1)

theorem matchingHubGram_apply₁₁ (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (i j : Fin 2 × Fin 7) :
    matchingHubGram e z (.inl i) (.inl j) = Matrix.blockDiagonal (fun k => matchingPair (e k)) i j :=
  rfl

theorem matchingHubGram_apply₁₂ (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (i : Fin 2 × Fin 7) (j : Fin 1) :
    matchingHubGram e z (.inl i) (.inr j) = z i :=
  rfl

theorem matchingHubGram_apply₂₁ (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (i : Fin 1) (j : Fin 2 × Fin 7) :
    matchingHubGram e z (.inr i) (.inl j) = star (z j) :=
  rfl

theorem matchingHubGram_apply₂₂ (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (i j : Fin 1) :
    matchingHubGram e z (.inr i) (.inr j) = 15 := by
  have h : i = j := Subsingleton.elim _ _
  subst j
  change (((15 : Eisenstein) • (1 : Matrix (Fin 1) (Fin 1) Eisenstein)) i i) = 15
  simp

private theorem matchingPair_det (e : Eisenstein) (h : e.norm = 1) :
    (matchingPair e).det = 216 := by
  have he : e * star e = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, map_one]
  rw [matchingPair, Matrix.det_fin_two_of]
  calc
    _ = (225 : Eisenstein) - 9 * (e * star e) := by ring
    _ = _ := by rw [he]; norm_num

private theorem adjugate_matchingPair_mul (e : Eisenstein) (h : e.norm = 1) :
    matchingAdjugate e * matchingPair e = (216 : Eisenstein) • 1 := by
  have he : e * star e = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, map_one]
  have hes : star e * e = 1 := (mul_comm _ _).trans he
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [matchingPair, matchingAdjugate, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
  · change 15 * 15 + (-3 * e) * (3 * star e) = 216 * 1
    linear_combination -9 * he
  · change 15 * (3 * e) + (-3 * e) * 15 = 216 * 0
    ring
  · change (-3 * star e) * 15 + 15 * (3 * star e) = 216 * 0
    ring
  · change (-3 * star e) * (3 * e) + 15 * 15 = 216 * 1
    linear_combination -9 * hes

private theorem matching_spoke_quadratic (e x y : Eisenstein) (he : e.norm = 1)
    (hx : x.norm = 3) (hy : y.norm = 3) :
    star x * (15 * x - 3 * e * y) + star y * (15 * y - 3 * star e * x) =
      algebraMap ℤ Eisenstein (72 + 3 * (x - e * y).norm) := by
  let co := algebraMap ℤ Eisenstein
  have hxx : x * star x = co 3 := by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hx]
  have hyy : y * star y = co 3 := by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hy]
  have hcc : (e * y) * star (e * y) = co 3 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, he, hy, one_mul]
  have hdiff : co (x - e * y).norm =
      co 3 + co 3 - (x * (star e * star y) + e * y * star x) := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, star_sub]
    calc
      _ = x * star x + (e * y) * star (e * y) - (x * (star e * star y) + e * y * star x) := by
        rw [star_mul']
        ring
      _ = _ := by rw [hxx, hcc]
  change _ = co (72 + 3 * (x - e * y).norm)
  rw [map_add, map_mul, hdiff]
  calc
    _ = 15 * (x * star x) + 15 * (y * star y) -
        3 * (x * (star e * star y) + e * y * star x) := by ring
    _ = _ := by rw [hxx, hyy]; norm_num [co]; ring

/-- The determinant loss from a seven-pair majority is exactly the sum of
squared failures of the pair-to-hub alignment. All calculations take place
over the Eisenstein integers. -/
theorem matchingHubGram_det_formula (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (he : ∀ i, (e i).norm = 1) (hz : ∀ i, (z i).norm = 3) :
    216 * (matchingHubGram e z).det.re =
      216^7 * (2736 - 3 * ∑ i, (z (0,i) - e i * z (1,i)).norm) := by
  let A := Matrix.blockDiagonal fun i => matchingPair (e i)
  let U := Matrix.blockDiagonal fun i => matchingAdjugate (e i)
  let B : Matrix (Fin 2 × Fin 7) (Fin 1) Eisenstein := fun i _ => z i
  let D : Matrix (Fin 1) (Fin 1) Eisenstein := (15 : Eisenstein) • 1
  let C : Matrix (Fin 1) (Fin 1) Eisenstein := (216 : Eisenstein) • 1
  let L := Matrix.fromBlocks (1 : Matrix (Fin 2 × Fin 7) (Fin 2 × Fin 7) Eisenstein) 0 (-(Bᴴ * U)) C
  have hUA : U * A = (216 : Eisenstein) • 1 := by
    change Matrix.blockDiagonal _ * Matrix.blockDiagonal _ = _
    rw [← Matrix.blockDiagonal_mul]
    simp only [adjugate_matchingPair_mul _ (he _)]
    change Matrix.blockDiagonal ((216 : Eisenstein) • (1 : Fin 7 → Matrix (Fin 2) (Fin 2) Eisenstein)) = _
    rw [Matrix.blockDiagonal_smul, Matrix.blockDiagonal_one]
  have hprod : L * matchingHubGram e z =
      Matrix.fromBlocks A B 0 (C * D - Bᴴ * U * B) := by
    change Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks A B Bᴴ D = _
    have hlow : (-(Bᴴ * U)) * A + C * Bᴴ = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, hUA, Matrix.mul_smul, Matrix.mul_one]
      simp [C]
    rw [Matrix.fromBlocks_multiply, hlow, Matrix.one_mul, Matrix.one_mul,
      Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero, Matrix.neg_mul, sub_eq_add_neg, add_comm (C * D)]
  have hd := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁] at hd
  change (Matrix.fromBlocks 1 0 (-(Bᴴ * U)) C).det * _ = _ at hd
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_fin_one,
    Matrix.det_fin_one] at hd
  have hAdet : A.det = (216 : Eisenstein)^7 := by
    simp [A, Matrix.det_blockDiagonal, matchingPair_det _ (he _)]
  have hQ : ((Bᴴ * U * B) 0 0).re =
      504 + 3 * ∑ i, (z (0,i) - e i * z (1,i)).norm := by
    have hUB (i : Fin 2) (j : Fin 7) :
        (U * B) (i,j) 0 = ∑ k : Fin 2, matchingAdjugate (e j) i k * z (k,j) := by
      rw [Matrix.mul_apply, ← univ_product_univ, sum_product]
      simp only [U, Matrix.blockDiagonal_apply, B]
      apply sum_congr rfl
      intro k _
      rw [sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← univ_product_univ, sum_product, sum_comm]
    have hB (k : Fin 2 × Fin 7) : Bᴴ 0 k = star (z k) := rfl
    simp only [hB, hUB, Fin.sum_univ_two]
    have heq (i : Fin 7) : star (z (0,i)) * (matchingAdjugate (e i) 0 0 * z (0,i) +
          matchingAdjugate (e i) 0 1 * z (1,i)) +
        star (z (1,i)) * (matchingAdjugate (e i) 1 0 * z (0,i) +
          matchingAdjugate (e i) 1 1 * z (1,i)) =
        algebraMap ℤ Eisenstein (72 + 3 * (z (0,i) - e i * z (1,i)).norm) := by
      simpa [matchingAdjugate, sub_eq_add_neg, add_comm] using
        matching_spoke_quadratic (e i) (z (0,i)) (z (1,i)) (he i) (hz (0,i)) (hz (1,i))
    rw [sum_congr rfl (fun i _ => heq i), ← map_sum]
    change (∑ i : Fin 7, (72 + 3 * (z (0,i) - e i * z (1,i)).norm)) = _
    rw [sum_add_distrib, ← mul_sum]
    norm_num
  rw [hAdet] at hd
  have hC : C 0 0 = (216 : Eisenstein) := by simp [C]
  have hCD : (C * D) 0 0 = (3240 : Eisenstein) := by
    norm_num [C, D]
  rw [hC, Matrix.sub_apply, hCD] at hd
  have hr := congrArg QuadraticAlgebra.re hd
  have h216 : (216 : Eisenstein) ^ 7 = algebraMap ℤ Eisenstein (216^7) := by norm_num
  rw [h216] at hr
  have hrInt (k : ℤ) : (algebraMap ℤ Eisenstein k).re = k := rfl
  have hiInt (k : ℤ) : (algebraMap ℤ Eisenstein k).im = 0 := rfl
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    QuadraticAlgebra.re_sub, hrInt, hiInt, zero_mul, mul_zero, add_zero, hQ] at hr
  linarith

/-- No seven-pair majority with minimal spokes can exceed the witness. Its
equality condition forces alignment on every individual pair. -/
theorem matchingHubGram_bound (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (he : ∀ i, (e i).norm = 1) (hz : ∀ i, (z i).norm = 3) :
    (matchingHubGram e z).det.re ≤ bound ∧
      ((matchingHubGram e z).det.re = bound ↔ ∀ i, z (0,i) = e i * z (1,i)) := by
  have hf := matchingHubGram_det_formula e z he hz
  have hn (i : Fin 7) : 0 ≤ (z (0,i) - e i * z (1,i)).norm := norm_nonneg _
  have hs := sum_nonneg (s := univ) fun i _ => hn i
  have hb : (216 : ℤ) * bound = 216^7 * 2736 := by decide
  refine ⟨?_, ?_⟩
  · nlinarith
  · constructor
    · intro hd
      rw [hd, hb] at hf
      have hsum : ∑ i, (z (0,i) - e i * z (1,i)).norm = 0 := by nlinarith
      intro i
      exact sub_eq_zero.mp (norm_eq_zero.mp
        ((sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hsum i (mem_univ _)))
    · intro h
      simp [h] at hf
      nlinarith

/-- Apply the exact matching calculation to a row Gram after reindexing. -/
theorem squaredDet_le_of_matchingHub (H : Exponents 15)
    (p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15)
    (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (he : ∀ i, (e i).norm = 1) (hz : ∀ i, (z i).norm = 3)
    (hG : (rowGram H).submatrix p p = matchingHubGram e z) :
    squaredDet H ≤ bound ∧ (squaredDet H = bound ↔ ∀ i, z (0,i) = e i * z (1,i)) := by
  have hd := congrArg (fun M => M.det.re) hG
  rw [Matrix.det_submatrix_equiv_self, det_rowGram] at hd
  change squaredDet H = _ at hd
  exact hd ▸ matchingHubGram_bound e z he hz

end Det15
