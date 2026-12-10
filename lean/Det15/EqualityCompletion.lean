import Det15.Classification
import Det15.LowShells
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace Det15

open Finset
open scoped Matrix

set_option maxRecDepth 4096

private instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private abbrev hub : Fin 15 := 14

/-- Normalize the hub row by column phases. -/
def normalizeFriendshipHub (H : Exponents 15) : Exponents 15 :=
  fun i j => H i j - H hub j

theorem normalizeFriendshipHub_equiv (H : Exponents 15) :
    MonomialEquivalent H (normalizeFriendshipHub H) := by
  refine ⟨Equiv.refl _, Equiv.refl _, 0, fun j => - H hub j, ?_⟩
  intro i j
  simp [normalizeFriendshipHub, sub_eq_add_neg]

@[simp] theorem normalizeFriendshipHub_hub (H : Exponents 15) (j : Fin 15) :
    normalizeFriendshipHub H hub j = 0 := sub_self _

@[simp] theorem rowGram_normalizeFriendshipHub (H : Exponents 15) :
    rowGram (normalizeFriendshipHub H) = rowGram H := by
  apply Matrix.ext
  intro i j
  rw [rowGram_apply, rowGram_apply]
  exact sum_congr rfl (fun k _ => congrArg root (by unfold normalizeFriendshipHub; abel))

private abbrev delta : Eisenstein := ⟨1, -1⟩
private abbrev deltaBar : Eisenstein := ⟨2, 1⟩

/-- The two reductions of the Eisenstein algebra over the split prime 19.
The Boolean selects the image of ω, namely 7 or 11. -/
private def reduction19 (b : Bool) : Eisenstein →ₐ[ℤ] ZMod 19 :=
  QuadraticAlgebra.lift
    ⟨if b then 11 else 7, by cases b <;> decide⟩

private theorem reduction19_apply (b : Bool) (z : Eisenstein) :
    reduction19 b z = (z.re : ZMod 19) + (z.im : ZMod 19) * (if b then 11 else 7) := by
  simp [reduction19, QuadraticAlgebra.lift, zsmul_eq_mul]

private theorem reduction19_star (b : Bool) (z : Eisenstein) :
    reduction19 b (star z) = reduction19 (!b) z := by
  simp only [reduction19_apply, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
    Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
  cases b <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, neg_one_mul]
  · calc
      _ = (z.re : ZMod 19) + (z.im : ZMod 19) * (-8) := by ring
      _ = _ := by rw [show (-8 : ZMod 19) = 11 by decide]
  · calc
      _ = (z.re : ZMod 19) + (z.im : ZMod 19) * (-12) := by ring
      _ = _ := by rw [show (-12 : ZMod 19) = 7 by decide]

private theorem reduction19_not_both {z : Eisenstein} (hn : z.norm = bound) :
    ¬(reduction19 false z = 0 ∧ reduction19 true z = 0) := by
  rintro ⟨h7, h11⟩
  simp only [reduction19_apply, Bool.false_eq_true, ↓reduceIte] at h7 h11
  have h4 : (4 : ZMod 19) * z.im = 0 := by linear_combination h11 - h7
  have hi : (z.im : ZMod 19) = 0 := (mul_eq_zero.mp h4).resolve_left (by decide)
  have hr : (z.re : ZMod 19) = 0 := by simpa [hi] using h7
  have div19 (a : ℤ) (ha : (a : ZMod 19) = 0) : (19 : ℤ) ∣ a := by
    rw [Int.dvd_iff_emod_eq_zero]
    simpa using (ZMod.intCast_eq_intCast_iff' a 0 19).mp ha
  obtain ⟨a, ha⟩ := div19 z.re hr
  obtain ⟨b, hb⟩ := div19 z.im hi
  have hn' : 361 ∣ bound := ⟨a * a - a * b + b * b, by
    rw [← hn, QuadraticAlgebra.norm_def, ha, hb]
    ring⟩
  exact (by decide : ¬(361 : ℤ) ∣ bound) hn'

private theorem reduction19_zero (b : Bool) :
    reduction19 b (algebraMap ℤ Eisenstein bound) = 0 := by
  rw [AlgHom.commutes]
  change ((bound : ℤ) : ZMod 19) = 0
  rw [show bound = (2 ^ 22 * 3 ^ 20) * 19 by rfl, Int.cast_mul]
  rw [show ((19 : ℤ) : ZMod 19) = 0 by decide, mul_zero]

private def leftKernel : Fin 15 → Eisenstein :=
  fun i => if i = hub then -18 else deltaBar

private theorem leftKernel_gram (b : Bool) :
    (fun i => reduction19 b (leftKernel i)) ᵥ*
      ((reduction19 b).toRingHom.mapMatrix friendshipGram) = 0 := by
  funext j
  revert j
  cases b <;> decide +kernel

private theorem map_star_matrix (b : Bool) (A : Matrix (Fin 15) (Fin 15) Eisenstein) :
    (reduction19 b).toRingHom.mapMatrix Aᴴ =
      ((reduction19 (!b)).toRingHom.mapMatrix A)ᵀ := by
  ext i j
  exact reduction19_star _ _

/-- A single split-prime reduction annihilates the same weighted sum in every
column of a friendship Gram factor. -/
private theorem friendship_factor_mod19 {H : Exponents 15} (h : rowGram H = friendshipGram) :
    ∃ b : Bool, ∀ j, reduction19 b
      (∑ i, leftKernel i * root (H i j)) = 0 := by
  let A := matrix H
  have hd := squaredDet_of_friendshipGram h
  have hprod := congrArg (reduction19 false) (det_rowGram H)
  rw [hd, reduction19_zero, rowGram, Matrix.det_mul, Matrix.det_conjTranspose, map_mul,
    reduction19_star] at hprod
  change reduction19 false A.det * reduction19 true A.det = 0 at hprod
  obtain ⟨b, hz, hn⟩ : ∃ b : Bool, reduction19 b A.det = 0 ∧ reduction19 (!b) A.det ≠ 0 := by
    have hnot := reduction19_not_both hd
    rcases mul_eq_zero.mp hprod with hf | ht
    · exact ⟨false, hf, fun h' => hnot ⟨hf, h'⟩⟩
    · exact ⟨true, ht, fun h' => hnot ⟨h', ht⟩⟩
  change A * Aᴴ = friendshipGram at h
  let f := (reduction19 b).toRingHom
  have hinv : IsUnit ((f.mapMatrix Aᴴ).det) := by
    rw [show f.mapMatrix Aᴴ = _ from map_star_matrix b A,
      Matrix.det_transpose, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hn
  have he := leftKernel_gram b
  rw [← h] at he
  change (fun i => f (leftKernel i)) ᵥ* f.mapMatrix (A * Aᴴ) = 0 at he
  rw [map_mul, ← Matrix.vecMul_vecMul] at he
  have hv := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hinv)
    (he.trans (Matrix.zero_vecMul _).symm)
  exact ⟨b, fun j => by simpa [Matrix.vecMul, dotProduct, f, A, matrix] using congr_fun hv j⟩

private def pairedIndex : (Fin 7 × Fin 2) ⊕ Fin 1 ≃ Fin 15 :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv

/-- The two leaves of a friendship triangle, with hub index 14. -/
def friendshipLeaf (i : Fin 7) (s : Fin 2) : Fin 15 := pairedIndex (.inl (i, s))

private theorem pairedIndex_hub (a : Fin 1) : pairedIndex (.inr a) = hub := by
  fin_cases a
  rfl

private theorem sum_pairs_hub {R : Type*} [AddCommMonoid R] (f : Fin 15 → R) :
    ∑ i, f i = (∑ k : Fin 7, (f (friendshipLeaf k 0) + f (friendshipLeaf k 1))) + f hub := by
  rw [← Equiv.sum_comp pairedIndex f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, pairedIndex_hub, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, one_nsmul, friendshipLeaf]

/-- Sum of the leaf entries of column `j`. -/
def friendshipColumnSum (H : Exponents 15) (j : Fin 15) : Eisenstein :=
  ∑ i : Fin 7, (root (H (friendshipLeaf i 0) j) + root (H (friendshipLeaf i 1) j))

/-- Number of leaf pairs that differ in column `j`. -/
def friendshipUnequalPairs (H : Exponents 15) (j : Fin 15) : ℤ :=
  ∑ i : Fin 7, if H (friendshipLeaf i 0) j = H (friendshipLeaf i 1) j then 0 else 1

private def pairWeight : Matrix (Fin 15) (Fin 15) Eisenstein := fun i j =>
  match pairedIndex.symm i, pairedIndex.symm j with
  | .inl (k, r), .inl (l, s) => if k = l then if r = s then 15 else -3 else 0
  | _, _ => 0

private def rankOneVector (i : Fin 15) : Eisenstein := if i = hub then -6 * deltaBar else 1

private def scaledInverse : Matrix (Fin 15) (Fin 15) Eisenstein :=
  (19 : Eisenstein) • pairWeight +
    (3 : Eisenstein) • Matrix.vecMulVec rankOneVector (fun i => star (rankOneVector i))

set_option maxHeartbeats 0 in
private theorem gram_mul_scaledInverse :
    friendshipGram * scaledInverse = (4104 : Eisenstein) • 1 := by
  exact Matrix.ext (checkEntries (fun _ _ => inferInstance) (by rfl))

private instance : NoZeroDivisors Eisenstein where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hn := congrArg QuadraticAlgebra.norm h
    rw [map_mul, QuadraticAlgebra.norm_zero] at hn
    exact (mul_eq_zero.mp hn).imp norm_eq_zero.mp norm_eq_zero.mp

private theorem scaledInverse_conjugated {H : Exponents 15} (h : rowGram H = friendshipGram) :
    ((matrix H)ᴴ * scaledInverse) * matrix H = (4104 : Eisenstein) • 1 := by
  let A := matrix H
  have hd : A.det ≠ 0 := by
    intro he
    have hf := squaredDet_of_friendshipGram h
    change A.det.norm = bound at hf
    rw [he, QuadraticAlgebra.norm_zero] at hf
    exact (by decide : ¬(0 : ℤ) = bound) hf
  have he :
      A * (((Aᴴ * scaledInverse) * A)) = A * ((4104 : Eisenstein) • 1) := calc
    _ = ((A * Aᴴ) * scaledInverse) * A := by simp only [Matrix.mul_assoc]
    _ = _ := by
      change (rowGram H * scaledInverse) * A = _
      rw [h, gram_mul_scaledInverse, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  apply Matrix.ext
  intro i j
  have hc := congrArg (fun M : Matrix (Fin 15) (Fin 15) Eisenstein => fun i => M i j) he
  change A *ᵥ (fun i => ((Aᴴ * scaledInverse) * A) i j) =
    A *ᵥ (fun i => ((4104 : Eisenstein) • (1 : Matrix (Fin 15) (Fin 15) Eisenstein)) i j) at hc
  exact congr_fun (Matrix.mulVec_injective_of_det_ne_zero hd hc) i

private theorem pairWeight_leaf_leaf (k l : Fin 7) (r s : Fin 2) :
    pairWeight (friendshipLeaf k r) (friendshipLeaf l s) =
      if k = l then if r = s then 15 else -3 else 0 := by
  simp [pairWeight, friendshipLeaf]

private theorem pairWeight_hub_left (j : Fin 15) : pairWeight hub j = 0 := by
  rw [← pairedIndex_hub 0]
  simp [pairWeight]

private theorem pairWeight_hub_right (i : Fin 15) : pairWeight i hub = 0 := by
  rw [← pairedIndex_hub 0]
  simp only [pairWeight, Equiv.symm_apply_apply]
  rcases pairedIndex.symm i with ⟨k, r⟩ | i <;> rfl

private theorem pairWeight_mulVec_leaf (x : Fin 15 → Eisenstein) (k : Fin 7) (r : Fin 2) :
    (pairWeight *ᵥ x) (friendshipLeaf k r) =
      ∑ s : Fin 2, (if r = s then (15 : Eisenstein) else -3) * x (friendshipLeaf k s) := by
  rw [Matrix.mulVec, dotProduct, sum_pairs_hub]
  simp only [pairWeight_hub_right, zero_mul, add_zero, pairWeight_leaf_leaf]
  rw [sum_eq_single k]
  · simp [Fin.sum_univ_two]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

private theorem star_root_mul_self (e : Phase) : star (root e) * root e = 1 := by
  rw [star_root, ← root_mul, neg_add_cancel, root_zero]

private theorem roots_cross_pair (e f : Phase) :
    star (root e) * root f + star (root f) * root e = if e = f then 2 else -1 := by
  fin_cases e <;> fin_cases f <;> decide

private theorem pairWeight_form (H : Exponents 15) (j : Fin 15) :
    (fun i => star (root (H i j))) ⬝ᵥ (pairWeight *ᵥ fun i => root (H i j)) =
    (168 : Eisenstein) + 9 * (friendshipUnequalPairs H j : Eisenstein) := by
  rw [dotProduct, sum_pairs_hub]
  have hh : (pairWeight *ᵥ fun i => root (H i j)) hub = 0 := by
    simp [Matrix.mulVec, dotProduct, pairWeight_hub_left]
  simp only [hh, mul_zero, add_zero, pairWeight_mulVec_leaf, Fin.sum_univ_two]
  have hstep (a b : Phase) : star (root a) *
      ((15 : Eisenstein) * root a + -3 * root b) +
      star (root b) * (-3 * root a + 15 * root b) =
      (24 : Eisenstein) + 9 * (if a = b then 0 else 1) := by
    calc
      _ = 15 * (star (root a) * root a) + 15 * (star (root b) * root b) -
          3 * (star (root a) * root b + star (root b) * root a) := by ring
      _ = _ := by rw [star_root_mul_self, star_root_mul_self, roots_cross_pair]; split <;> decide
  have hs :
      (∑ i : Fin 7,
        (star (root (H (friendshipLeaf i 0) j)) *
          (15 * root (H (friendshipLeaf i 0) j) + -3 * root (H (friendshipLeaf i 1) j)) +
        star (root (H (friendshipLeaf i 1) j)) *
          (-3 * root (H (friendshipLeaf i 0) j) + 15 * root (H (friendshipLeaf i 1) j)))) =
      ∑ i : Fin 7, ((24 : Eisenstein) +
        9 * (if H (friendshipLeaf i 0) j = H (friendshipLeaf i 1) j then 0 else 1)) :=
    sum_congr rfl (fun i _ => hstep _ _)
  simp only [if_true, if_neg (show (0 : Fin 2) ≠ 1 by decide), if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  rw [hs]
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin]
  rw [show (7 : ℕ) • (24 : Eisenstein) = 168 by decide]
  unfold friendshipUnequalPairs
  push_cast
  rfl

private theorem rankOne_form_dot {H : Exponents 15} (hh : ∀ j, H hub j = 0) (j : Fin 15) :
    (fun i => star (rankOneVector i)) ⬝ᵥ (fun i => root (H i j)) =
      friendshipColumnSum H j - 6 * delta := by
  rw [dotProduct, sum_pairs_hub]
  have hn (i : Fin 7) (r : Fin 2) : friendshipLeaf i r ≠ hub := by
    rw [← pairedIndex_hub 0, friendshipLeaf]
    exact fun he => Sum.inl_ne_inr (pairedIndex.injective he)
  simp only [friendshipColumnSum, rankOneVector, hn, if_false, if_true, star_one, one_mul,
    hh, root_zero, mul_one, sub_eq_add_neg]
  rw [show star (-6 * deltaBar) = -(6 * delta) by decide]

private theorem rankOne_form {H : Exponents 15} (hh : ∀ j, H hub j = 0) (j : Fin 15) :
    (fun i => star (root (H i j))) ⬝ᵥ
      (Matrix.vecMulVec rankOneVector (fun i => star (rankOneVector i)) *ᵥ
        fun i => root (H i j)) =
      ((friendshipColumnSum H j - 6 * delta).norm : Eisenstein) := by
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, rankOne_form_dot hh]
  have hstar : (fun i => star (root (H i j))) ⬝ᵥ rankOneVector =
      star (friendshipColumnSum H j - 6 * delta) := by
    rw [← rankOne_form_dot hh]
    simp [dotProduct, star_sum, star_mul, mul_comm]
  rw [hstar]
  change star (friendshipColumnSum H j - 6 * delta) * (friendshipColumnSum H j - 6 * delta) = _
  rw [mul_comm]
  exact (QuadraticAlgebra.algebraMap_norm_eq_mul_star _).symm

/-- The exact Schur inversion equation for a column of a normalized friendship
Gram factor. It uses integer Eisenstein arithmetic. -/
theorem friendship_column_norm {H : Exponents 15} (h : rowGram H = friendshipGram)
    (hh : ∀ j, H hub j = 0) (j : Fin 15) :
    (friendshipColumnSum H j - 6 * delta).norm = 19 * (16 - 3 * friendshipUnequalPairs H j) := by
  have he := congrArg (fun M : Matrix (Fin 15) (Fin 15) Eisenstein => M j j)
    (scaledInverse_conjugated h)
  rw [Matrix.mul_assoc] at he
  change (fun i => star (root (H i j))) ⬝ᵥ
    (scaledInverse *ᵥ (fun i => root (H i j))) = _ at he
  rw [scaledInverse, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, pairWeight_form, rankOne_form hh] at he
  have hR := congrArg QuadraticAlgebra.re he
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hR
  norm_num [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at hR
  omega

private theorem friendshipLeaf_ne_hub (i : Fin 7) (r : Fin 2) : friendshipLeaf i r ≠ hub := by
  rw [← pairedIndex_hub 0, friendshipLeaf]
  exact fun he => Sum.inl_ne_inr (pairedIndex.injective he)

private theorem friendship_column_mod19 {H : Exponents 15} (h : rowGram H = friendshipGram)
    (hh : ∀ j, H hub j = 0) :
    ∃ b : Bool, ∀ j, reduction19 b (friendshipColumnSum H j - 6 * delta) = 0 := by
  obtain ⟨b, hb⟩ := friendship_factor_mod19 h
  refine ⟨b, fun j => ?_⟩
  have hj := hb j
  rw [sum_pairs_hub] at hj
  simp only [leftKernel, if_neg (friendshipLeaf_ne_hub _ _), hh, root_zero, mul_one,
    ← mul_add, ← mul_sum] at hj
  change reduction19 b (deltaBar * friendshipColumnSum H j + -18) = 0 at hj
  rw [show deltaBar * friendshipColumnSum H j + -18 =
    deltaBar * (friendshipColumnSum H j - 6 * delta) by
      rw [mul_sub, show deltaBar * (6 * delta) = 18 by decide, sub_eq_add_neg], map_mul] at hj
  have hne : reduction19 b deltaBar ≠ 0 := by cases b <;> decide
  exact (mul_eq_zero.mp hj).resolve_left hne

private def phaseCount {α : Type*} [Fintype α] (v : α → Phase) (e : Phase) : ℤ :=
  ∑ i, if v i = e then 1 else 0

private theorem phaseCount_nonneg {α : Type*} [Fintype α] (v : α → Phase) (e : Phase) :
    0 ≤ phaseCount v e := sum_nonneg (fun i _ => by split <;> decide)

private theorem phaseCounts_total {α : Type*} [Fintype α] (v : α → Phase) :
    phaseCount v 0 + phaseCount v 1 + phaseCount v 2 = Fintype.card α := by
  unfold phaseCount
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _i : α, (1 : ℤ) := by
      apply sum_congr rfl
      intro i _
      generalize v i = e
      fin_cases e <;> decide
    _ = _ := by simp

private def reAdd : Eisenstein →+ ℤ where
  toFun := QuadraticAlgebra.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def imAdd : Eisenstein →+ ℤ where
  toFun := QuadraticAlgebra.im
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem phaseCounts_coordinates {α : Type*} [Fintype α] (v : α → Phase) :
    (∑ i, root (v i)).re = phaseCount v 0 - phaseCount v 2 ∧
    (∑ i, root (v i)).im = phaseCount v 1 - phaseCount v 2 := by
  unfold phaseCount
  constructor
  · change reAdd (∑ i, root (v i)) = _
    rw [map_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    generalize v i = e
    fin_cases e <;> decide
  · change imAdd (∑ i, root (v i)) = _
    rw [map_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    generalize v i = e
    fin_cases e <;> decide

private theorem phaseCount_of_sum {α : Type*} [Fintype α] (v : α → Phase) {z : Eisenstein}
    (h : ∑ i, root (v i) = z) :
    phaseCount v 0 - phaseCount v 2 = z.re ∧ phaseCount v 1 - phaseCount v 2 = z.im := by
  obtain ⟨hr, hi⟩ := phaseCounts_coordinates v
  exact ⟨hr.symm.trans (congrArg QuadraticAlgebra.re h),
    hi.symm.trans (congrArg QuadraticAlgebra.im h)⟩

/-- Column phase counts over the fourteen leaves. -/
def friendshipColumnPhaseCount (H : Exponents 15) (j : Fin 15) (e : Phase) : ℤ :=
  phaseCount (fun s : Fin 7 × Fin 2 => H (friendshipLeaf s.1 s.2) j) e

private theorem friendshipColumnPhaseCount_pair_sum (H : Exponents 15) (j : Fin 15) (e : Phase) :
    friendshipColumnPhaseCount H j e = ∑ i : Fin 7,
      ((if H (friendshipLeaf i 0) j = e then (1 : ℤ) else 0) +
       (if H (friendshipLeaf i 1) j = e then 1 else 0)) := by
  simp only [friendshipColumnPhaseCount, phaseCount, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem columnCount_nonneg (H : Exponents 15) (j : Fin 15) (e : Phase) :
    0 ≤ friendshipColumnPhaseCount H j e :=
  phaseCount_nonneg _ _

private theorem columnCounts_total (H : Exponents 15) (j : Fin 15) :
    friendshipColumnPhaseCount H j 0 + friendshipColumnPhaseCount H j 1 +
      friendshipColumnPhaseCount H j 2 = 14 := by
  simpa [friendshipColumnPhaseCount] using
    phaseCounts_total (fun s : Fin 7 × Fin 2 => H (friendshipLeaf s.1 s.2) j)

private theorem columnCounts_coordinates (H : Exponents 15) (j : Fin 15) :
    (friendshipColumnSum H j).re = friendshipColumnPhaseCount H j 0 - friendshipColumnPhaseCount H j 2 ∧
    (friendshipColumnSum H j).im = friendshipColumnPhaseCount H j 1 - friendshipColumnPhaseCount H j 2 := by
  simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, friendshipColumnSum,
    friendshipColumnPhaseCount] using
      phaseCounts_coordinates (fun s : Fin 7 × Fin 2 => H (friendshipLeaf s.1 s.2) j)

private theorem unequalPairs_bounds (H : Exponents 15) (j : Fin 15) :
    0 ≤ friendshipUnequalPairs H j ∧ friendshipUnequalPairs H j ≤ 7 ∧
    friendshipUnequalPairs H j ≤ friendshipColumnPhaseCount H j 1 + friendshipColumnPhaseCount H j 2 := by
  refine ⟨sum_nonneg (fun i _ => by split <;> decide), ?_, ?_⟩
  · calc
      _ ≤ ∑ _i : Fin 7, (1 : ℤ) := sum_le_sum (fun i _ => by split <;> decide)
      _ = _ := by simp
  · rw [friendshipColumnPhaseCount_pair_sum, friendshipColumnPhaseCount_pair_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    generalize H (friendshipLeaf i 0) j = a
    generalize H (friendshipLeaf i 1) j = b
    fin_cases a <;> fin_cases b <;> decide

private theorem leaf_gram_hub :
    ∀ (i : Fin 7) (s : Fin 2), friendshipGram (friendshipLeaf i s) hub = delta :=
  by decide +kernel

private theorem leaf_pair_gram :
    ∀ i : Fin 7, friendshipGram (friendshipLeaf i 0) (friendshipLeaf i 1) = 3 :=
  by decide +kernel

private theorem normalized_leaf_counts {H : Exponents 15} (h : rowGram H = friendshipGram)
    (hh : ∀ j, H hub j = 0) (i : Fin 7) (s : Fin 2) :
    phaseCount (H (friendshipLeaf i s)) 0 = 6 ∧
    phaseCount (H (friendshipLeaf i s)) 1 = 4 ∧
    phaseCount (H (friendshipLeaf i s)) 2 = 5 := by
  have hsum : (∑ j, root (H (friendshipLeaf i s) j)) = delta := by
    rw [← leaf_gram_hub i s, ← h, rowGram_apply]
    simp [hh]
  obtain ⟨hr, hi⟩ := phaseCount_of_sum _ hsum
  have ht := phaseCounts_total (H (friendshipLeaf i s))
  change phaseCount (H (friendshipLeaf i s)) 0 - phaseCount (H (friendshipLeaf i s)) 2 = 1 at hr
  change phaseCount (H (friendshipLeaf i s)) 1 - phaseCount (H (friendshipLeaf i s)) 2 = -1 at hi
  simp only [Fintype.card_fin] at ht
  omega

private theorem columnCounts_sum {H : Exponents 15} (h : rowGram H = friendshipGram)
    (hh : ∀ j, H hub j = 0) :
    (∑ j, friendshipColumnPhaseCount H j 0) = 84 ∧
    (∑ j, friendshipColumnPhaseCount H j 1) = 56 := by
  have he (e : Phase) : (∑ j, friendshipColumnPhaseCount H j e) =
      ∑ p : Fin 7 × Fin 2, phaseCount (H (friendshipLeaf p.1 p.2)) e := by
    unfold friendshipColumnPhaseCount phaseCount
    exact sum_comm
  constructor
  · rw [he]
    simp only [(normalized_leaf_counts h hh _ _).1, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_fin]
    decide
  · rw [he]
    simp only [(normalized_leaf_counts h hh _ _).2.1, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_fin]
    decide

private theorem unequalPairs_sum {H : Exponents 15} (h : rowGram H = friendshipGram) :
    (∑ j, friendshipUnequalPairs H j) = 56 := by
  have hpair (i : Fin 7) :
      ∑ j, (if H (friendshipLeaf i 0) j = H (friendshipLeaf i 1) j then (0 : ℤ) else 1) = 8 := by
    let v (j : Fin 15) := H (friendshipLeaf i 0) j - H (friendshipLeaf i 1) j
    have hs : (∑ j, root (v j)) = (3 : Eisenstein) := by
      rw [← leaf_pair_gram i, ← h, rowGram_apply]
    obtain ⟨hr, hi⟩ := phaseCount_of_sum _ hs
    change phaseCount v 0 - phaseCount v 2 = 3 at hr
    change phaseCount v 1 - phaseCount v 2 = 0 at hi
    have ht := phaseCounts_total v
    simp only [Fintype.card_fin] at ht
    have hc : phaseCount v 0 = 7 := by omega
    have ht' : (∑ _j : Fin 15, (1 : ℤ)) - phaseCount v 0 = 8 := by
      rw [hc]
      decide
    unfold phaseCount at ht'
    rw [← sum_sub_distrib] at ht'
    convert ht' using 2 with j
    simp only [v, sub_eq_zero]
    split <;> decide
  unfold friendshipUnequalPairs
  rw [sum_comm]
  simp only [hpair, sum_const, card_univ, Fintype.card_fin]
  decide

private def columnTypeGood (a b d : ℤ) : Prop :=
  (a = 0 ∧ b = 0 ∧ d = 0) ∨ (a = 6 ∧ b = 4 ∧ d = 4)

private def columnTypeArithmetic (r a b d : ℤ) : Prop :=
  let c := 14 - a - b
  let x := a - c - 6
  let y := b - c + 6
  0 ≤ c ∧ d ≤ b + c ∧ x*x - x*y + y*y = 19 * (16 - 3*d) ∧ (x + r*y) % 19 = 0

private instance (r a b d : ℤ) : Decidable (columnTypeArithmetic r a b d) := by
  unfold columnTypeArithmetic
  infer_instance

private instance (a b d : ℤ) : Decidable (columnTypeGood a b d) := by
  unfold columnTypeGood
  infer_instance

set_option maxHeartbeats 0 in
private theorem columnType_arithmetic_seven :
    ∀ (a b : Fin 15) (d : Fin 8),
      columnTypeArithmetic 7 a.val b.val d.val →
      0 ≤ -2*(a.val : ℤ) + 2*b.val + d.val ∧
      (-2*(a.val : ℤ) + 2*b.val + d.val = 0 → columnTypeGood a.val b.val d.val) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem columnType_arithmetic_eleven :
    ∀ (a b : Fin 15) (d : Fin 8),
      columnTypeArithmetic 11 a.val b.val d.val → 0 ≤ 13 + (a.val : ℤ) - b.val - 4*d.val := by
  decide +kernel

private theorem columnType_of_mod19 {H : Exponents 15} (h : rowGram H = friendshipGram)
    (hh : ∀ j, H hub j = 0) (b : Bool)
    (hm : ∀ j, reduction19 b (friendshipColumnSum H j - 6 * delta) = 0)
    (j : Fin 15) :
    columnTypeArithmetic (if b then 11 else 7)
      (friendshipColumnPhaseCount H j 0) (friendshipColumnPhaseCount H j 1)
      (friendshipUnequalPairs H j) := by
  let a := friendshipColumnPhaseCount H j 0
  let b' := friendshipColumnPhaseCount H j 1
  let c := friendshipColumnPhaseCount H j 2
  let d := friendshipUnequalPairs H j
  have hc : 14 - a - b' = c := by have := columnCounts_total H j; dsimp [a, b', c]; omega
  have hn := friendship_column_norm h hh j
  have hm' := hm j
  obtain ⟨hr, hi⟩ := columnCounts_coordinates H j
  change (friendshipColumnSum H j).re = a - c at hr
  change (friendshipColumnSum H j).im = b' - c at hi
  have hx : (friendshipColumnSum H j - 6 * delta).re = a - c - 6 := by
    change (friendshipColumnSum H j).re - 6 = _
    rw [hr]
  have hy : (friendshipColumnSum H j - 6 * delta).im = b' - c + 6 := by
    change (friendshipColumnSum H j).im - (-6) = _
    rw [hi]
    ring
  rw [QuadraticAlgebra.norm_def, hx, hy] at hn
  rw [reduction19_apply, hx, hy] at hm'
  have hm'' : (((a-c-6) + (if b then 11 else 7)*(b'-c+6) : ℤ) : ZMod 19) = 0 := by
    cases b <;> push_cast <;> simpa [mul_comm] using hm'
  have hd : d ≤ b' + c := (unequalPairs_bounds H j).2.2
  let spec (c : ℤ) : Prop :=
    let x := a - c - 6
    let y := b' - c + 6
    0 ≤ c ∧ d ≤ b'+c ∧ x*x - x*y + y*y = 19*(16-3*d) ∧
      (x + (if b then 11 else 7)*y) % 19 = 0
  change spec (14-a-b')
  rw [hc]
  refine ⟨columnCount_nonneg H j 2, hd, ?_, ?_⟩
  · change _ = 19 * (16 - 3 * d) at hn
    linear_combination hn
  · have he := (ZMod.intCast_eq_intCast_iff' _ 0 19).mp (hm''.trans Int.cast_zero.symm)
    change ((a-c-6) + (if b then 11 else 7)*(b'-c+6)) % 19 = 0 at he
    exact he

private theorem columnType_checks {a b d : ℤ}
    (ha : 0 ≤ a ∧ a < 15) (hb : 0 ≤ b ∧ b < 15) (hd : 0 ≤ d ∧ d < 8) :
    (columnTypeArithmetic 7 a b d →
      0 ≤ -2*a + 2*b + d ∧ (-2*a + 2*b + d = 0 → columnTypeGood a b d)) ∧
    (columnTypeArithmetic 11 a b d → 0 ≤ 13 + a - b - 4*d) := by
  let x : Fin 15 := ⟨a.toNat, by omega⟩
  let y : Fin 15 := ⟨b.toNat, by omega⟩
  let z : Fin 8 := ⟨d.toNat, by omega⟩
  have hx : (x.val : ℤ) = a := by dsimp [x]; omega
  have hy : (y.val : ℤ) = b := by dsimp [y]; omega
  have hz : (z.val : ℤ) = d := by dsimp [z]; omega
  exact ⟨by simpa only [hx, hy, hz] using columnType_arithmetic_seven x y z,
    by simpa only [hx, hy, hz] using columnType_arithmetic_eleven x y z⟩

/-- The two admissible column profiles of a hub-normalized friendship Gram
factor. The profile consists of leaf phase counts and unequal leaf pairs. -/
theorem friendship_column_types {H : Exponents 15} (h : rowGram H = friendshipGram)
    (hh : ∀ j, H hub j = 0) (j : Fin 15) :
    (friendshipColumnPhaseCount H j 0 = 0 ∧ friendshipColumnPhaseCount H j 1 = 0 ∧
      friendshipColumnPhaseCount H j 2 = 14 ∧ friendshipUnequalPairs H j = 0) ∨
    (friendshipColumnPhaseCount H j 0 = 6 ∧ friendshipColumnPhaseCount H j 1 = 4 ∧
      friendshipColumnPhaseCount H j 2 = 4 ∧ friendshipUnequalPairs H j = 4) := by
  obtain ⟨b, hb⟩ := friendship_column_mod19 h hh
  obtain ⟨haSum, hbSum⟩ := columnCounts_sum h hh
  have hdSum := unequalPairs_sum h
  let c₀ := fun j => friendshipColumnPhaseCount H j 0
  let c₁ := fun j => friendshipColumnPhaseCount H j 1
  let d := friendshipUnequalPairs H
  have hchecks (j : Fin 15) := columnType_checks
    (a := c₀ j) (b := c₁ j) (d := d j)
    (⟨columnCount_nonneg H j 0, by
      have := columnCounts_total H j
      have := columnCount_nonneg H j 1
      have := columnCount_nonneg H j 2
      dsimp [c₀]; omega⟩)
    (⟨columnCount_nonneg H j 1, by
      have := columnCounts_total H j
      have := columnCount_nonneg H j 0
      have := columnCount_nonneg H j 2
      dsimp [c₁]; omega⟩)
    (⟨(unequalPairs_bounds H j).1, by have := (unequalPairs_bounds H j).2.1; dsimp [d]; omega⟩)
  change ∑ j, c₀ j = 84 at haSum
  change ∑ j, c₁ j = 56 at hbSum
  change ∑ j, d j = 56 at hdSum
  have hgood : columnTypeGood (c₀ j) (c₁ j) (d j) := by
    cases b
    · let F (k : Fin 15) : ℤ := -2 * c₀ k + 2 * c₁ k + d k
      have hcert (k : Fin 15) : 0 ≤ F k ∧ (F k = 0 → columnTypeGood (c₀ k) (c₁ k) (d k)) :=
        (hchecks k).1 (columnType_of_mod19 h hh false hb k)
      have ht : (∑ k, F k) = 0 := by
        simp only [F, sum_add_distrib, ← mul_sum, haSum, hbSum, hdSum]
        decide
      exact (hcert j).2 ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (hcert k).1)).mp ht j (mem_univ _))
    · let F (k : Fin 15) : ℤ := 13 + c₀ k - c₁ k - 4*d k
      have hcert (k : Fin 15) : 0 ≤ F k :=
        (hchecks k).2 (columnType_of_mod19 h hh true hb k)
      have ht : (∑ k, F k) = -1 := by
        simp only [F, sum_sub_distrib, sum_add_distrib, ← mul_sum, haSum, hbSum, hdSum,
          sum_const, card_univ, Fintype.card_fin]
        decide
      have hnc : 0 ≤ ∑ k, F k := sum_nonneg fun k _ => hcert k
      omega
  have ht := columnCounts_total H j
  unfold columnTypeGood c₀ c₁ d at hgood
  rcases hgood with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact Or.inl ⟨ha, hb, by omega, hc⟩
  · exact Or.inr ⟨ha, hb, by omega, hc⟩

private theorem columnPhaseCount_fourteen_iff (H : Exponents 15) (j : Fin 15) (e : Phase) :
    friendshipColumnPhaseCount H j e = 14 ↔ ∀ i, i ≠ hub → H i j = e := by
  constructor
  · intro hc
    let F (i : Fin 7 × Fin 2) : ℤ :=
      1 - (if H (friendshipLeaf i.1 i.2) j = e then 1 else 0)
    have hF (i : Fin 7 × Fin 2) : 0 ≤ F i := by unfold F; split <;> decide
    have hs : ∑ i, F i = 0 := by
      change (∑ i : Fin 7 × Fin 2, ((1 : ℤ) -
        (if H (friendshipLeaf i.1 i.2) j = e then 1 else 0))) = 0
      rw [sum_sub_distrib]
      change (∑ _i : Fin 7 × Fin 2, (1 : ℤ)) - friendshipColumnPhaseCount H j e = 0
      rw [hc]
      decide
    have hleaf (i : Fin 7 × Fin 2) : H (friendshipLeaf i.1 i.2) j = e := by
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hF i)).mp hs i (mem_univ _)
      by_contra hn
      change 1 - (if H (friendshipLeaf i.1 i.2) j = e then (1 : ℤ) else 0) = 0 at he
      rw [if_neg hn] at he
      omega
    intro i hi
    obtain ⟨i, rfl⟩ := pairedIndex.surjective i
    rcases i with p | a
    · exact hleaf p
    · exact (hi (pairedIndex_hub a)).elim
  · intro h
    simp only [friendshipColumnPhaseCount, phaseCount, h _ (friendshipLeaf_ne_hub _ _), if_true,
      sum_const, card_univ, Fintype.card_prod, Fintype.card_fin]
    decide

/-- All friendship Gram factors have a unique column which is constant
`ω²` on the leaves after the hub row is normalized. -/
theorem friendship_unique_hub_column {H : Exponents 15} (h : rowGram H = friendshipGram) :
    ∃! j : Fin 15, ∀ i, i ≠ (14 : Fin 15) → normalizeFriendshipHub H i j = 2 := by
  let A := normalizeFriendshipHub H
  have hA : rowGram A = friendshipGram := (rowGram_normalizeFriendshipHub H).trans h
  have hh : ∀ j, A hub j = 0 := normalizeFriendshipHub_hub H
  let E : Finset (Fin 15) := univ.filter (fun j => friendshipColumnPhaseCount A j 2 = 14)
  let I (j : Fin 15) : ℤ := if friendshipColumnPhaseCount A j 2 = 14 then 1 else 0
  have h0 (j : Fin 15) : friendshipColumnPhaseCount A j 0 = 6 - 6 * I j := by
    rcases friendship_column_types hA hh j with ⟨ha, _, hc, _⟩ | ⟨ha, _, hc, _⟩ <;>
      norm_num [ha, I, hc]
  have hsum := (columnCounts_sum hA hh).1
  have hI : ∑ j, I j = 1 := by
    simp only [h0, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin] at hsum
    change 90 - 6 * (∑ j, I j) = 84 at hsum
    omega
  have hcard : (E.card : ℤ) = ∑ j, I j := by
    simp only [I, E, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hI] at hcard
  have hOne : E.card = 1 := by exact_mod_cast hcard
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hOne
  refine ⟨j, (columnPhaseCount_fourteen_iff A j 2).mp ?_, ?_⟩
  · have hm : j ∈ E := by rw [hj]; simp
    exact (mem_filter.mp hm).2
  · intro y hy
    have hm : y ∈ E := mem_filter.mpr ⟨mem_univ _, (columnPhaseCount_fourteen_iff A y 2).mpr hy⟩
    rwa [hj, mem_singleton] at hm

private theorem normalizeFriendshipHub_eq_self {H : Exponents 15} (hh : ∀ j, H hub j = 0) :
    normalizeFriendshipHub H = H := by
  apply Matrix.ext
  intro i j
  simp [normalizeFriendshipHub, hh]

private theorem nonHubProfile {H : Exponents 15} {c : Fin 15} (h : rowGram H = friendshipGram)
    (hh : ∀ j, H hub j = 0) (hc : ∀ j, (∀ i, i ≠ hub → H i j = 2) → j = c)
    {j : Fin 15} (hj : j ≠ c) :
    friendshipColumnPhaseCount H j 0 = 6 ∧ friendshipColumnPhaseCount H j 1 = 4 ∧
      friendshipColumnPhaseCount H j 2 = 4 ∧ friendshipUnequalPairs H j = 4 := by
  rcases friendship_column_types h hh j with htype | htype
  · exact (hj (hc j ((columnPhaseCount_fourteen_iff H j 2).mp htype.2.2.1))).elim
  · exact htype

private theorem nonHubColumn_sum {H : Exponents 15} {j : Fin 15}
    (h₀ : friendshipColumnPhaseCount H j 0 = 6)
    (h₁ : friendshipColumnPhaseCount H j 1 = 4)
    (h₂ : friendshipColumnPhaseCount H j 2 = 4) :
    friendshipColumnSum H j = 2 := by
  obtain ⟨hr, hi⟩ := columnCounts_coordinates H j
  rw [h₀, h₂] at hr
  rw [h₁, h₂] at hi
  exact QuadraticAlgebra.ext hr hi

private theorem adjoint_colour_zero {H : Exponents 15} (hh : ∀ j, H hub j = 0)
    {j : Fin 15} (hc : friendshipColumnSum H j = 2) :
    rowColour (adjointExponents H) j = 0 := by
  have him (e : Phase) : ((root e).im : Phase) = e := by fin_cases e <;> rfl
  have he : rowColour (adjointExponents H) j =
      -((friendshipColumnSum H j).im : Phase) := by
    unfold rowColour adjointExponents
    rw [sum_pairs_hub]
    simp only [hh, neg_zero, add_zero, ← neg_add]
    rw [sum_neg_distrib]
    congr 1
    change _ = (imAdd (friendshipColumnSum H j) : Phase)
    simp [friendshipColumnSum, map_sum, Int.cast_sum, imAdd, him]
  rw [he, hc]
  decide

private theorem normalized_hub_gram_entry {H : Exponents 15} (hh : ∀ j, H hub j = 0)
    {c j : Fin 15} (hc : ∀ i, i ≠ hub → H i c = 2) (hs : friendshipColumnSum H j = 2) :
    columnGram H j c = ⟨-1, -2⟩ := by
  rw [columnGram, Matrix.mul_apply, sum_pairs_hub]
  simp only [Matrix.conjTranspose_apply, matrix, hc _ (friendshipLeaf_ne_hub _ _), hh, root_zero,
    star_one, one_mul, ← add_mul, ← sum_mul]
  simp_rw [← star_add]
  rw [← star_sum]
  change star (friendshipColumnSum H j) * root 2 + 1 = _
  rw [hs]
  decide

private theorem normalized_gram_row_sum {H : Exponents 15}
    (h : rowGram H = friendshipGram) (hh : ∀ j, H hub j = 0)
    {j : Fin 15} (hs : friendshipColumnSum H j = 2) :
    ∑ l, columnGram H j l = ⟨17, -2⟩ := by
  let x : Fin 15 → Eisenstein := fun _ => 1
  have he := congr_fun (Matrix.mulVec_mulVec x (matrix H)ᴴ (matrix H)) j
  have hl (i : Fin 7) (s : Fin 2) :
      (matrix H *ᵥ x) (friendshipLeaf i s) = delta := by
    rw [← leaf_gram_hub i s, ← h, rowGram_apply]
    simp [Matrix.mulVec, dotProduct, matrix, hh, x]
  have hhub : (matrix H *ᵥ x) hub = 15 := by
    simp [Matrix.mulVec, dotProduct, matrix, hh, x, nsmul_eq_mul]
  calc
    _ = (((matrix H)ᴴ * matrix H) *ᵥ x) j := by
      simp [Matrix.mulVec, dotProduct, x, columnGram]
    _ = ((matrix H)ᴴ *ᵥ (matrix H *ᵥ x)) j := he.symm
    _ = star (friendshipColumnSum H j) * delta + 15 := by
      rw [Matrix.mulVec, dotProduct, sum_pairs_hub]
      simp only [Matrix.conjTranspose_apply, matrix, hl, hhub, hh, root_zero, star_one, one_mul,
        ← add_mul, ← sum_mul]
      simp [friendshipColumnSum, star_sum]
    _ = _ := by rw [hs]; decide

set_option maxHeartbeats 0 in
private theorem friendship_twiceEnergy {H : Exponents 15} (h : rowGram H = friendshipGram) :
    twiceEnergy H = 210 := by
  rw [twiceEnergy, h]
  decide +kernel

/-- In a friendship factor with normalized hub row, the majority columns form
a matching with edge label 3. The column of the minority colour is the unique
column which is constantly `ω²` on the leaves. -/
theorem friendship_column_matching {H : Exponents 15} (h : rowGram H = friendshipGram)
    (hh : ∀ j, H (14 : Fin 15) j = 0) :
    ∃ c : Fin 15, (∀ i, i ≠ (14 : Fin 15) → H i c = 2) ∧
      ∀ j, j ≠ c → ∃ l, l ≠ j ∧ l ≠ c ∧
        ∀ k, k ≠ j → k ≠ c → columnGram H j k = if k = l then 3 else 0 := by
  obtain ⟨c, hc, huniq⟩ := friendship_unique_hub_column h
  rw [normalizeFriendshipHub_eq_self hh] at hc huniq
  let B := adjointExponents H
  let K := columnGram H
  let S := univ.erase c
  have hKS : rowGram B = K := rowGram_adjointExponents H
  have memS (k : Fin 15) : k ∈ S ↔ k ≠ c := by simp [S]
  have cardS : S.card = 14 := by simp [S]
  have hcsum {j : Fin 15} (hj : j ≠ c) : friendshipColumnSum H j = 2 := by
    obtain ⟨h₀, h₁, h₂, _⟩ := nonHubProfile h hh huniq hj
    exact nonHubColumn_sum h₀ h₁ h₂
  have hub_entry {j : Fin 15} (hj : j ≠ c) : K j c = ⟨-1, -2⟩ :=
    normalized_hub_gram_entry hh hc (hcsum hj)
  have hub_norm {j : Fin 15} (hj : j ≠ c) : (K j c).norm = 3 := by
    rw [hub_entry hj]
    decide
  have hub_norm' {j : Fin 15} (hj : j ≠ c) : (K c j).norm = 3 := by
    rw [← hKS, ← rowGram_star_apply, QuadraticAlgebra.norm_star, hKS]
    exact hub_norm hj
  have hd (j : Fin 15) : K j j = 15 := hKS ▸ rowGram_diag B j
  have hsum {j : Fin 15} (hj : j ∈ S) : ∑ l ∈ S.erase j, K j l = 3 := by
    have hs : ∑ l, K j l = ⟨17, -2⟩ := normalized_gram_row_sum h hh (hcsum ((memS j).mp hj))
    rw [← sum_erase_add (s := univ) _ (mem_univ c), ← sum_erase_add (s := S) _ hj,
      hd, hub_entry ((memS j).mp hj)] at hs
    have hconst : (⟨17, -2⟩ : Eisenstein) = (3 + 15) + ⟨-1, -2⟩ := by decide
    exact add_right_cancel (add_right_cancel (hs.trans hconst))
  have h9 {j k : Fin 15} (hj : j ∈ S) (hk : k ∈ S) (hn : K j k ≠ 0) :
      9 ≤ (K j k).norm := by
    have hcj : rowColour B j = 0 := adjoint_colour_zero hh (hcsum ((memS j).mp hj))
    have hck : rowColour B k = 0 := adjoint_colour_zero hh (hcsum ((memS k).mp hk))
    have hm := (gram_colour_arithmetic B (by decide) j k).2
    rw [hcj, hck, if_pos rfl, hKS] at hm
    have hnon := norm_nonneg (K j k)
    have hn0 : (K j k).norm ≠ 0 := fun hz => hn (norm_eq_zero.mp hz)
    omega
  let D (j : Fin 15) : ℤ := ∑ l ∈ S.erase j, (K j l).norm
  have hD (j : Fin 15) (hj : j ∈ S) : rowEnergy B j = D j + 3 := by
    unfold rowEnergy D
    have hmem : c ∈ univ.erase j := mem_erase.mpr ⟨((memS j).mp hj).symm, mem_univ _⟩
    have hcomm : (univ.erase j).erase c = S.erase j := by
      ext i
      simp [S, and_comm]
    rw [← sum_erase_add (s := univ.erase j) _ hmem, hcomm, hKS, hub_norm ((memS j).mp hj)]
  have hcD : rowEnergy B c = 42 := by
    unfold rowEnergy
    rw [hKS]
    change ∑ j ∈ S, (K c j).norm = _
    calc
      _ = ∑ _j ∈ S, (3 : ℤ) := sum_congr rfl fun j hj => hub_norm' ((memS j).mp hj)
      _ = _ := by simp [cardS]
  have hDsum : ∑ j ∈ S, D j = 126 := by
    have he := sum_rowEnergy_eq_twiceEnergy B
    rw [← sum_erase_add (s := univ) _ (mem_univ c), hcD] at he
    change (∑ j ∈ S, rowEnergy B j) + 42 = twiceEnergy B at he
    have he' : ∑ j ∈ S, rowEnergy B j = ∑ j ∈ S, (D j + 3) :=
      sum_congr rfl fun j hj => hD j hj
    rw [he', sum_add_distrib, twiceEnergy_adjoint, friendship_twiceEnergy h] at he
    simp [cardS] at he
    omega
  have hExists (j : Fin 15) (hj : j ∈ S) : ∃ l ∈ S.erase j, K j l ≠ 0 := by
    by_contra! hz
    have he := hsum hj
    have hzero := sum_eq_zero (f := K j) hz
    rw [hzero] at he
    exact (by decide : (0 : Eisenstein) ≠ 3) he
  have hDge (j : Fin 15) (hj : j ∈ S) : 9 ≤ D j := by
    obtain ⟨l, hl, hn⟩ := hExists j hj
    exact (h9 hj (mem_of_mem_erase hl) hn).trans
      (single_le_sum (fun k _ => norm_nonneg (K j k)) hl)
  have hDeq (j : Fin 15) (hj : j ∈ S) : D j = 9 := by
    have hzero : ∑ i ∈ S, (D i - 9) = 0 := by
      simp [sum_sub_distrib, hDsum, cardS]
    have hterm :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => sub_nonneg.mpr (hDge i hi))).mp hzero j hj
    omega
  refine ⟨c, hc, fun j hj => ?_⟩
  have hjS := (memS j).mpr hj
  obtain ⟨l, hl, hn⟩ := hExists j hjS
  refine ⟨l, (mem_erase.mp hl).1, (memS l).mp (mem_of_mem_erase hl), ?_⟩
  have hnon (k : Fin 15) (hk : k ∈ (S.erase j).erase l) : K j k = 0 := by
    have he := hDeq j hjS
    unfold D at he
    rw [← sum_erase_add (s := S.erase j) (fun k => (K j k).norm) hl] at he
    have hlge := h9 hjS (mem_of_mem_erase hl) hn
    have hge : 0 ≤ ∑ k ∈ (S.erase j).erase l, (K j k).norm := sum_nonneg fun k _ => norm_nonneg (K j k)
    have hz : ∑ k ∈ (S.erase j).erase l, (K j k).norm = 0 := by omega
    exact norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => norm_nonneg (K j k))).mp hz k hk)
  have hlval : K j l = 3 := by
    have he := hsum hjS
    rw [← sum_erase_add (s := S.erase j) (K j) hl, sum_eq_zero hnon, zero_add] at he
    exact he
  intro k hkj hkc
  by_cases hkl : k = l
  · simpa [hkl] using hlval
  · simpa only [if_neg hkl] using hnon k (mem_erase.mpr ⟨hkl, mem_erase.mpr ⟨hkj, (memS k).mpr hkc⟩⟩)

private theorem sum_three_terms {a R : Type*} [Fintype a] [DecidableEq a] [AddCommMonoid R]
    (f : a → R) {x y z : a} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : ∀ i, i ≠ x → i ≠ y → i ≠ z → f i = 0) :
    ∑ i, f i = f x + f y + f z := by
  let t : Finset a := {x, y, z}
  have hs : ∑ i ∈ t, f i = ∑ i, f i := sum_subset (subset_univ _) fun i _ hn => by
    apply hz i
    · intro he; exact hn (by simp [t, he])
    · intro he; exact hn (by simp [t, he])
    · intro he; exact hn (by simp [t, he])
  rw [← hs]
  have hnot : x ∉ ({y,z} : Finset a) := by simp [hxy, hxz]
  change ∑ i ∈ insert x ({y,z} : Finset a), f i = _
  rw [sum_insert hnot, sum_pair hyz, ← add_assoc]

private theorem root_injective : Function.Injective root := by
  intro a b h
  have hi (e : Phase) : ((root e).im : Phase) = e := by fin_cases e <;> rfl
  simpa only [hi] using congrArg (fun z : Eisenstein => (z.im : Phase)) h

private theorem friendship_leaf_gram :
    ∀ (i : Fin 7) (r : Fin 2) (j : Fin 15),
      friendshipGram (friendshipLeaf i r) j =
        if j = friendshipLeaf i r then 15 else
        if j = friendshipLeaf i (1-r) then 3 else
        if j = hub then delta else 0 := by decide +kernel

private theorem friendshipLeaf_ne_partner :
    ∀ (i : Fin 7) (r : Fin 2), friendshipLeaf i r ≠ friendshipLeaf i (1-r) := by decide +kernel

/-- The two-by-two blocks across the row and column matchings are symmetric.
Here `j,l` are partners in the column matching and `c` is its excluded hub column. -/
theorem friendship_matching_block_symmetry {H : Exponents 15} (h : rowGram H = friendshipGram)
    (hh : ∀ j, H (14 : Fin 15) j = 0)
    {c j l : Fin 15}
    (hc : ∀ i, i ≠ (14 : Fin 15) → H i c = 2)
    (huniq : ∀ k, (∀ i, i ≠ (14 : Fin 15) → H i k = 2) → k = c)
    (hj : j ≠ c) (hlj : l ≠ j) (hlc : l ≠ c)
    (hm : ∀ k, k ≠ j → k ≠ c → columnGram H j k = if k = l then 3 else 0)
    (i : Fin 7) (s : Fin 2) :
    H (friendshipLeaf i (1-s)) j = H (friendshipLeaf i s) l := by
  let a := friendshipLeaf i s
  let b := friendshipLeaf i (1-s)
  have hab : a ≠ b := friendshipLeaf_ne_partner i s
  have hah : a ≠ hub := friendshipLeaf_ne_hub i s
  have hbh : b ≠ hub := friendshipLeaf_ne_hub i (1-s)
  have hcol : ∀ k, columnGram H k j = if k = j then 15 else if k = l then 3 else
      if k = c then ⟨1,2⟩ else 0 := by
    intro k
    have hstar : columnGram H k j = star (columnGram H j k) := by
      rw [← rowGram_adjointExponents, rowGram_star_apply]
    rw [hstar]
    by_cases hkj : k = j
    · subst k
      rw [← rowGram_adjointExponents, rowGram_diag, if_pos rfl]
      decide
    · rw [if_neg hkj]
      by_cases hkc : k = c
      · subst k
        obtain ⟨h₀, h₁, h₂, _⟩ := nonHubProfile h hh huniq hj
        rw [normalized_hub_gram_entry hh hc (nonHubColumn_sum h₀ h₁ h₂),
          if_neg hlc.symm, if_pos rfl]
        decide
      · rw [hm k hkj hkc, if_neg hkc]
        split <;> decide
  have he := congrArg (fun M : Matrix (Fin 15) (Fin 15) Eisenstein => M a j)
    (gram_intertwines H)
  rw [Matrix.mul_apply, Matrix.mul_apply, h] at he
  have hg (k : Fin 15) : friendshipGram a k =
      if k = a then 15 else if k = b then 3 else if k = hub then delta else 0 :=
    friendship_leaf_gram i s k
  have hL : (∑ k, friendshipGram a k * matrix H k j) =
      15 * root (H a j) + 3 * root (H b j) + delta := by
    rw [sum_three_terms _ hab hah hbh]
    · simp only [hg, if_true, if_neg hab.symm, if_neg hah.symm, if_neg hbh.symm, hh, matrix,
        root_zero, mul_one]
    · intro k hka hkb hkh
      rw [show friendshipGram a k = 0 by
        simp only [hg, if_neg hka, if_neg hkb, if_neg hkh], zero_mul]
  have hR : (∑ k, matrix H a k * columnGram H k j) =
      root (H a j) * 15 + root (H a l) * 3 + delta := by
    rw [sum_three_terms _ hlj.symm hj hlc]
    · simp only [hcol, if_true, if_neg hlj, if_neg hj.symm, if_neg hlc.symm, matrix, hc a hah]
      rw [show root 2 * (⟨1,2⟩ : Eisenstein) = delta by decide]
    · intro k hkj hkl hkc
      rw [hcol, if_neg hkj, if_neg hkl, if_neg hkc, mul_zero]
  rw [hL, hR] at he
  have hmul : (3 : Eisenstein) * (root (H b j) - root (H a l)) = 0 := by linear_combination he
  exact root_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by decide)))

/-- Index a fixed-point-free involution on fourteen vertices by seven pairs. -/
theorem realize_pairs {α : Type*} [Fintype α] [LinearOrder α]
    (m : α → α) (hm : Function.Involutive m) (hfix : ∀ i, m i ≠ i)
    (hcard : Fintype.card α = 14) :
    ∃ e : Fin 7 × Fin 2 ≃ α, ∀ i s, m (e (i,s)) = e (i,1-s) := by
  let P := {j : α // j < m j}
  let f (q : P × Fin 2) := if q.2 = 0 then q.1.val else m q.1.val
  have hinj : Function.Injective f := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    fin_cases b <;> fin_cases c
    · exact Prod.ext (Subtype.ext h) rfl
    · change x.val = m y.val at h
      have hlt := x.property
      rw [h, hm] at hlt
      exact (lt_asymm hlt y.property).elim
    · change m x.val = y.val at h
      have hlt := y.property
      rw [← h, hm] at hlt
      exact (lt_asymm hlt x.property).elim
    · exact Prod.ext (Subtype.ext (hm.injective h)) rfl
  have hsurj : Function.Surjective f := by
    intro x
    rcases lt_or_gt_of_ne (hfix x).symm with hx | hx
    · exact ⟨(⟨x,hx⟩,0), rfl⟩
    · have hx' : m x < m (m x) := by rw [hm]; exact hx
      exact ⟨(⟨m x,hx'⟩,1), hm x⟩
  let a := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hP : Fintype.card P = 7 := by
    have he := Fintype.card_congr a
    rw [Fintype.card_prod, Fintype.card_fin, hcard] at he
    omega
  let b : Fin 7 ≃ P := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hP])
  refine ⟨(b.prodCongr (Equiv.refl _)).trans a, ?_⟩
  intro i s
  fin_cases s
  · rfl
  · exact hm (b i).val

private def columnHubIndex (c : Fin 15) : Fin 1 ≃ {j : Fin 15 // ¬ j ≠ c} where
  toFun _ := ⟨c, by simp⟩
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv i := Subtype.ext (not_ne_iff.mp i.property).symm

/-- A friendship factor with its hub and both matchings placed at the
canonical indices. Each of its forty-nine two-by-two blocks is symmetric. -/
structure FriendshipPairedFactor (H : Exponents 15) : Prop where
  row_gram : rowGram H = friendshipGram
  hub_row : ∀ j, H 14 j = 0
  hub_column : ∀ i, i ≠ 14 → H i 14 = 2
  column_pairs : ∀ i s, columnGram H (friendshipLeaf i s) (friendshipLeaf i (1-s)) = 3
  column_orthogonal : ∀ i j, i ≠ j → ∀ r s,
    columnGram H (friendshipLeaf i r) (friendshipLeaf j s) = 0
  block_symmetry : ∀ i j r s,
    H (friendshipLeaf i (1-r)) (friendshipLeaf j s) =
      H (friendshipLeaf i r) (friendshipLeaf j (1-s))

/-- Column monomials put any factor of the canonical friendship Gram into
paired form. -/
theorem friendship_factor_paired {H : Exponents 15} (h : rowGram H = friendshipGram) :
    ∃ K : Exponents 15, MonomialEquivalent H K ∧ FriendshipPairedFactor K := by
  classical
  let A := normalizeFriendshipHub H
  have hA : rowGram A = friendshipGram := (rowGram_normalizeFriendshipHub H).trans h
  have hh : ∀ j, A hub j = 0 := normalizeFriendshipHub_hub H
  obtain ⟨c, hc, huniq⟩ := friendship_unique_hub_column h
  obtain ⟨c', hc', hpairs⟩ := friendship_column_matching hA hh
  have hec : c' = c := huniq c' hc'
  subst c'
  let S := {j : Fin 15 // j ≠ c}
  have hmExists (j : S) : ∃ l : S, l ≠ j ∧
      ∀ k, k ≠ j.val → k ≠ c → columnGram A j.val k = if k = l.val then 3 else 0 := by
    obtain ⟨l, hlj, hlc, hl⟩ := hpairs j.val j.property
    exact ⟨⟨l,hlc⟩, fun he => hlj (congrArg Subtype.val he), hl⟩
  choose m hm hvals using hmExists
  have hmVal (j : S) : columnGram A j.val (m j).val = 3 := by
    rw [hvals j _ (Subtype.val_injective.ne (hm j)) (m j).property, if_pos rfl]
  have hmInv : Function.Involutive m := by
    intro j
    have hstar : columnGram A (m j).val j.val = 3 := by
      have hs := rowGram_star_apply (adjointExponents A) j.val (m j).val
      rw [rowGram_adjointExponents, hmVal] at hs
      exact hs.symm
    by_contra hn
    have hv := hvals (m j) j.val (Subtype.val_injective.ne (hm j).symm) j.property
    have hn' : j ≠ m (m j) := fun hg => hn hg.symm
    rw [if_neg (Subtype.val_injective.ne hn'), hstar] at hv
    exact (by decide : (3 : Eisenstein) ≠ 0) hv
  have hcard : Fintype.card S = 14 := by
    change Fintype.card {j : Fin 15 // ¬j = c} = 14
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  obtain ⟨e, he⟩ := realize_pairs m hmInv hm hcard
  let ec : (Fin 7 × Fin 2) ⊕ Fin 1 ≃ Fin 15 :=
    (e.sumCongr (columnHubIndex c)).trans (Equiv.sumCompl (· ≠ c))
  let p := pairedIndex.symm.trans ec
  let K : Exponents 15 := fun i j => A i (p j)
  have hpHub : p hub = c := by rw [← pairedIndex_hub 0]; rfl
  have hpLeaf (i : Fin 7) (s : Fin 2) : p (friendshipLeaf i s) = (e (i,s)).val := by
    change ec (pairedIndex.symm (pairedIndex (.inl (i,s)))) = _
    rw [pairedIndex.symm_apply_apply]
    rfl
  have hcol (j k : Fin 15) : columnGram K j k = columnGram A (p j) (p k) := rfl
  refine ⟨K, ⟨Equiv.refl _, p, 0, fun j => -H hub (p j), fun i j => ?_⟩, ?_⟩
  · simp [K, A, normalizeFriendshipHub, sub_eq_add_neg]
  refine ⟨?_, fun j => hh (p j), ?_, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    rw [← hA, rowGram_apply, rowGram_apply]
    exact Equiv.sum_comp p (fun l => root (A i l - A j l))
  · intro i hi
    change A i (p hub) = 2
    rw [hpHub]
    exact hc i hi
  · intro i s
    rw [hcol, hpLeaf, hpLeaf, ← he]
    exact hmVal _
  · intro i j hij r s
    have hn : (e (j,s)).val ≠ (e (i,r)).val :=
      (Subtype.val_injective.comp e.injective).ne (fun hjs => hij (congrArg Prod.fst hjs).symm)
    have hn' : (e (j,s)).val ≠ (m (e (i,r))).val := by
      rw [he]
      exact (Subtype.val_injective.comp e.injective).ne
        (fun hjs => hij (congrArg Prod.fst hjs).symm)
    rw [hcol, hpLeaf, hpLeaf, hvals _ _ hn (e (j,s)).property, if_neg hn']
  · intro i j r s
    change A (friendshipLeaf i (1-r)) (p (friendshipLeaf j s)) =
      A (friendshipLeaf i r) (p (friendshipLeaf j (1-s)))
    rw [hpLeaf, hpLeaf, ← he]
    exact friendship_matching_block_symmetry hA hh hc huniq (e (j,s)).property
      (Subtype.val_injective.ne (hm (e (j,s)))) (m (e (j,s))).property (hvals _) i r


/-- The top row of each symmetric two-by-two block. -/
def friendshipBlock (H : Exponents 15) (i j : Fin 7) : Phase × Phase :=
  (H (friendshipLeaf i 0) (friendshipLeaf j 0), H (friendshipLeaf i 0) (friendshipLeaf j 1))

theorem FriendshipPairedFactor.swap_entries {H : Exponents 15} (h : FriendshipPairedFactor H)
    (i j : Fin 7) :
    H (friendshipLeaf i 1) (friendshipLeaf j 0) = (friendshipBlock H i j).2 ∧
    H (friendshipLeaf i 1) (friendshipLeaf j 1) = (friendshipBlock H i j).1 := by
  exact ⟨h.block_symmetry i j 0 0, h.block_symmetry i j 0 1⟩

/-- Count a phase in the fourteen leaf entries of the first row of a pair. -/
def blockRowCount (row : Fin 7 → Phase × Phase) (e : Phase) : ℤ :=
  ∑ j, ((if (row j).1 = e then 1 else 0) + (if (row j).2 = e then 1 else 0))

theorem FriendshipPairedFactor.block_row_counts {H : Exponents 15} (h : FriendshipPairedFactor H)
    (i : Fin 7) :
    blockRowCount (friendshipBlock H i) 0 = 6 ∧
    blockRowCount (friendshipBlock H i) 1 = 4 ∧
    blockRowCount (friendshipBlock H i) 2 = 4 := by
  have hs (e : Phase) : phaseCount (H (friendshipLeaf i 0)) e =
      blockRowCount (friendshipBlock H i) e + (if (2 : Phase) = e then 1 else 0) := by
    unfold phaseCount
    rw [sum_pairs_hub]
    simp only [h.hub_column _ (friendshipLeaf_ne_hub _ _), blockRowCount, friendshipBlock]
    rfl
  obtain ⟨h0,h1,h2⟩ := normalized_leaf_counts h.row_gram h.hub_row i 0
  rw [hs] at h0 h1 h2
  simp only [if_neg (by decide : (2 : Phase) ≠ 0),
    if_neg (by decide : (2 : Phase) ≠ 1), add_zero] at h0 h1
  change blockRowCount (friendshipBlock H i) 2 + 1 = 5 at h2
  exact ⟨h0, h1, by omega⟩

/-- The set of unequal symmetric blocks in one row or column. -/
def unequalBlocks (row : Fin 7 → Phase × Phase) : Finset (Fin 7) :=
  univ.filter (fun j => (row j).1 ≠ (row j).2)

private theorem swap_pair_inner (a b : Phase) :
    root (a-b) + root (b-a) = algebraMap ℤ Eisenstein (2 - (if a = b then 0 else 3)) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem gram_star_phase_apply (H : Exponents 15) (i j : Fin 15) :
    columnGram H i j = ∑ k : Fin 15, root (H k j - H k i) := by
  rw [← rowGram_adjointExponents, rowGram_apply]
  simp [adjointExponents, sub_eq_add_neg, add_comm]

private theorem card_eq_four_of_swap_gram (row : Fin 7 → Phase × Phase)
    (hs : (∑ j, (root ((row j).1-(row j).2) + root ((row j).2-(row j).1))) +
      (1 : Eisenstein) = 3) :
    (unequalBlocks row).card = 4 := by
  simp_rw [swap_pair_inner] at hs
  rw [← map_sum] at hs
  have hr := congrArg QuadraticAlgebra.re hs
  change (∑ j : Fin 7, (2 - (if (row j).1 = (row j).2 then 0 else 3) : ℤ)) + 1 = 3 at hr
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin] at hr
  have hf : ∑ j : Fin 7, (if (row j).1 = (row j).2 then (0 : ℤ) else 3) =
      3 * ((unequalBlocks row).card : ℤ) := by
    rw [show 3 * ((unequalBlocks row).card : ℤ) = ∑ _j ∈ unequalBlocks row, (3 : ℤ) by
      simp [mul_comm]]
    simp only [unequalBlocks, sum_filter]
    apply sum_congr rfl
    intro j _
    split <;> simp [*]
  rw [hf] at hr
  norm_num at hr
  omega

theorem FriendshipPairedFactor.unequal_rows_card {H : Exponents 15} (h : FriendshipPairedFactor H)
    (i : Fin 7) : (unequalBlocks (friendshipBlock H i)).card = 4 := by
  apply card_eq_four_of_swap_gram
  have hs := leaf_pair_gram i
  rw [← h.row_gram, rowGram_apply, sum_pairs_hub] at hs
  have hi0 := friendshipLeaf_ne_hub i 0
  have hi1 := friendshipLeaf_ne_hub i 1
  simp only [h.hub_column _ hi0, h.hub_column _ hi1, sub_self, root_zero] at hs
  convert hs using 2
  apply sum_congr rfl
  intro j _
  rw [(h.swap_entries i j).1, (h.swap_entries i j).2]
  rfl

theorem FriendshipPairedFactor.unequal_cols_card {H : Exponents 15} (h : FriendshipPairedFactor H)
    (j : Fin 7) : (unequalBlocks (fun i => friendshipBlock H i j)).card = 4 := by
  apply card_eq_four_of_swap_gram
  have hs := h.column_pairs j 0
  change columnGram H (friendshipLeaf j 0) (friendshipLeaf j 1) = 3 at hs
  rw [gram_star_phase_apply, sum_pairs_hub] at hs
  simp only [h.hub_row, sub_self, root_zero] at hs
  convert hs using 2
  apply sum_congr rfl
  intro i _
  rw [(h.swap_entries i j).1, (h.swap_entries i j).2, add_comm]
  rfl

/-- The lifted Gram products for the two relative orientations of a row pair. -/
def pairedInner (a b : Fin 7 → Phase × Phase) (cross : Bool) : Eisenstein :=
  ∑ j, if cross then
    root ((a j).1 - (b j).2) + root ((a j).2 - (b j).1)
  else
    root ((a j).1 - (b j).1) + root ((a j).2 - (b j).2)

/-- A paired row with a zero hub, optionally swapping both entries in every pair. -/
def pairedExponentRow (a : Fin 7 → Phase × Phase) (cross : Bool) : Fin 15 → Phase := fun j =>
  match pairedIndex.symm j with
  | .inr _ => 0
  | .inl (i,s) => if (s = 0) != cross then (a i).1 else (a i).2

theorem pairedExponentRows_inner (a b : Fin 7 → Phase × Phase) (cross : Bool) :
    (∑ j, root (pairedExponentRow a false j - pairedExponentRow b cross j)) =
      pairedInner a b cross + 1 := by
  rw [sum_pairs_hub]
  have hh : pairedExponentRow a false hub = 0 ∧
      pairedExponentRow b cross hub = 0 := by
    rw [← pairedIndex_hub 0]
    simp [pairedExponentRow]
  have hf (i : Fin 7) (s : Fin 2) (c : Fin 7 → Phase × Phase) (x : Bool) :
      pairedExponentRow c x (friendshipLeaf i s) =
        if (s = 0) != x then (c i).1 else (c i).2 := by simp [pairedExponentRow, friendshipLeaf]
  simp_rw [hf, hh.1, hh.2, sub_self, root_zero, pairedInner]
  congr 1
  apply sum_congr rfl
  intro i _
  cases cross <;> rfl

private theorem friendship_leaf_gram_other :
    ∀ (i k : Fin 7) (r s : Fin 2), i ≠ k →
      friendshipGram (friendshipLeaf i r) (friendshipLeaf k s) = 0 := by decide +kernel

theorem FriendshipPairedFactor.block_row_inner {H : Exponents 15} (h : FriendshipPairedFactor H)
    (i k : Fin 7) (hik : i ≠ k) (cross : Bool) :
    pairedInner (friendshipBlock H i) (friendshipBlock H k) cross = -1 := by
  let r : Fin 2 := if cross then 1 else 0
  have hs := friendship_leaf_gram_other i k 0 r hik
  rw [← h.row_gram, rowGram_apply, sum_pairs_hub] at hs
  simp only [h.hub_column _ (friendshipLeaf_ne_hub _ _), sub_self, root_zero] at hs
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← hs]
  apply congrArg (· + 1)
  unfold pairedInner
  apply sum_congr rfl
  intro j _
  cases cross
  · rfl
  · simp only [r, if_true, (h.swap_entries k j).1, (h.swap_entries k j).2, friendshipBlock]

private theorem pairedInner_sub (a b : Fin 7 → Phase × Phase) :
    pairedInner a b false - pairedInner a b true =
      ∑ j, (root (a j).1 - root (a j).2) * star (root (b j).1 - root (b j).2) := by
  unfold pairedInner
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [star_sub, root_sub, root_sub, root_sub, root_sub]
  ring

/-- Orthogonality of the difference vectors prevents a single common unequal
block. Since both supports have size four in seven coordinates, they overlap
in at least two positions. -/
theorem FriendshipPairedFactor.unequal_overlap_lower {H : Exponents 15} (h : FriendshipPairedFactor H)
    (i k : Fin 7) (hik : i ≠ k) :
    2 ≤ ((unequalBlocks (friendshipBlock H i)) ∩ (unequalBlocks (friendshipBlock H k))).card := by
  let a := friendshipBlock H i
  let b := friendshipBlock H k
  let s := unequalBlocks a
  let t := unequalBlocks b
  have hu := card_union_add_card_inter s t
  have hn : (s ∪ t).card ≤ 7 := by
    simpa using card_le_univ (s := s ∪ t)
  have hs := h.unequal_rows_card i
  have ht := h.unequal_rows_card k
  change s.card = 4 at hs
  change t.card = 4 at ht
  change 2 ≤ (s ∩ t).card
  by_contra! hlt
  have he : (s ∩ t).card = 1 := by omega
  obtain ⟨j,hj⟩ := card_eq_one.mp he
  let f (l : Fin 7) := (root (a l).1 - root (a l).2) * star (root (b l).1 - root (b l).2)
  have hz : ∑ l, f l = 0 := by
    change ∑ l, (root (a l).1 - root (a l).2) * star (root (b l).1 - root (b l).2) = 0
    rw [← pairedInner_sub, h.block_row_inner i k hik false, h.block_row_inner i k hik true, sub_self]
  have hnon (l : Fin 7) (hl : l ∉ s ∩ t) : f l = 0 := by
    have heq : (a l).1 = (a l).2 ∨ (b l).1 = (b l).2 := by
      simpa only [s,t,unequalBlocks,mem_inter,mem_filter,mem_univ,true_and,not_and_or,not_not] using hl
    rcases heq with heq | heq <;> simp [f,heq]
  have hrestrict : ∑ l ∈ s ∩ t, f l = ∑ l, f l :=
    sum_subset (subset_univ _) (fun l _ hl => hnon l hl)
  rw [hj, sum_singleton, hz] at hrestrict
  have hjmem : j ∈ s ∩ t := by simp [hj]
  have ha : (a j).1 ≠ (a j).2 := (mem_filter.mp (mem_inter.mp hjmem).1).2
  have hb : (b j).1 ≠ (b j).2 := (mem_filter.mp (mem_inter.mp hjmem).2).2
  exact (mul_ne_zero (sub_ne_zero.mpr (root_injective.ne ha))
    (star_ne_zero.mpr (sub_ne_zero.mpr (root_injective.ne hb)))) hrestrict


private theorem sum_mem_cards (s : Finset (Fin 7)) (v : Fin 7 → Finset (Fin 7)) :
    ∑ k : Fin 7, (s ∩ v k).card =
      ∑ j ∈ s, (univ.filter (fun k => j ∈ v k)).card := by
  have h₁ (k : Fin 7) : (s ∩ v k).card = ∑ j ∈ s, if j ∈ v k then 1 else 0 := by
    rw [← sum_filter, ← card_eq_sum_ones, filter_mem_eq_inter]
  have h₂ (j : Fin 7) : (univ.filter (fun k => j ∈ v k)).card =
      ∑ k : Fin 7, if j ∈ v k then 1 else 0 := by
    rw [card_eq_sum_ones, sum_filter]
  rw [sum_congr rfl (fun k _ => h₁ k), sum_comm]
  exact sum_congr rfl (fun j _ => (h₂ j).symm)

theorem FriendshipPairedFactor.unequal_overlap_eq_two {H : Exponents 15} (h : FriendshipPairedFactor H)
    (i k : Fin 7) (hik : i ≠ k) :
    ((unequalBlocks (friendshipBlock H i)) ∩ (unequalBlocks (friendshipBlock H k))).card = 2 := by
  let v := fun r => unequalBlocks (friendshipBlock H r)
  have hcol (j : Fin 7) : (univ.filter (fun k => j ∈ v k)).card = 4 := by
    simpa [v, unequalBlocks] using h.unequal_cols_card j
  have hrow (j : Fin 7) : (v j).card = 4 := h.unequal_rows_card j
  have hsum : ∑ k : Fin 7, (v i ∩ v k).card = 16 := by
    rw [sum_mem_cards, sum_congr rfl (fun j _ => hcol j), sum_const, hrow]
    decide
  have hother : ∑ k ∈ univ.erase i, (v i ∩ v k).card = 12 := by
    have hh := sum_erase_add univ (fun k => (v i ∩ v k).card) (mem_univ i)
    rw [inter_self, hrow, hsum] at hh
    omega
  change (v i ∩ v k).card = 2
  have hl := h.unequal_overlap_lower i k hik
  by_contra hn
  have hlt : 2 < (v i ∩ v k).card :=
    lt_of_le_of_ne hl (fun he => hn he.symm)
  have hs : (∑ _l ∈ univ.erase i, (2 : ℕ)) < ∑ l ∈ univ.erase i, (v i ∩ v l).card := by
    apply sum_lt_sum
    · intro l hl
      exact h.unequal_overlap_lower i l (mem_erase.mp hl).1.symm
    · exact ⟨k, mem_erase.mpr ⟨hik.symm, mem_univ _⟩, hlt⟩
  rw [hother, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hs
  norm_num at hs

/-- Equal phase pairs carry the incidence relation of the Fano plane. -/
def equalBlocks (row : Fin 7 → Phase × Phase) : Finset (Fin 7) := (unequalBlocks row)ᶜ

@[simp] theorem mem_equalBlocks {row : Fin 7 → Phase × Phase} {j : Fin 7} :
    j ∈ equalBlocks row ↔ (row j).1 = (row j).2 := by
  simp [equalBlocks, unequalBlocks]

theorem FriendshipPairedFactor.equal_rows_card {H : Exponents 15} (h : FriendshipPairedFactor H)
    (i : Fin 7) : (equalBlocks (friendshipBlock H i)).card = 3 := by
  simp [equalBlocks, card_compl, h.unequal_rows_card]

theorem FriendshipPairedFactor.equal_overlap_eq_one {H : Exponents 15} (h : FriendshipPairedFactor H)
    (i k : Fin 7) (hik : i ≠ k) :
    ((equalBlocks (friendshipBlock H i)) ∩ (equalBlocks (friendshipBlock H k))).card = 1 := by
  let s := unequalBlocks (friendshipBlock H i)
  let t := unequalBlocks (friendshipBlock H k)
  have hc := card_union_add_card_inter s t
  have hs : s.card = 4 := h.unequal_rows_card i
  have ht : t.card = 4 := h.unequal_rows_card k
  have hi : (s ∩ t).card = 2 := h.unequal_overlap_eq_two i k hik
  have hu : (s ∪ t).card = 6 := by omega
  change (sᶜ ∩ tᶜ).card = 1
  rw [← compl_union, card_compl, hu, Fintype.card_fin]


/-- Reconstruct a symmetric friendship factor from its blocks and fixed hubs. -/
def assembleFriendshipBlocks (B : Fin 7 → Fin 7 → Phase × Phase) : Exponents 15 := fun i j =>
  match pairedIndex.symm i, pairedIndex.symm j with
  | .inr _, _ => 0
  | .inl _, .inr _ => 2
  | .inl (r,a), .inl (c,b) => if a = b then (B r c).1 else (B r c).2

/-- Swap the two indices of one pair when the bit is set. -/
def flipFriendshipPair (b : Bool) (s : Fin 2) : Fin 2 := if b then 1-s else s

@[simp] theorem flipFriendshipPair_involutive (b : Bool) (s : Fin 2) :
    flipFriendshipPair b (flipFriendshipPair b s) = s := by
  cases b <;> fin_cases s <;> decide

private def pairIndexPerm (p : Equiv.Perm (Fin 7)) (f : Fin 7 → Bool) :
    Equiv.Perm (Fin 7 × Fin 2) where
  toFun x := (p x.1, flipFriendshipPair (f x.1) x.2)
  invFun x := (p.symm x.1, flipFriendshipPair (f (p.symm x.1)) x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- Pair permutations and independent swaps of the two leaves of each pair. -/
def friendshipPairPerm (p : Equiv.Perm (Fin 7)) (f : Fin 7 → Bool) : Equiv.Perm (Fin 15) :=
  pairedIndex.symm.trans (((pairIndexPerm p f).sumCongr (Equiv.refl _)).trans pairedIndex)

@[simp] theorem friendshipPairPerm_leaf (p : Equiv.Perm (Fin 7)) (f : Fin 7 → Bool)
    (i : Fin 7) (s : Fin 2) :
    friendshipPairPerm p f (friendshipLeaf i s) =
      friendshipLeaf (p i) (flipFriendshipPair (f i) s) := by
  unfold friendshipPairPerm friendshipLeaf
  simp [pairIndexPerm]

@[simp] theorem friendshipPairPerm_hub (p : Equiv.Perm (Fin 7)) (f : Fin 7 → Bool) :
    friendshipPairPerm p f (14 : Fin 15) = 14 := by
  rw [← show pairedIndex (.inr 0) = (14 : Fin 15) from rfl]
  unfold friendshipPairPerm
  simp

/-- Forward action of a pair relabeling and its independent flips. -/
def friendshipPairReindex (p : Fin 7 → Fin 7) (f : Fin 7 → Bool) (i : Fin 15) : Fin 15 :=
  match pairedIndex.symm i with
  | .inl (j,s) => friendshipLeaf (p j) (flipFriendshipPair (f j) s)
  | .inr _ => 14

theorem friendshipPairPerm_eq_reindex (p : Equiv.Perm (Fin 7)) (f : Fin 7 → Bool)
    (i : Fin 15) : friendshipPairPerm p f i = friendshipPairReindex p f i := by
  obtain ⟨i,rfl⟩ := pairedIndex.surjective i
  rcases i with ⟨i,s⟩ | i
  · change friendshipPairPerm p f (friendshipLeaf i s) =
      friendshipPairReindex p f (pairedIndex (.inl (i,s)))
    rw [friendshipPairPerm_leaf]
    simp [friendshipPairReindex]
  · have hi : pairedIndex (.inr i) = (14 : Fin 15) := pairedIndex_hub i
    rw [friendshipPairReindex, Equiv.symm_apply_apply, hi, friendshipPairPerm_hub]

/-- The top row of a block after possibly swapping exactly one of its
row and column pairs. -/
def orientFriendshipBlock (b : Bool) (x : Phase × Phase) : Phase × Phase :=
  if b then x.swap else x

theorem FriendshipPairedFactor.reindex_blocks_eq {H : Exponents 15}
    (h : FriendshipPairedFactor H) (p q : Equiv.Perm (Fin 7)) (u v : Fin 7 → Bool)
    (i j : Fin 15) :
    H (friendshipPairPerm p u i) (friendshipPairPerm q v j) =
      assembleFriendshipBlocks
        (fun r c => orientFriendshipBlock (xor (u r) (v c)) (friendshipBlock H (p r) (q c))) i j := by
  obtain ⟨i,rfl⟩ := pairedIndex.surjective i
  obtain ⟨j,rfl⟩ := pairedIndex.surjective j
  rcases i with ⟨i,a⟩ | i <;> rcases j with ⟨j,b⟩ | j
  · change H (friendshipPairPerm p u (friendshipLeaf i a))
      (friendshipPairPerm q v (friendshipLeaf j b)) = _
    rw [friendshipPairPerm_leaf, friendshipPairPerm_leaf]
    unfold assembleFriendshipBlocks
    simp only [Equiv.symm_apply_apply]
    fin_cases a <;> fin_cases b <;> cases hu : u i <;> cases hv : v j <;>
      simp [flipFriendshipPair, orientFriendshipBlock, friendshipBlock,
        (h.swap_entries (p i) (q j)).1, (h.swap_entries (p i) (q j)).2]
  · have he := pairedIndex_hub j
    rw [he, friendshipPairPerm_hub]
    refine (h.hub_column _ ?_).trans ?_
    · change friendshipPairPerm p u (friendshipLeaf i a) ≠ _
      rw [friendshipPairPerm_leaf]
      exact friendshipLeaf_ne_hub _ _
    · unfold assembleFriendshipBlocks
      rw [← he]
      simp
  · have he := pairedIndex_hub i
    rw [he, friendshipPairPerm_hub, h.hub_row]
    unfold assembleFriendshipBlocks
    rw [← he]
    simp
  · have he := pairedIndex_hub i
    rw [he, friendshipPairPerm_hub, h.hub_row]
    unfold assembleFriendshipBlocks
    rw [← he]
    simp

theorem FriendshipPairedFactor.equiv_assembled_blocks {H : Exponents 15}
    (h : FriendshipPairedFactor H) (p q : Equiv.Perm (Fin 7)) (u v : Fin 7 → Bool) :
    MonomialEquivalent H (assembleFriendshipBlocks
      (fun r c => orientFriendshipBlock (xor (u r) (v c)) (friendshipBlock H (p r) (q c)))) := by
  refine ⟨friendshipPairPerm p u, friendshipPairPerm q v, 0, 0, fun i j => ?_⟩
  simpa using (h.reindex_blocks_eq p q u v i j).symm

end Det15
