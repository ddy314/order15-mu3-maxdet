import Det15.Triangle
import Det15.ComplexModel

namespace Det15

open Finset

/-- The phase and multiplicity of the sum of two entries of a paired block. -/
structure TrianglePairSum where
  phase : Phase
  double : Bool

namespace TrianglePairSum

def value (s : TrianglePairSum) : Eisenstein :=
  (if s.double then 2 else -1) * root s.phase

private theorem triple_pattern (s : Fin 3 → TrianglePairSum)
    (hc : ∑ j, (s j).double.toNat ≤ 2) (hz : ∑ j, (s j).value = 0) :
    ((∑ j, (s j).double.toNat) = 1 ∧ ∀ j, (s j).phase = (s 0).phase) ∨
    (∑ j, (s j).double.toNat) = 0 := by
  simp only [Fin.sum_univ_three] at *
  simp only [value, ite_mul, neg_one_mul] at hz
  rcases triangle_block_sum_pattern _ _ _ _ _ _ hc hz with ⟨h, h01,h12⟩ | ⟨h,_⟩
  · refine Or.inl ⟨h, fun j => ?_⟩
    fin_cases j
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
  · exact Or.inr h

private theorem two_triples_pattern (s : Bool → Fin 3 → TrianglePairSum)
    (hc : ∑ b, ∑ j, (s b j).double.toNat = 2)
    (hz : ∀ b, ∑ j, (s b j).value = 0) (b : Bool) :
    ((∑ j, (s b j).double.toNat) = 1 ∧ ∀ j, (s b j).phase = (s b 0).phase) := by
  rw [Fintype.sum_bool] at hc
  rcases triple_pattern (s false) (by omega) (hz false) with h₀ | h₀ <;>
    rcases triple_pattern (s true) (by omega) (hz true) with h₁ | h₁
  · cases b
    · exact h₀
    · exact h₁
  · omega
  · omega
  · omega

private theorem dot_pattern (a b : Fin 3 → Bool)
    (ha : ∑ j, (a j).toNat = 1) (hb : ∑ j, (b j).toNat = 1) :
    (∑ j, (if a j then (2 : ℤ) else -1) * (if b j then 2 else -1)) =
      if a = b then 6 else -3 := by
  have h : ∀ a b : Fin 3 → Bool, (∑ j, (a j).toNat) = 1 → (∑ j, (b j).toNat) = 1 →
    (∑ j, (if a j then (2 : ℤ) else -1) * (if b j then 2 else -1)) =
      if a = b then 6 else -3 := by decide +kernel
  exact h a b ha hb

private theorem inner_pattern (s t : Fin 3 → TrianglePairSum)
    (hs : (∑ j, (s j).double.toNat) = 1 ∧ ∀ j, (s j).phase = (s 0).phase)
    (ht : (∑ j, (t j).double.toNat) = 1 ∧ ∀ j, (t j).phase = (t 0).phase) :
    (∑ j, (s j).value * star (t j).value) =
      if (fun j => (s j).double) = (fun j => (t j).double) then
        6 * root ((s 0).phase - (t 0).phase)
      else -3 * root ((s 0).phase - (t 0).phase) := by
  let a : Fin 3 → Bool := fun j => (s j).double
  let b : Fin 3 → Bool := fun j => (t j).double
  let f (c : Bool) : ℤ := if c then 2 else -1
  let r := root ((s 0).phase - (t 0).phase)
  have hv (j : Fin 3) : (s j).value * star (t j).value = ((f (a j) * f (b j) : ℤ) : Eisenstein) * r := by
    rw [show (s j).value = (f (a j) : Eisenstein) * root (s 0).phase by
      unfold value; rw [hs.2 j]; cases h : (s j).double <;> simp [a, f, h],
      show (t j).value = (f (b j) : Eisenstein) * root (t 0).phase by
        unfold value; rw [ht.2 j]; cases h : (t j).double <;> simp [b, f, h]]
    rw [star_mul, star_intCast, Int.cast_mul, show r = _ from root_sub _ _]
    ring
  simp_rw [hv]
  rw [← sum_mul, ← Int.cast_sum]
  change ((∑ j, (if a j then (2 : ℤ) else -1) * (if b j then 2 else -1) : ℤ) : Eisenstein) * r = _
  rw [dot_pattern a b hs.1 ht.1]
  change (↑(if a = b then (6 : ℤ) else -3) : Eisenstein) * r =
    if a = b then 6 * r else -3 * r
  split <;> simp

/-- The paired-block sums of two rows in opposite triangle groups cannot be orthogonal.
The two groups must separately sum to zero, and precisely two pairs are doubled. -/
theorem opposite_groups_inner_ne_zero (s t : Bool → Fin 3 → TrianglePairSum)
    (hsc : ∑ b, ∑ j, (s b j).double.toNat = 2)
    (htc : ∑ b, ∑ j, (t b j).double.toNat = 2)
    (hsz : ∀ b, ∑ j, (s b j).value = 0) (htz : ∀ b, ∑ j, (t b j).value = 0) :
    (∑ b, ∑ j, (s b j).value * star (t b j).value) ≠ 0 := by
  classical
  rw [Fintype.sum_bool, inner_pattern _ _ (two_triples_pattern s hsc hsz true)
    (two_triples_pattern t htc htz true), inner_pattern _ _ (two_triples_pattern s hsc hsz false)
    (two_triples_pattern t htc htz false)]
  let same (b : Bool) := (fun j => (s b j).double) = (fun j => (t b j).double)
  by_cases h₁ : same true <;> by_cases h₂ : same false
  · simp only [same] at h₁ h₂
    rw [if_pos h₁, if_pos h₂]
    exact triangle_two_terms_nonzero _ _ true true
  · simp only [same] at h₁ h₂
    rw [if_pos h₁, if_neg h₂]
    exact triangle_two_terms_nonzero _ _ true false
  · simp only [same] at h₁ h₂
    rw [if_neg h₁, if_pos h₂]
    exact triangle_two_terms_nonzero _ _ false true
  · simp only [same] at h₁ h₂
    rw [if_neg h₁, if_neg h₂]
    exact triangle_two_terms_nonzero _ _ false false

end TrianglePairSum

/-- Decode the sum of two phases, absorbing a common phase shift. -/
private def shiftedPairSum (a b shift : Phase) : TrianglePairSum :=
  ⟨(if a = b then a else -a-b) - shift, decide (a = b)⟩

private theorem shiftedPairSum_value (a b shift : Phase) :
    (shiftedPairSum a b shift).value = (root a + root b) * star (root shift) := by
  revert a b shift
  decide +kernel

private theorem paired_inner_real (a b shift : Phase) :
    (root (a-b) + root (b-a)).re = 3 * ((shiftedPairSum a b shift).double.toNat : ℤ) - 1 := by
  revert a b shift
  decide +kernel

private theorem doubles_of_inner_sum (a b shift : Bool → Fin 3 → Phase)
    (h : ∑ g, ∑ j, (root (a g j - b g j) + root (b g j - a g j)).re = 0) :
    ∑ g, ∑ j, (shiftedPairSum (a g j) (b g j) (shift g j)).double.toNat = 2 := by
  simp_rw [show ∀ g j,
      (root (a g j - b g j) + root (b g j - a g j)).re =
        3 * ((shiftedPairSum (a g j) (b g j) (shift g j)).double.toNat : ℤ) - 1 from
    fun _ _ => paired_inner_real _ _ _] at h
  simp only [Fintype.sum_bool, Fin.sum_univ_three] at *
  omega

private theorem root_one_ne_two : root (1 : Phase) ≠ root (2 : Phase) := by decide

private theorem fourier_groups_sum_zero (s : Bool → Fin 3 → TrianglePairSum)
    (h0 : ∑ g, ∑ j, (s g j).value = 0)
    (h1 : ∑ g, ∑ j, (s g j).value * root (if g then 1 else 2) = 0) :
    ∀ g, ∑ j, (s g j).value = 0 := by
  let x := ∑ j, (s true j).value
  let y := ∑ j, (s false j).value
  have hxy : x + y = 0 := by simpa only [Fintype.sum_bool] using h0
  have hy : y = -x := eq_neg_of_add_eq_zero_right hxy
  have h : x * root 1 + y * root 2 = 0 := by
    simpa only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← sum_mul] using h1
  rw [hy, neg_mul, ← sub_eq_add_neg, ← mul_sub] at h
  have hp := congrArg toComplex h
  rw [map_mul, map_zero] at hp
  have hx : x = 0 := by
    by_contra hn
    exact (mul_ne_zero (toComplex_ne_zero hn)
      (toComplex_ne_zero (sub_ne_zero.mpr root_one_ne_two))) hp
  intro g
  cases g
  · change y = 0
    rw [hy, hx, neg_zero]
  · exact hx

private theorem shiftedPairSum_inner (a b c d e : Phase) :
    (shiftedPairSum a b e).value * star (shiftedPairSum c d e).value =
      (root a + root b) * star (root c + root d) := by
  rw [shiftedPairSum_value, shiftedPairSum_value, star_mul, star_star]
  have h : star (root e) * root e = 1 := by rw [star_root, ← root_mul, neg_add_cancel, root_zero]
  calc
    _ = (root a + root b) * (star (root e) * root e) * star (root c + root d) := by ring
    _ = _ := by rw [h, mul_one]

/-- The final normalized triangle obstruction in terms of the two pair rows.
The two Fourier equations in each row encode its orthogonality to the triangle. -/
theorem paired_fourier_block_obstruction
    (a b c d shift : Bool → Fin 3 → Phase)
    (ha : ∑ g, ∑ j, (root (a g j - b g j) + root (b g j - a g j)).re = 0)
    (hc : ∑ g, ∑ j, (root (c g j - d g j) + root (d g j - c g j)).re = 0)
    (hrowA : ∀ k : Fin 2, ∑ g, ∑ j, (root (a g j) + root (b g j)) *
      star (root (shift g j - (if g then 1 else 2) * (k.val : Phase))) = 0)
    (hrowC : ∀ k : Fin 2, ∑ g, ∑ j, (root (c g j) + root (d g j)) *
      star (root (shift g j - (if g then 1 else 2) * (k.val : Phase))) = 0) :
    (∑ g, ∑ j, (root (a g j) + root (b g j)) * star (root (c g j) + root (d g j))) ≠ 0 := by
  let s := fun g j => shiftedPairSum (a g j) (b g j) (shift g j)
  let t := fun g j => shiftedPairSum (c g j) (d g j) (shift g j)
  have hgroup (u v : Bool → Fin 3 → Phase)
      (hh : ∀ k : Fin 2, ∑ g, ∑ j, (root (u g j) + root (v g j)) *
        star (root (shift g j - (if g then 1 else 2) * (k.val : Phase))) = 0) :
      ∀ g, ∑ j, (shiftedPairSum (u g j) (v g j) (shift g j)).value = 0 := by
    apply fourier_groups_sum_zero
    · have h0 := hh 0
      simpa only [shiftedPairSum_value, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] using h0
    · have h1 := hh 1
      simpa only [shiftedPairSum_value, show (1 : Fin 2).val = 1 by decide,
        Nat.cast_one, mul_one, one_mul, root_sub, star_mul, star_star, mul_assoc, mul_left_comm, mul_comm] using h1
  have hf := TrianglePairSum.opposite_groups_inner_ne_zero s t
    (doubles_of_inner_sum a b shift ha) (doubles_of_inner_sum c d shift hc)
    (hgroup a b hrowA) (hgroup c d hrowC)
  simpa only [s, t, shiftedPairSum_inner] using hf

/-- Three triangle vertices and two groups of three pairs. -/
abbrev TrianglePairIndex := Fin 3 ⊕ (Bool × Fin 3 × Fin 2)

def pairVertex (g : Bool) (i : Fin 3) (j : Fin 2) : TrianglePairIndex := .inr (g,i,j)

def polarity (g : Bool) : Phase := if g then 1 else 2

def indexedInner (H : TrianglePairIndex → TrianglePairIndex → Phase)
    (i j : TrianglePairIndex) : Eisenstein :=
  ∑ k, root (H i k) * star (root (H j k))

private theorem triangle_profile_sum (a : Phase) (g : Bool) :
    ∑ k : Fin 3, root (a - polarity g * (k.val : Phase)) = 0 := by
  revert a g
  decide +kernel

private theorem opposite_profile_inner (a b : Phase) :
    ∑ k : Fin 3, root (a - polarity true * (k.val : Phase)) *
      star (root (b - polarity false * (k.val : Phase))) = 0 := by
  revert a b
  decide +kernel

/-- Contradiction for the triangle-plus-matching support after the central
block, Fourier profiles and pair orientations have been normalized. -/
theorem no_normalized_triangle_matching_gram
    (H : TrianglePairIndex → TrianglePairIndex → Phase)
    (rowShift colShift : Bool → Fin 3 → Phase) (centralPhase : Phase)
    (hcentral : ∀ i j : Fin 3, H (.inl i) (.inl j) = centralPhase)
    (hrows : ∀ g i a (j : Fin 3),
      H (pairVertex g i a) (.inl j) = rowShift g i - polarity g * (j.val : Phase))
    (hcols : ∀ g i a (j : Fin 3),
      H (.inl j) (pairVertex g i a) = colShift g i - polarity g * (j.val : Phase))
    (hswap : ∀ g i h j,
      H (pairVertex g i 1) (pairVertex h j 0) = H (pairVertex g i 0) (pairVertex h j 1) ∧
      H (pairVertex g i 1) (pairVertex h j 1) = H (pairVertex g i 0) (pairVertex h j 0))
    (hpair : ∀ g i, indexedInner H (pairVertex g i 0) (pairVertex g i 1) = 3)
    (hcross : ∀ g i a j, indexedInner H (pairVertex g i a) (.inl j) = 0)
    (hopposite : ∀ i j a b, indexedInner H (pairVertex true i a) (pairVertex false j b) = 0) :
    False := by
  let a (g : Bool) (i : Fin 3) (h : Bool) (j : Fin 3) :=
    H (pairVertex g i 0) (pairVertex h j 0)
  let b (g : Bool) (i : Fin 3) (h : Bool) (j : Fin 3) :=
    H (pairVertex g i 0) (pairVertex h j 1)
  have hunit (r : Phase) : root r * star (root r) = 1 := by
    rw [← root_sub, sub_self, root_zero]
  have hdouble (g) (i : Fin 3) :
      (∑ h, ∑ j, (root (a g i h j - b g i h j) + root (b g i h j - a g i h j)).re) = 0 := by
    have hp := hpair g i
    unfold indexedInner at hp
    rw [Fintype.sum_sum_type] at hp
    have hc : (∑ j : Fin 3, root (H (pairVertex g i 0) (.inl j)) *
        star (root (H (pairVertex g i 1) (.inl j)))) = 3 := by
      simp only [hrows, hunit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hc] at hp
    have hp' := add_left_cancel (hp.trans (add_zero (3 : Eisenstein)).symm)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hp'
    change (∑ h, ∑ j, (root (a g i h j) * star (root (H (pairVertex g i 1) (pairVertex h j 0))) +
      root (b g i h j) * star (root (H (pairVertex g i 1) (pairVertex h j 1))))) = 0 at hp'
    simp only [hswap, ← root_sub] at hp'
    change (∑ h, ∑ j, (root (a g i h j - b g i h j) +
      root (b g i h j - a g i h j))) = 0 at hp'
    let re : Eisenstein →+ ℤ := ⟨⟨QuadraticAlgebra.re, rfl⟩, fun _ _ => rfl⟩
    have hh := congrArg re hp'
    simp only [map_sum, map_zero] at hh
    exact hh
  have hFourier (g) (i : Fin 3) (k : Fin 2) :
      (∑ h, ∑ j, (root (a g i h j) + root (b g i h j)) *
        star (root (colShift h j - (if h then 1 else 2) * (k.val : Phase)))) = 0 := by
    let K : Fin 3 := ⟨k.val, by omega⟩
    have hp := hcross g i 0 K
    unfold indexedInner at hp
    rw [Fintype.sum_sum_type] at hp
    have hc : (∑ j : Fin 3, root (H (pairVertex g i 0) (.inl j)) *
        star (root (H (.inl K) (.inl j)))) = 0 := by
      simp only [hcentral, hrows, ← sum_mul, triangle_profile_sum, zero_mul]
    rw [hc, zero_add] at hp
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hp
    change (∑ h, ∑ j, (root (a g i h j) * star (root (H (.inl K) (pairVertex h j 0))) +
        root (b g i h j) * star (root (H (.inl K) (pairVertex h j 1))))) = 0 at hp
    simpa only [hcols, ← add_mul, polarity, K] using hp
  have hzero (v : Fin 2) :
      (∑ h, ∑ j, (root (a true 0 h j) * star (root (H (pairVertex false 0 v) (pairVertex h j 0))) +
          root (b true 0 h j) * star (root (H (pairVertex false 0 v) (pairVertex h j 1))))) = 0 := by
    have hp := hopposite 0 0 0 v
    unfold indexedInner at hp
    rw [Fintype.sum_sum_type] at hp
    have hc : (∑ j : Fin 3, root (H (pairVertex true 0 0) (.inl j)) *
        star (root (H (pairVertex false 0 v) (.inl j)))) = 0 := by
      simp only [hrows]
      exact opposite_profile_inner _ _
    rw [hc, zero_add] at hp
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hp
    exact hp
  have hz := congrArg₂ (· + ·) (hzero 0) (hzero 1)
  simp only [hswap, zero_add] at hz
  rw [← sum_add_distrib] at hz
  simp_rw [← sum_add_distrib] at hz
  apply paired_fourier_block_obstruction (a true 0) (b true 0) (a false 0) (b false 0) colShift
    (hdouble true 0) (hdouble false 0) (hFourier true 0) (hFourier false 0)
  rw [← hz]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro j _
  simp only [a, b, star_add]
  ring

/-- A zero sum of three roots has one of the two Fourier polarities, up to a shift. -/
theorem triangle_fourier_profile_of_sum_zero (v : Fin 3 → Phase)
    (h : ∑ j, root (v j) = 0) :
    ∃ (a : Phase) (g : Bool), ∀ j, v j = a - polarity g * (j.val : Phase) := by
  have ht : ∀ w : Fin 3 → Phase, (∑ j, root (w j)) = 0 →
      ∃ (a : Phase) (g : Bool), ∀ j, w j = a - polarity g * (j.val : Phase) := by
    decide +kernel
  exact ht v h

def triangleDefect : Matrix TrianglePairIndex TrianglePairIndex Eisenstein
  | .inl i, .inl j => (if i = j then 1 else 0) - 1
  | .inr (g,i,a), .inr (h,j,b) => if (g,i,1-a) = (h,j,b) then 1 else 0
  | _, _ => 0

private theorem triangleDefect_pair_left
    (X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein) (g : Bool) (i : Fin 3)
    (a : Fin 2) (c : TrianglePairIndex) :
    (triangleDefect * X) (pairVertex g i a) c = X (pairVertex g i (1-a)) c := by
  rw [Matrix.mul_apply, sum_eq_single (pairVertex g i (1-a))]
  · simp [triangleDefect, pairVertex]
  · intro k _ hk
    cases k with
    | inl j => simp [triangleDefect, pairVertex]
    | inr k =>
      have he : (g,i,1-a) ≠ k := fun h => hk (congrArg Sum.inr h.symm)
      simp [triangleDefect, pairVertex, he]
  · simp

private theorem triangleDefect_pair_right
    (X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein) (g : Bool) (i : Fin 3)
    (a : Fin 2) (r : TrianglePairIndex) :
    (X * triangleDefect) r (pairVertex g i a) = X r (pairVertex g i (1-a)) := by
  have him (b : Fin 2) : 1 - (1-b) = b := by abel
  rw [Matrix.mul_apply, sum_eq_single (pairVertex g i (1-a))]
  · simp [triangleDefect, pairVertex, him]
  · intro k _ hk
    cases k with
    | inl j => simp [triangleDefect, pairVertex]
    | inr k =>
      obtain ⟨h,j,b⟩ := k
      have hne : (h,j,1-b) ≠ (g,i,a) := by
        intro e
        have he := congrArg (fun q : Bool × Fin 3 × Fin 2 => (q.1,q.2.1,1-q.2.2)) e
        change (h,j,1-(1-b)) = (g,i,1-a) at he
        rw [him] at he
        exact hk (congrArg Sum.inr he)
      simp [triangleDefect, pairVertex, hne]
  · simp

private theorem triangleDefect_triangle_right
    (X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein) (r : TrianglePairIndex) (j : Fin 3) :
    (X * triangleDefect) r (.inl j) = X r (.inl j) - ∑ k : Fin 3, X r (.inl k) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, triangleDefect, mul_zero, sum_const_zero,
    add_zero, mul_sub, mul_one, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]

private theorem triangleDefect_triangle_left
    (X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein) (i : Fin 3) (c : TrianglePairIndex) :
    (triangleDefect * X) (.inl i) c = X (.inl i) c - ∑ k : Fin 3, X (.inl k) c := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, triangleDefect, zero_mul, sum_const_zero,
    add_zero, sub_mul, one_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

/-- The normalized defects enforce symmetric pair blocks and give zero sums
on the triangle side of every pair. -/
theorem triangle_matching_intertwiner
    (X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein)
    (h : triangleDefect * X = X * triangleDefect) :
    (∀ g i a h j b, X (pairVertex g i (1-a)) (pairVertex h j b) =
      X (pairVertex g i a) (pairVertex h j (1-b))) ∧
    (∀ g i a, ∑ k : Fin 3, X (pairVertex g i a) (.inl k) = 0) ∧
    (∀ g i a, ∑ k : Fin 3, X (.inl k) (pairVertex g i a) = 0) := by
  have hsym (g : Bool) (i : Fin 3) (a : Fin 2) (b : Fin 3) :
      X (pairVertex g i (1-a)) (.inl b) =
      X (pairVertex g i a) (.inl b) - ∑ k : Fin 3, X (pairVertex g i a) (.inl k) := by
    have he := congrFun (congrFun h (pairVertex g i a)) (Sum.inl b)
    simpa only [triangleDefect_pair_left, triangleDefect_triangle_right] using he
  have hsym' (g : Bool) (i : Fin 3) (a : Fin 2) (b : Fin 3) :
      X (.inl b) (pairVertex g i (1-a)) =
      X (.inl b) (pairVertex g i a) - ∑ k : Fin 3, X (.inl k) (pairVertex g i a) := by
    have he := congrFun (congrFun h (Sum.inl b)) (pairVertex g i a)
    exact (by simpa only [triangleDefect_triangle_left, triangleDefect_pair_right] using he.symm)
  have hsum (v : Fin 2 → Fin 3 → Eisenstein)
      (hv : ∀ a b, v (1-a) b = v a b - ∑ k, v a k) (a : Fin 2) : ∑ k, v a k = 0 := by
    have hh (b : Fin 2) : (∑ k, v (1-b) k) = (-2 : Eisenstein) * ∑ k, v b k := by
      simp_rw [hv b, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h₀ := hh a
    have h₁ := hh (1-a)
    rw [show 1 - (1-a) = a by abel, h₀] at h₁
    have hh' := congrArg toComplex h₁
    simp only [map_mul, map_neg, show toComplex (2 : Eisenstein) = 2 from map_natCast toComplex 2] at hh'
    have hz : toComplex (∑ k, v a k) = 0 := by
      linear_combination (-1/3 : ℂ) * hh'
    by_contra hn
    exact toComplex_ne_zero hn hz
  refine ⟨?_, fun g i a => hsum (fun b k => X (pairVertex g i b) (.inl k)) (hsym g i) a,
    fun g i a => hsum (fun b k => X (.inl k) (pairVertex g i b)) (hsym' g i) a⟩
  intro g i a h' j b
  have he := congrFun (congrFun h (pairVertex g i a)) (pairVertex h' j b)
  simpa only [triangleDefect_pair_left, triangleDefect_pair_right] using he


private theorem triangle_sum_bound (v : Fin 3 → Phase) :
    (∑ j, root (v j)).norm ≤ 9 ∧ ((∑ j, root (v j)).norm = 9 → ∀ i, v i = v 0) := by
  revert v
  decide +kernel

/-- With normalized defects, the triangle rectangle saturates the norm bound
of a three-root sum in each column. Its entries therefore all have one phase. -/
theorem triangle_central_block_constant
    (H : TrianglePairIndex → TrianglePairIndex → Phase)
    (hcomm : let X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := fun i j => root (H i j)
      triangleDefect * X = X * triangleDefect)
    (hGram : ∀ i j : Fin 3,
      indexedInner H (.inl i) (.inl j) = if i = j then 15 else -3) :
    ∃ a : Phase, ∀ i j : Fin 3, H (.inl i) (.inl j) = a := by
  let X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := fun i j => root (H i j)
  let S (j : TrianglePairIndex) := ∑ i : Fin 3, X (.inl i) j
  have hS := (triangle_matching_intertwiner X hcomm).2.2
  have hnorm : (∑ j : Fin 3, (S (.inl j)).norm) = 27 := by
    have hprod : (∑ j, S j * star (S j)) = (27 : Eisenstein) := by
      calc
        _ = ∑ j : TrianglePairIndex, ∑ i : Fin 3, ∑ k : Fin 3,
            X (.inl i) j * star (X (.inl k) j) := by
          apply sum_congr rfl
          intro j _
          dsimp only [S]
          rw [star_sum, sum_mul_sum]
        _ = ∑ i : Fin 3, ∑ k : Fin 3, indexedInner H (.inl i) (.inl k) := by
          rw [sum_comm]
          exact sum_congr rfl (fun i _ => sum_comm)
        _ = 27 := by
          simp only [hGram, Fin.sum_univ_three]
          decide +kernel
    have hN : (∑ j, (S j).norm) = 27 := by
      simp_rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← map_sum] at hprod
      exact congrArg QuadraticAlgebra.re hprod
    rw [Fintype.sum_sum_type] at hN
    have hzero (j : Bool × Fin 3 × Fin 2) : S (.inr j) = 0 :=
      hS j.1 j.2.1 j.2.2
    simp only [hzero, QuadraticAlgebra.norm_zero, sum_const_zero, add_zero] at hN
    exact hN
  have hcol (i j : Fin 3) : H (.inl i) (.inl j) = H (.inl 0) (.inl j) := by
    have hb (k : Fin 3) : (S (.inl k)).norm ≤ 9 :=
      (triangle_sum_bound (fun x => H (.inl x) (.inl k))).1
    have hsum : (S (.inl j)).norm = 9 := by
      rw [Fin.sum_univ_three] at hnorm
      have h0 := hb 0
      have h1 := hb 1
      have h2 := hb 2
      have h₀ : (S (.inl 0)).norm = 9 := by omega
      have h₁ : (S (.inl 1)).norm = 9 := by omega
      have h₂ : (S (.inl 2)).norm = 9 := by omega
      fin_cases j
      · exact h₀
      · exact h₁
      · exact h₂
    exact (triangle_sum_bound (fun x => H (.inl x) (.inl j))).2 hsum i
  have hrow_sum (i j : Fin 3) : S (.inl j) = ∑ k : Fin 3, X (.inl i) (.inl k) := by
    have hh := congrFun (congrFun (show triangleDefect * X = X * triangleDefect from hcomm)
      (Sum.inl i)) (Sum.inl j)
    rw [triangleDefect_triangle_left, triangleDefect_triangle_right, sub_right_inj] at hh
    exact hh
  have hs3 (j : Fin 3) : S (.inl j) = 3 * root (H (.inl 0) (.inl j)) := by
    simp only [S, X, hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  refine ⟨H (.inl 0) (.inl 0), fun i j => (hcol i j).trans ?_⟩
  have hsum := (hrow_sum 0 j).trans (hrow_sum 0 0).symm
  rw [hs3, hs3] at hsum
  have he := congrArg toComplex hsum
  simp only [map_mul, show toComplex (3 : Eisenstein) = 3 from map_natCast toComplex 3] at he
  have he' := mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) he
  have hr : ∀ a b : Phase, root a = root b → a = b := by decide +kernel
  apply hr
  by_contra hn
  exact toComplex_ne_zero (sub_ne_zero.mpr hn) (by rw [map_sub, he', sub_self])

end Det15
