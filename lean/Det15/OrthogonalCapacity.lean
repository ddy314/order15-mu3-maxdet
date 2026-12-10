import Det15.Colours
import Det15.CliqueSearch
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Equiv.Basic
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.BitVec.Lemmas

namespace Det15

open Finset

abbrev PhaseRow := Fin 15 → Phase

/-- Orthogonality for two length-fifteen exponent rows. -/
def OrthogonalRows (u v : PhaseRow) : Prop :=
  ∑ j, root (u j - v j) = 0

/-- Orthogonality of exponent rows is symmetric. -/
theorem orthogonalRows_symm {u v : PhaseRow} (h : OrthogonalRows u v) :
    OrthogonalRows v u := by
  unfold OrthogonalRows at h ⊢
  simpa only [star_sum, star_root, neg_sub, star_zero] using congrArg star h

theorem not_orthogonalRows_self (u : PhaseRow) : ¬ OrthogonalRows u u := by
  simp only [OrthogonalRows, sub_self, root_zero, sum_const, card_univ, Fintype.card_fin]
  decide

namespace OrthogonalCapacity

/-- The number of columns with a specified phase. -/
def count (f : PhaseRow) (a : Phase) : ℕ :=
  (univ.filter fun j => f j = a).card

private theorem sum_count (f : PhaseRow) : ∑ a, count f a = 15 := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 15))) (f := f) (t := univ)
    (fun _ _ => mem_univ _)
  simpa only [card_univ, Fintype.card_fin, count] using h.symm

private theorem sum_roots (f : PhaseRow) :
    ∑ j, root (f j) = ∑ a, count f a • root a := by
  rw [← sum_fiberwise (s := (univ : Finset (Fin 15))) f (fun j => root (f j))]
  apply sum_congr rfl
  intro a _
  rw [sum_congr rfl (fun j hj => congrArg root (mem_filter.mp hj).2)]
  simp [count]

private theorem count_three (f : PhaseRow) :
    count f 0 + count f 1 + count f 2 = 15 := by
  rw [← sum_count f]
  exact (Fin.sum_univ_three (fun a : Phase => count f a)).symm

/-- Vanishing of the Eisenstein inner product is equivalent to balance of the differences. -/
theorem orthogonalRows_iff_count (u v : PhaseRow) :
    OrthogonalRows u v ↔ ∀ a, count (fun j => u j - v j) a = 5 := by
  let f : PhaseRow := fun j => u j - v j
  change (∑ j, root (f j)) = 0 ↔ _
  rw [sum_roots f, show (∑ a : Phase, count f a • root a) =
      count f 0 • root 0 + count f 1 • root 1 + count f 2 • root 2 from
      Fin.sum_univ_three _]
  have hx := count_three f
  let re : Eisenstein →+ ℤ := ⟨⟨QuadraticAlgebra.re, rfl⟩, fun _ _ => rfl⟩
  let im : Eisenstein →+ ℤ := ⟨⟨QuadraticAlgebra.im, rfl⟩, fun _ _ => rfl⟩
  have hre : re (root 0) = 1 ∧ re (root 1) = 0 ∧ re (root 2) = -1 := by decide
  have him : im (root 0) = 0 ∧ im (root 1) = 1 ∧ im (root 2) = -1 := by decide
  constructor
  · intro h a
    have hr := congrArg re h
    have hi := congrArg im h
    simp only [map_add, map_nsmul, map_zero, hre.1, hre.2.1, hre.2.2] at hr
    simp only [map_add, map_nsmul, map_zero, him.1, him.2.1, him.2.2] at hi
    simp only [nsmul_eq_mul, mul_one, mul_zero, mul_neg, zero_add, add_zero] at hr hi
    have hro : (count f 0 : ℤ) - count f 2 = 0 := by simpa only [sub_eq_add_neg] using hr
    have hio : (count f 1 : ℤ) - count f 2 = 0 := by simpa only [sub_eq_add_neg] using hi
    fin_cases a
    · change count f 0 = 5
      omega
    · change count f 1 = 5
      omega
    · change count f 2 = 5
      omega
  · intro h
    rw [h 0, h 1, h 2]
    decide

private theorem count_comp (f : PhaseRow) (p : Equiv.Perm (Fin 15)) (a : Phase) :
    count (f ∘ p) a = count f a := by
  unfold count
  exact Finset.card_bijective p p.bijective (by intro i; simp)

private theorem orthogonalRows_affine (u v w : PhaseRow) (r s : Phase)
    (ε : Bool) (p : Equiv.Perm (Fin 15)) (h : OrthogonalRows u v) :
    OrthogonalRows (fun j => (if ε then -(u (p j) - w (p j)) else u (p j) - w (p j)) + r)
      (fun j => (if ε then -(v (p j) - w (p j)) else v (p j) - w (p j)) + s) := by
  rw [orthogonalRows_iff_count] at h ⊢
  intro a
  have hyp (b : Phase) : count ((fun j => u j - v j) ∘ p) b = 5 :=
    (count_comp _ p b).trans (h b)
  cases ε
  · convert hyp (a - r + s) using 1
    unfold count
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, Bool.false_eq_true, if_false, Function.comp_apply]
    constructor <;> intro e
    · linear_combination e
    · linear_combination e
  · convert hyp (-a + r - s) using 1
    unfold count
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, if_true, Function.comp_apply]
    constructor <;> intro e
    · linear_combination -e
    · linear_combination -e

/-- An entry of the phase contingency table of two rows. -/
def pairCount (u v : PhaseRow) (a b : Phase) : ℕ :=
  (univ.filter fun j => u j = a ∧ v j = b).card

private theorem sum_pairCount (u v : PhaseRow) (a : Phase) :
    ∑ b, pairCount u v a b = count u a := by
  rw [count, card_eq_sum_card_fiberwise (f := v) (t := univ) (fun _ _ => mem_univ _)]
  simp only [pairCount, filter_filter]

private theorem pairCount_flip (u v : PhaseRow) (a b : Phase) :
    pairCount u v a b = pairCount v u b a := by simp [pairCount, and_comm]

private theorem sum_pairCount_sub (u v : PhaseRow) (d : Phase) :
    ∑ a, pairCount u v a (a - d) = count (fun j => u j - v j) d := by
  rw [count, card_eq_sum_ones, ← sum_fiberwise (g := u)]
  apply sum_congr rfl
  intro a _
  rw [pairCount, card_eq_sum_ones, filter_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨by linear_combination h - k, h⟩
  · rintro ⟨h, k⟩
    exact ⟨k, by linear_combination k - h⟩

/-- Equal row sums, column sums and cyclic difference-diagonal sums force a
three-by-three contingency table to be constant on cyclic sum-diagonals. -/
theorem balanced_pairCount (u v : PhaseRow) (hu : ∀ a, count u a = 5)
    (hv : ∀ a, count v a = 5) (huv : OrthogonalRows u v) :
    ∀ a b, pairCount u v a b = pairCount u v 0 (a + b) := by
  have hr (a : Phase) :=
    (Fin.sum_univ_three (fun b : Phase => pairCount u v a b)).symm.trans
      ((sum_pairCount _ _ a).trans (hu a))
  have hc (b : Phase) : pairCount u v 0 b + pairCount u v 1 b + pairCount u v 2 b = 5 := by
    simp only [pairCount_flip u v]
    exact (Fin.sum_univ_three (fun a : Phase => pairCount v u b a)).symm.trans
      ((sum_pairCount _ _ b).trans (hv b))
  have hd (d : Phase) :=
    (Fin.sum_univ_three (fun a : Phase => pairCount u v a (a-d))).symm.trans
      ((sum_pairCount_sub _ _ d).trans ((orthogonalRows_iff_count _ _).mp huv d))
  have hr₀ := hr 0
  have hr₁ := hr 1
  have hr₂ := hr 2
  have hc₀ := hc 0
  have hc₁ := hc 1
  have hc₂ := hc 2
  have hd₀ := hd 0
  have hd₁ := hd 1
  have hd₂ := hd 2
  change pairCount u v 0 0 + pairCount u v 1 1 + pairCount u v 2 2 = 5 at hd₀
  change pairCount u v 0 2 + pairCount u v 1 0 + pairCount u v 2 1 = 5 at hd₁
  change pairCount u v 0 1 + pairCount u v 1 2 + pairCount u v 2 0 = 5 at hd₂
  intro a b
  fin_cases a <;> fin_cases b
  · rfl
  · rfl
  · rfl
  · change pairCount u v 1 0 = pairCount u v 0 1
    omega
  · change pairCount u v 1 1 = pairCount u v 0 2
    omega
  · change pairCount u v 1 2 = pairCount u v 0 0
    omega
  · change pairCount u v 2 0 = pairCount u v 0 2
    omega
  · change pairCount u v 2 1 = pairCount u v 0 0
    omega
  · change pairCount u v 2 2 = pairCount u v 0 1
    omega

/-- The canonical second row, after subtracting the first row. -/
def second : PhaseRow := ![0,0,0,0,0,1,1,1,1,1,2,2,2,2,2]

/-- The five three-row normal forms, indexed by the partition of five. -/
def third (t : Fin 5) : PhaseRow := ![
  ![0,0,0,0,0,2,2,2,2,2,1,1,1,1,1],
  ![0,0,0,0,1,0,2,2,2,2,1,1,1,1,2],
  ![0,0,0,1,1,0,0,2,2,2,1,1,1,2,2],
  ![0,0,0,1,2,0,1,2,2,2,0,1,1,1,2],
  ![0,0,1,1,2,0,0,1,2,2,0,1,1,2,2]] t

private def pattern (t : Fin 5) : Phase → ℕ :=
  ![![5,0,0], ![4,1,0], ![3,2,0], ![3,1,1], ![2,2,1]] t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem third_pattern :
    ∀ (t : Fin 5) (a b : Phase), pairCount second (third t) a b = pattern t (a + b) := by
  unfold pairCount
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem choose_pattern_fin :
    ∀ a b c : Fin 6, a.val + b.val + c.val = 5 →
      ∃ (t : Fin 5) (ε : Bool) (r : Phase),
        ∀ k : Phase, ![a.val,b.val,c.val] (if ε then -(k-r) else k-r) = pattern t k := by
  decide +kernel

private theorem choose_pattern (f : Phase → ℕ) (hf : f 0 + f 1 + f 2 = 5) :
    ∃ (t : Fin 5) (ε : Bool) (r : Phase),
      ∀ k : Phase, f (if ε then -(k-r) else k-r) = pattern t k := by
  let a : Fin 6 := ⟨f 0, by omega⟩
  let b : Fin 6 := ⟨f 1, by omega⟩
  let c : Fin 6 := ⟨f 2, by omega⟩
  have he : f = ![a.val,b.val,c.val] := by
    funext k
    fin_cases k <;> rfl
  rw [he]
  exact choose_pattern_fin a b c hf

private theorem pairCount_affine (u v : PhaseRow) (a b r : Phase) (ε : Bool) :
    pairCount (fun j => if ε then -u j else u j) (fun j => (if ε then -v j else v j) + r) a b =
      pairCount u v (if ε then -a else a) (if ε then -(b-r) else b-r) := by
  unfold pairCount
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  cases ε
  · simp [eq_sub_iff_add_eq]
  · simp only [if_true]
    constructor
    · rintro ⟨hu,hv⟩
      exact ⟨by linear_combination -hu, by linear_combination -hv⟩
    · rintro ⟨hu,hv⟩
      exact ⟨by linear_combination -hu, by linear_combination -hv⟩

private theorem perm_of_pairCounts {u v u' v' : PhaseRow}
    (h : ∀ a b, pairCount u v a b = pairCount u' v' a b) :
    ∃ p : Equiv.Perm (Fin 15), ∀ j, u' (p j) = u j ∧ v' (p j) = v j := by
  let f : Fin 15 → Phase × Phase := fun j => (u j, v j)
  let g : Fin 15 → Phase × Phase := fun j => (u' j, v' j)
  have hcard (q : Phase × Phase) : Fintype.card {j // f j = q} = Fintype.card {j // g j = q} := by
    obtain ⟨a,b⟩ := q
    simpa only [Fintype.card_subtype, f, g, Prod.mk.injEq, pairCount] using h a b
  let e (q : Phase × Phase) := Fintype.equivOfCardEq (hcard q)
  let p := Equiv.ofFiberEquiv e
  refine ⟨p, ?_⟩
  intro j
  have hp : g (p j) = f j := Equiv.ofFiberEquiv_map e j
  exact Prod.mk.inj hp

private theorem perm_of_balanced_pair {u v : PhaseRow} (hu : ∀ a, count u a = 5)
    (hv : ∀ a, count v a = 5) (huv : OrthogonalRows u v) :
    ∃ (t : Fin 5) (ε : Bool) (r : Phase) (p : Equiv.Perm (Fin 15)), ∀ j,
      (if ε then -u (p j) else u (p j)) = second j ∧
      (if ε then -v (p j) else v (p j)) + r = third t j := by
  let f := pairCount u v 0
  have hf : f 0 + f 1 + f 2 = 5 :=
    (Fin.sum_univ_three f).symm.trans ((sum_pairCount u v 0).trans (hu 0))
  obtain ⟨t,ε,r,ht⟩ := choose_pattern f hf
  have hc (a b : Phase) : pairCount second (third t) a b =
      pairCount (fun j => if ε then -u j else u j) (fun j => (if ε then -v j else v j) + r) a b := by
    rw [third_pattern, pairCount_affine, balanced_pairCount u v hu hv huv]
    rw [← ht (a+b)]
    congr 1
    cases ε <;> simp only [Bool.false_eq_true, if_false, if_true] <;> abel
  obtain ⟨p,hp⟩ := perm_of_pairCounts hc
  exact ⟨t,ε,r,p,hp⟩

/-- Squared magnitude of the sum of the columnwise products of three rows. -/
def tripleNorm (u v w : PhaseRow) : ℤ :=
  (∑ j, root (u j + v j + w j)).norm

private theorem phase_root_norm (a : Phase) : (root a).norm = 1 := by
  fin_cases a <;> decide

private theorem tripleNorm_affine (u v w y : PhaseRow) (a b c : Phase)
    (ε : Bool) (p : Equiv.Perm (Fin 15)) :
    let act (r : Phase) (f : PhaseRow) (j : Fin 15) :=
      (if ε then -(f (p j) - y (p j)) else f (p j) - y (p j)) + r
    tripleNorm (act a u) (act b v) (act c w) = tripleNorm u v w := by
  dsimp only
  have htri (j : Fin 15) : y j + y j + y j = 0 := by
    have hh : ∀ a : Phase, a + a + a = 0 := by decide
    exact hh _
  have he (j : Fin 15) :
      ((if ε then -(u (p j) - y (p j)) else u (p j) - y (p j)) + a) +
        ((if ε then -(v (p j) - y (p j)) else v (p j) - y (p j)) + b) +
        ((if ε then -(w (p j) - y (p j)) else w (p j) - y (p j)) + c) =
      (if ε then -(u (p j) + v (p j) + w (p j)) else u (p j) + v (p j) + w (p j)) +
        (a + b + c) := by
    cases ε <;> simp only [Bool.false_eq_true, if_false, if_true]
    · linear_combination -htri (p j)
    · linear_combination htri (p j)
  unfold tripleNorm
  simp_rw [he, root_mul]
  rw [← sum_mul]
  simp only [map_mul, phase_root_norm, mul_one]
  cases ε
  · simpa only [Bool.false_eq_true, if_false, root_mul] using
      congrArg QuadraticAlgebra.norm (Equiv.sum_comp p (fun j => root (u j + v j + w j)))
  · simp only [if_true, ← star_root, ← star_sum, QuadraticAlgebra.norm_star]
    simpa only [root_mul] using
      congrArg QuadraticAlgebra.norm (Equiv.sum_comp p (fun j => root (u j + v j + w j)))

/-- Three fixed orthogonal rows can be put in the five normal forms.
The other rows can simultaneously be dephased at the first column. -/
theorem normalize_three_with_invariance {m : ℕ} (H : Fin (m + 3) → PhaseRow)
    (hH : Pairwise fun i j => OrthogonalRows (H i) (H j)) :
    ∃ (t : Fin 5) (K : Fin (m + 3) → PhaseRow),
      Pairwise (fun i j => OrthogonalRows (K i) (K j)) ∧
      K 0 = 0 ∧ K 1 = second ∧ K 2 = third t ∧ (∀ i : Fin m, K (i.addNat 3) 0 = 0) ∧
      ∀ a b c, tripleNorm (K a) (K b) (K c) = tripleNorm (H a) (H b) (H c) := by
  have h10 : (1 : Fin (m + 3)) ≠ 0 := by
    intro h
    have he : 1 = 0 := congrArg Fin.val h
    omega
  have h20 : (2 : Fin (m + 3)) ≠ 0 := by
    intro h
    have he : 2 = 0 := congrArg Fin.val h
    omega
  have h12 : (1 : Fin (m + 3)) ≠ 2 := by
    intro h
    have he : 1 = 2 := congrArg Fin.val h
    omega
  let u : PhaseRow := fun j => H 1 j - H 0 j
  let v : PhaseRow := fun j => H 2 j - H 0 j
  have hu : ∀ a, count u a = 5 :=
    (orthogonalRows_iff_count _ _).mp (hH h10)
  have hv : ∀ a, count v a = 5 :=
    (orthogonalRows_iff_count _ _).mp (hH h20)
  have huv : OrthogonalRows u v := by
    simpa only [Bool.false_eq_true, if_false, Equiv.refl_apply, add_zero] using
      orthogonalRows_affine (H 1) (H 2) (H 0) 0 0 false (Equiv.refl _) (hH h12)
  obtain ⟨t,ε,r,p,hp⟩ := perm_of_balanced_pair hu hv huv
  let b (i : Fin (m + 3)) (j : Fin 15) :=
    if ε then -(H i (p j) - H 0 (p j)) else H i (p j) - H 0 (p j)
  let s (i : Fin (m + 3)) : Phase := if i = 2 then r else if i = 1 then 0 else -b i 0
  let K (i : Fin (m + 3)) (j : Fin 15) := b i j + s i
  refine ⟨t,K,?_,?_,?_,?_,?_,?_⟩
  · intro i j hij
    exact orthogonalRows_affine (H i) (H j) (H 0) (s i) (s j) ε p (hH hij)
  · funext j
    simp [K, b, s, h10.symm, h20.symm]
  · funext j
    simpa [K, b, s, u, h12] using (hp j).1
  · funext j
    simpa [K, b, s, v] using (hp j).2
  · intro i
    have h₁ : i.addNat 3 ≠ (1 : Fin (m + 3)) := by
      intro e
      have he : i.val + 3 = 1 := congrArg Fin.val e
      omega
    have h₂ : i.addNat 3 ≠ (2 : Fin (m + 3)) := by
      intro e
      have he : i.val + 3 = 2 := congrArg Fin.val e
      omega
    simp [K, s, h₁, h₂]

  · intro i j k
    exact tripleNorm_affine (H i) (H j) (H k) (H 0) (s i) (s j) (s k) ε p

theorem normalize_three {m : ℕ} (H : Fin (m + 3) → PhaseRow)
    (hH : Pairwise fun i j => OrthogonalRows (H i) (H j)) :
    ∃ (t : Fin 5) (K : Fin (m + 3) → PhaseRow),
      Pairwise (fun i j => OrthogonalRows (K i) (K j)) ∧
      K 0 = 0 ∧ K 1 = second ∧ K 2 = third t ∧ ∀ i : Fin m, K (i.addNat 3) 0 = 0 := by
  obtain ⟨t,K,hK,h0,h1,h2,hh,_⟩ := normalize_three_with_invariance H hH
  exact ⟨t,K,hK,h0,h1,h2,hh⟩

private def sortedWithin {α : Type*} (cell : Fin 15 → α) (u : PhaseRow) : Prop :=
  ∀ i j : Fin 15, i ≠ 0 → i < j → cell i = cell j → (u i).val ≤ (u j).val

/-- A column permutation fixing column zero and preserving each cell can
sort a row within the remaining columns of all cells simultaneously. -/
private theorem exists_sortedWithin {α : Type*} (cell : Fin 15 → α) (u : PhaseRow) :
    ∃ p : Equiv.Perm (Fin 15), p 0 = 0 ∧ (∀ j, cell (p j) = cell j) ∧
      sortedWithin cell (u ∘ p) := by
  classical
  let S : Finset (Equiv.Perm (Fin 15)) :=
    univ.filter fun p => p 0 = 0 ∧ ∀ j, cell (p j) = cell j
  have hid : Equiv.refl (Fin 15) ∈ S := by simp [S]
  let weight (p : Equiv.Perm (Fin 15)) (j : Fin 15) :=
    (j.val : ℤ) * (u (p j)).val
  let score (p : Equiv.Perm (Fin 15)) := ∑ j, weight p j
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image score ⟨_,hid⟩
  obtain ⟨h0,hcell⟩ := (mem_filter.mp hp).2
  refine ⟨p,h0,hcell,?_⟩
  intro i j hi hij hsame
  by_contra! hn
  have hij' : i ≠ j := ne_of_lt hij
  have hj : j ≠ 0 := by
    rintro rfl
    exact (not_lt_of_ge (Fin.zero_le _)) hij
  let q := Equiv.swap i j
  let p' := q.trans p
  have qcell (k : Fin 15) : cell (q k) = cell k := by
    by_cases hki : k = i
    · subst k
      simpa [q] using hsame.symm
    by_cases hkj : k = j
    · subst k
      simpa [q] using hsame
    simp [q, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hp' : p' ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · simp [p', q, Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm, h0]
    · intro k
      simpa [p', hcell] using qcell k
  have hrest : (∑ k ∈ (univ.erase i).erase j, weight p k) =
      ∑ k ∈ (univ.erase i).erase j, weight p' k := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
    have hki := (mem_erase.mp hk').1
    simp [weight, p', q, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hsi : i ∈ (univ : Finset (Fin 15)) := mem_univ _
  have hsj : j ∈ (univ : Finset (Fin 15)).erase i := mem_erase.mpr ⟨hij'.symm,mem_univ _⟩
  have hh := hmax p' hp'
  dsimp only [score] at hh
  rw [← sum_erase_add _ _ hsi, ← sum_erase_add _ _ hsj,
    ← sum_erase_add _ _ hsi, ← sum_erase_add _ _ hsj, hrest] at hh
  simp only [weight, p', Equiv.trans_apply, q, Equiv.swap_apply_left, Equiv.swap_apply_right] at hh
  have hi' : (i.val : ℤ) < j.val := by exact_mod_cast hij
  have hdec : ((u (p j)).val : ℤ) < (u (p i)).val := by exact_mod_cast hn
  nlinarith only [hh, mul_pos (sub_pos.mpr hi') (sub_pos.mpr hdec)]

private def orthogonalityTest (u v : PhaseRow) : Bool :=
  let cols := List.finRange 15
  cols.countP (fun j => u j - v j == 0) == 5 &&
    cols.countP (fun j => u j - v j == 1) == 5

private theorem orthogonalityTest_correct (u v : PhaseRow) :
    orthogonalityTest u v = true ↔ OrthogonalRows u v := by
  simp only [orthogonalityTest, Bool.and_eq_true, beq_iff_eq, List.countP_eq_length_filter]
  rw [orthogonalRows_iff_count]
  change count (fun j => u j - v j) 0 = 5 ∧ count (fun j => u j - v j) 1 = 5 ↔ _
  · have h := count_three (fun j => u j - v j)
    constructor
    · rintro ⟨h0,h1⟩ a
      fin_cases a
      · exact h0
      · exact h1
      · change count (fun j => u j - v j) 2 = 5
        omega
    · exact fun h => ⟨h 0, h 1⟩

@[ext] private structure PackedRow where
  zero : ℕ
  one : ℕ
  two : ℕ
  deriving DecidableEq

private def packPhase (u : PhaseRow) (phase : Phase) : List (Fin 15) → ℕ
  | [] => 0
  | j :: tail =>
    let bits := packPhase u phase tail
    if u j = phase then 2 ^ j.val ||| bits else bits

private theorem testBit_packPhase (u : PhaseRow) (phase : Phase) (s : List (Fin 15))
    (j : Fin 15) : (packPhase u phase s).testBit j.val = true ↔ j ∈ s ∧ u j = phase := by
  induction s with
  | nil => simp [packPhase]
  | cons i tail ih =>
    rw [packPhase]
    by_cases h : u i = phase
    · simp only [h, if_true, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
        decide_eq_true_eq, List.mem_cons]
      by_cases e : i = j
      · subst i
        simp [h]
      · have hv : i.val ≠ j.val := fun he => e (Fin.ext he)
        simp [Ne.symm e, hv]
    · rw [if_neg h, ih, List.mem_cons]
      constructor
      · exact fun ⟨hm,hp⟩ => ⟨Or.inr hm,hp⟩
      · rintro ⟨he | hm,hp⟩
        · exact (h (he ▸ hp)).elim
        · exact ⟨hm,hp⟩

private def pack (u : PhaseRow) : PackedRow :=
  let cols := List.finRange 15
  ⟨packPhase u 0 cols, packPhase u 1 cols, packPhase u 2 cols⟩

private def popcount15 (n : ℕ) : ℕ := (BitVec.ofNat 15 n).cpop.toNat

private theorem popcount15_eq (n : ℕ) :
    popcount15 n = (List.finRange 15).countP (fun j => n.testBit j.val) := by
  let x := BitVec.ofNat 15 n
  have h (k : ℕ) :
      x.cpopNatRec k 0 = (List.finRange k).countP (fun j => x.getLsbD j.val) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih, List.finRange_succ_last]
      simp [List.countP_map, Function.comp_def, Bool.toNat]
  rw [popcount15, BitVec.toNat_cpop, h]
  congr 1
  funext j
  change (BitVec.ofNat 15 n).getLsbD j.val = n.testBit j.val
  rw [BitVec.getLsbD_ofNat, decide_eq_true j.isLt, Bool.true_and]

private def packedTest (u v : PackedRow) : Bool :=
  let eqBits := (u.zero &&& v.zero) ||| (u.one &&& v.one) ||| (u.two &&& v.two)
  let nextBits := (u.one &&& v.zero) ||| (u.two &&& v.one) ||| (u.zero &&& v.two)
  popcount15 eqBits == 5 && popcount15 nextBits == 5

private theorem packedTest_eq (u v : PhaseRow) :
    packedTest (pack u) (pack v) = orthogonalityTest u v := by
  have h0 : ∀ a b : Phase, ((a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) ↔
      a - b = 0 := by decide
  have h1 : ∀ a b : Phase, ((a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 0 ∧ b = 2)) ↔
      a - b = 1 := by decide
  unfold packedTest orthogonalityTest
  have heq (j : Fin 15) : (((pack u).zero &&& (pack v).zero) |||
      ((pack u).one &&& (pack v).one) ||| ((pack u).two &&& (pack v).two)).testBit j.val =
      (u j - v j == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [pack, Nat.testBit_or, Nat.testBit_and, Bool.and_eq_true, Bool.or_eq_true,
      testBit_packPhase, List.mem_finRange, true_and, beq_iff_eq, or_assoc]
    exact h0 (u j) (v j)
  have hnext (j : Fin 15) : (((pack u).one &&& (pack v).zero) |||
      ((pack u).two &&& (pack v).one) ||| ((pack u).zero &&& (pack v).two)).testBit j.val =
      (u j - v j == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [pack, Nat.testBit_or, Nat.testBit_and, Bool.and_eq_true, Bool.or_eq_true,
      testBit_packPhase, List.mem_finRange, true_and, beq_iff_eq, or_assoc]
    exact h1 (u j) (v j)
  simp only [popcount15_eq, heq, hnext]

/-- A phase row encoded by its three indicator masks. -/
abbrev PackedPhaseRow := PackedRow

/-- Construct a packed row from an already supplied certificate's masks. -/
def packedPhaseRowOfMasks (zero one two : ℕ) : PackedPhaseRow := ⟨zero,one,two⟩

/-- Encode an exponent row for exact orthogonality testing. -/
def packPhaseRow (u : PhaseRow) : PackedPhaseRow := pack u

/-- Test the balanced differences using indicator masks. -/
def packedOrthogonalityTest (u v : PackedPhaseRow) : Bool := packedTest u v

theorem packedOrthogonalityTest_correct (u v : PhaseRow) :
    packedOrthogonalityTest (packPhaseRow u) (packPhaseRow v) = true ↔ OrthogonalRows u v := by
  change packedTest (pack u) (pack v) = true ↔ _
  rw [packedTest_eq, orthogonalityTest_correct]

private def packedAdj (u v : PackedRow) : Bool :=
  packedTest u v && packedTest v u

private theorem packedAdj_symm {u v : PackedRow} (h : packedAdj u v = true) :
    packedAdj v u = true := by simpa only [packedAdj, Bool.and_comm] using h

private theorem packedAdj_iff (u v : PhaseRow) :
    packedAdj (pack u) (pack v) = true ↔ OrthogonalRows u v := by
  simp only [packedAdj, Bool.and_eq_true, packedTest_eq, orthogonalityTest_correct]
  exact ⟨And.left, fun h => ⟨h,orthogonalRows_symm h⟩⟩

private theorem testBit_packPhase_ge (u : PhaseRow) (a : Phase) (s : List (Fin 15))
    (j : ℕ) (hj : 15 ≤ j) : (packPhase u a s).testBit j = false := by
  induction s with
  | nil => simp [packPhase]
  | cons i s ih =>
    have hne : i.val ≠ j := by have := i.isLt; omega
    by_cases he : u i = a <;> simp [packPhase, he, ih, Nat.testBit_or, hne]

private theorem testBit_packPhase_univ (u : PhaseRow) (a : Phase) (i : Fin 15) :
    (packPhase u a (List.finRange 15)).testBit i.val = decide (u i = a) := by
  apply Bool.eq_iff_iff.mpr
  simp [testBit_packPhase]

private def packedAdd (u v : PackedRow) : PackedRow :=
  ⟨(u.zero &&& v.zero) ||| (u.one &&& v.two) ||| (u.two &&& v.one),
   (u.zero &&& v.one) ||| (u.one &&& v.zero) ||| (u.two &&& v.two),
   (u.zero &&& v.two) ||| (u.one &&& v.one) ||| (u.two &&& v.zero)⟩

private theorem packedAdd_pack (u v : PhaseRow) : packedAdd (pack u) (pack v) = pack (u + v) := by
  have h0 : ∀ x y : Phase, ((x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) ↔
      x + y = 0 := by decide
  have h1 : ∀ x y : Phase, ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 2)) ↔
      x + y = 1 := by decide
  have h2 : ∀ x y : Phase, ((x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0)) ↔
      x + y = 2 := by decide
  apply PackedRow.ext
  all_goals
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 15
    · let i : Fin 15 := ⟨j,hj⟩
      simp only [packedAdd, pack, Nat.testBit_or, Nat.testBit_and]
      change _ = (packPhase (u + v) _ _).testBit i.val
      apply Bool.eq_iff_iff.mpr
      simp only [show j = i.val from rfl, testBit_packPhase, List.mem_finRange, true_and,
        Bool.and_eq_true, Bool.or_eq_true, Pi.add_apply, or_assoc]
      first | exact h0 (u i) (v i) | exact h1 (u i) (v i) | exact h2 (u i) (v i)
    · simp [packedAdd, pack, Nat.testBit_or, Nat.testBit_and,
        testBit_packPhase_ge _ _ _ _ (by omega : 15 ≤ j)]

/-- Sum of the squares of the three phase counts, used to compare triple
norms without subtraction. -/
private def packedScore (u : PackedRow) : ℕ :=
  (popcount15 u.zero)^2 + (popcount15 u.one)^2 + (popcount15 u.two)^2

private theorem popcount_pack_eq (u : PhaseRow) (a : Phase) :
    popcount15 (packPhase u a (List.finRange 15)) = count u a := by
  rw [popcount15_eq]
  simp only [testBit_packPhase_univ, List.countP_eq_length_filter]
  rfl

private theorem tripleNorm_eq_score (u v w : PhaseRow) :
    2 * tripleNorm u v w + 225 = 3 * (packedScore (pack (u+v+w)) : ℤ) := by
  let r := u + v + w
  change 2 * (∑ j, root (r j)).norm + 225 = _
  rw [sum_roots, show (∑ a : Phase, count r a • root a) =
    count r 0 • root 0 + count r 1 • root 1 + count r 2 • root 2 from
    Fin.sum_univ_three _]
  have h := count_three r
  simp only [packedScore, pack, popcount_pack_eq, Int.natCast_add, Int.natCast_pow]
  generalize hh0 : count r 0 = x at *
  generalize hh1 : count r 1 = y at *
  generalize hh2 : count r 2 = z at *
  have hr0 : root (0 : Phase) = ⟨1,0⟩ := rfl
  have hr1 : root (1 : Phase) = ⟨0,1⟩ := rfl
  have hr2 : root (2 : Phase) = ⟨-1,-1⟩ := rfl
  simp [hr0, hr1, hr2, QuadraticAlgebra.norm_def]
  have h' : (x : ℤ) + y + z = 15 := by exact_mod_cast h
  linear_combination -((x : ℤ) + y + z + 15) * h'

private def adjacentMask (P : Fin 14 → Prop) [DecidablePred P] : List (Fin 14) → ℕ
  | [] => 0
  | i :: s => if P i then (2 ^ i.val) ||| adjacentMask P s else adjacentMask P s

private theorem adjacentMask_bit (P : Fin 14 → Prop) [DecidablePred P] (s : List (Fin 14)) (k : ℕ) :
    (adjacentMask P s).testBit k = true ↔ ∃ i ∈ s, i.val = k ∧ P i := by
  induction s with
  | nil => simp [adjacentMask]
  | cons i s ih =>
    rw [adjacentMask]
    by_cases h : P i
    · simp only [h, if_pos, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq, ih, List.mem_cons]
      constructor
      · rintro (he | ⟨j,hj,hk,hp⟩)
        · exact ⟨i,Or.inl rfl,he,h⟩
        · exact ⟨j,Or.inr hj,hk,hp⟩
      · rintro ⟨j,rfl | hj,hk,hp⟩
        · exact Or.inl hk
        · exact Or.inr ⟨j,hj,hk,hp⟩
    · rw [if_neg h, ih]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨j,hj,hk,hp⟩
        exact ⟨j,Or.inr hj,hk,hp⟩
      · rintro ⟨j,rfl | hj,hk,hp⟩
        · exact (h hp).elim
        · exact ⟨j,hj,hk,hp⟩

private def sameCell (t : Fin 5) (j : Fin 15) : Phase × Phase := (second j,third t j)

private def cellMask (t : Fin 5) : ℕ :=
  adjacentMask (fun i => i.val ≠ 0 ∧ sameCell t i.castSucc = sameCell t i.succ) (List.finRange 14)

private def sameNext (u : PackedRow) : ℕ :=
  (u.zero &&& (u.zero >>> 1)) ||| (u.one &&& (u.one >>> 1)) ||| (u.two &&& (u.two >>> 1))

private def sortedMask (m : ℕ) (u : PackedRow) : Bool :=
  ((((u.one &&& (u.zero >>> 1)) ||| (u.two &&& ((u.zero ||| u.one) >>> 1))) &&& m) == 0)

private theorem sameNext_bit (u : PhaseRow) (j : Fin 14) :
    (sameNext (pack u)).testBit j.val = true ↔ u j.castSucc = u j.succ := by
  have h : ∀ a b : Phase, ((a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) ↔
      a = b := by decide
  simp only [sameNext, pack, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true, or_assoc]
  have hi : 1 + j.val = j.succ.val := Nat.add_comm 1 j.val
  have h₁ : j.val = j.castSucc.val := rfl
  simp only [hi]
  rw [h₁]
  simp only [testBit_packPhase, List.mem_finRange, true_and]
  exact h _ _

private theorem sortedMask_of_sortedAux (u : PhaseRow) (m : ℕ)
    (h : ∀ k, m.testBit k = true → ∃ j : Fin 14, j.val = k ∧
      (u j.castSucc).val ≤ (u j.succ).val) :
    sortedMask m (pack u) = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  simp only [pack, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight]
  by_contra hn
  have he := Bool.eq_true_of_not_eq_false hn
  simp only [Bool.and_eq_true] at he
  obtain ⟨dag,hmask⟩ := he
  obtain ⟨j,rfl,hj⟩ := h k hmask
  have hi : 1 + j.val = j.succ.val := Nat.add_comm 1 j.val
  have h₁ : j.val = j.castSucc.val := rfl
  rw [hi,h₁] at dag
  simp only [Bool.and_eq_true, Bool.or_eq_true, testBit_packPhase, List.mem_finRange, true_and] at dag
  have contra : ∀ a b : Phase,
      ((a = 1 ∧ b = 0) ∨ (a = 2 ∧ (b = 0 ∨ b = 1))) → ¬ a.val ≤ b.val := by decide
  exact contra _ _ dag hj

private theorem sortedMask_of_sorted (t : Fin 5) (u : PhaseRow)
    (h : sortedWithin (sameCell t) u) : sortedMask (cellMask t) (pack u) = true := by
  apply sortedMask_of_sortedAux
  intro k hk
  obtain ⟨j,_,hj,hn,hc⟩ := (adjacentMask_bit _ _ _).mp hk
  exact ⟨j,hj,h _ _ (fun e => hn (congrArg Fin.val e)) (by exact Nat.lt_succ_self _) hc⟩

private theorem sortedMask_of_sorted_refined (t : Fin 5) (u v : PhaseRow)
    (h : sortedWithin (fun j => ((sameCell t j),u j)) v) :
    sortedMask (cellMask t &&& sameNext (pack u)) (pack v) = true := by
  apply sortedMask_of_sortedAux
  intro k hk
  rw [Nat.testBit_and, Bool.and_eq_true] at hk
  obtain ⟨j,_,rfl,hn,hc⟩ := (adjacentMask_bit _ _ _).mp hk.1
  have hu := (sameNext_bit u j).mp hk.2
  exact ⟨j,rfl,h _ _ (fun e => hn (congrArg Fin.val e)) (by exact Nat.lt_succ_self _) (Prod.ext hc hu)⟩

private theorem pack_injective : Function.Injective pack := by
  intro u v h
  funext j
  have h0 : (u j = 0) ↔ v j = 0 := by
    have he := Bool.eq_iff_iff.mp (congrArg (fun w => w.zero.testBit j.val) h)
    simpa [pack, testBit_packPhase] using he
  have h1 : (u j = 1) ↔ v j = 1 := by
    have he := Bool.eq_iff_iff.mp (congrArg (fun w => w.one.testBit j.val) h)
    simpa [pack, testBit_packPhase] using he
  have hc : ∀ a b : Phase, ((a = 0) ↔ b = 0) → ((a = 1) ↔ b = 1) → a = b := by decide
  exact hc _ _ h0 h1

private def nonfirstColumns : List (Fin 15) := (List.finRange 15).filter (· != 0)

private def remainingColumns (zeros : List (Fin 15)) : List (Fin 15) :=
  nonfirstColumns.filter fun j => !(zeros.contains j)

private def rowOfSlots (zeros ones : List (Fin 15)) : PhaseRow :=
  fun j => if j = 0 ∨ j ∈ zeros then 0 else if j ∈ ones then 1 else 2

/-- All dephased rows orthogonal to the zero row. Choose the other four
zero coordinates and then the five coordinates with phase one. -/
def balancedRows : List PhaseRow :=
  (nonfirstColumns.sublistsLen 4).flatMap fun zeros =>
    ((remainingColumns zeros).sublistsLen 5).map (rowOfSlots zeros)

private theorem mem_balancedRows {u : PhaseRow} (hu0 : u 0 = 0) (hu : OrthogonalRows u 0) :
    u ∈ balancedRows := by
  have hcount : ∀ a, count u a = 5 := by
    simpa using (orthogonalRows_iff_count u 0).mp hu
  let zeros := nonfirstColumns.filter fun j => u j == 0
  have hzmem (j : Fin 15) : j ∈ zeros ↔ j ≠ 0 ∧ u j = 0 := by
    simp [zeros, nonfirstColumns, and_comm]
  have hzlen : zeros.length = 4 := by
    have he : zeros.toFinset = (univ.filter fun j => u j = 0).erase 0 := by
      ext j
      simp [hzmem]
    have hnd : zeros.Nodup := ((List.nodup_finRange _).filter _).filter _
    have hm : (0 : Fin 15) ∈ univ.filter (fun j => u j = 0) :=
      mem_filter.mpr ⟨mem_univ _, hu0⟩
    rw [← List.toFinset_card_of_nodup hnd, he, card_erase_of_mem hm]
    change count u 0 - 1 = 4
    rw [hcount]
  let ones := (remainingColumns zeros).filter fun j => u j == 1
  have honemem (j : Fin 15) : j ∈ ones ↔ u j = 1 := by
    simp only [ones, remainingColumns, nonfirstColumns, List.mem_filter, List.mem_finRange,
      true_and, bne_iff_ne, List.contains_eq_mem, hzmem, beq_iff_eq]
    constructor
    · exact And.right
    · intro h
      have hj : j ≠ 0 := by
        rintro rfl
        rw [hu0] at h
        exact (by decide : (0 : Phase) ≠ 1) h
      simp [h, hj]
  have holen : ones.length = 5 := by
    have he : ones.toFinset = (univ.filter fun j => u j = 1) := by
      ext j
      simp [honemem]
    have hnd : ones.Nodup := (((List.nodup_finRange _).filter _).filter _).filter _
    rw [← List.toFinset_card_of_nodup hnd, he]
    exact hcount 1
  apply List.mem_flatMap.mpr
  refine ⟨zeros, List.mem_sublistsLen.mpr ⟨List.filter_sublist, hzlen⟩, ?_⟩
  apply List.mem_map.mpr
  refine ⟨ones, List.mem_sublistsLen.mpr ⟨List.filter_sublist, holen⟩, ?_⟩
  funext j
  by_cases hj : j = 0
  · subst j
    simp [rowOfSlots, hu0]
  · simp only [rowOfSlots, hj, false_or, hzmem, ne_eq, not_false_eq_true, true_and, honemem]
    have he : ∀ a : Phase, (if a = 0 then 0 else if a = 1 then 1 else 2) = a := by decide
    exact he (u j)

private theorem balancedRows_orthogonal {u : PhaseRow} (hu : u ∈ balancedRows) :
    OrthogonalRows u 0 := by
  obtain ⟨zeros,hz,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨ones,ho,rfl⟩ := List.mem_map.mp hu
  obtain ⟨hzsub,hzlen⟩ := List.mem_sublistsLen.mp hz
  obtain ⟨hosub,holen⟩ := List.mem_sublistsLen.mp ho
  have hz₀ : (0 : Fin 15) ∉ zeros := by
    intro h
    simpa [nonfirstColumns] using hzsub.subset h
  have ho₀ (j : Fin 15) (hj : j ∈ ones) : j ≠ 0 ∧ j ∉ zeros := by
    have h := hosub.subset hj
    simpa [remainingColumns, nonfirstColumns, and_comm, and_left_comm] using h
  have hzN := hzsub.nodup ((List.nodup_finRange 15).filter (· != 0))
  have hoN := hosub.nodup (((List.nodup_finRange 15).filter (· != 0)).filter (fun j => !zeros.contains j))
  let u := rowOfSlots zeros ones
  have h20 : (2 : Phase) ≠ 0 := by decide
  have h21 : (2 : Phase) ≠ 1 := by decide
  have he0 : univ.filter (fun j => u j = 0) = ((0 : Fin 15) :: zeros).toFinset := by
    ext j
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_cons, u, rowOfSlots]
    by_cases h : j = 0 ∨ j ∈ zeros <;> by_cases hj : j ∈ ones <;> simp [h, hj, h20]
  have he1 : univ.filter (fun j => u j = 1) = ones.toFinset := by
    ext j
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, u, rowOfSlots]
    constructor
    · by_cases h : j = 0 ∨ j ∈ zeros <;> by_cases hj : j ∈ ones <;> simp [h, hj, h21]
    · intro hj
      simp [ho₀ j hj, hj]
  have hc0 : count u 0 = 5 := by
    rw [count, he0, List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hz₀,hzN⟩)]
    simp [hzlen]
  have hc1 : count u 1 = 5 := by
    rw [count, he1, List.toFinset_card_of_nodup hoN, holen]
  have hc2 : count u 2 = 5 := by
    have hh := count_three u
    omega
  refine (orthogonalRows_iff_count _ _).mpr ?_
  intro a
  simp only [Pi.zero_apply, sub_zero]
  fin_cases a
  · exact hc0
  · exact hc1
  · exact hc2

private def firstColumnsOf (a : Phase) : List (Fin 15) :=
  nonfirstColumns.filter (fun j => second j == a)

private def slotChoices (s : List (Fin 15)) (nzero none : ℕ) :
    List (List (Fin 15) × List (Fin 15)) :=
  (s.sublistsLen nzero).flatMap fun z =>
    (((s.filter fun j => !z.contains j).sublistsLen none).map fun o => (z,o))

private def phaseSlots (f : Phase → ℕ) (a : Phase) :
    List (List (Fin 15) × List (Fin 15)) :=
  slotChoices (firstColumnsOf a) (f a - (if a = 0 then 1 else 0)) (f (a + 1))

private def compactRowsFor (f : Phase → ℕ) : List PhaseRow :=
  (phaseSlots f 0).flatMap fun p =>
    (phaseSlots f 1).flatMap fun q =>
      (phaseSlots f 2).map fun r =>
        rowOfSlots (p.1 ++ q.1 ++ r.1) (p.2 ++ q.2 ++ r.2)

private def balanceProfiles : List (Phase → ℕ) :=
  (List.range 6).flatMap fun x => (List.range (6 - x)).map fun y => ![x,y,5-x-y]

private theorem mem_balanceProfiles {f : Phase → ℕ} (h : f 0 + f 1 + f 2 = 5) :
    f ∈ balanceProfiles := by
  refine List.mem_flatMap.mpr ⟨f 0,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨f 1,List.mem_range.mpr (by omega),?_⟩
  funext i
  fin_cases i
  · rfl
  · rfl
  · change 5 - f 0 - f 1 = f 2
    omega

private theorem mem_phaseSlots (u : PhaseRow) (f : Phase → ℕ)
    (h0 : u 0 = 0) (hf : ∀ a b, pairCount second u a b = f (a + b)) (a : Phase) :
    ((firstColumnsOf a).filter (fun j => u j == 0),
      (firstColumnsOf a).filter (fun j => u j == 1)) ∈ phaseSlots f a := by
  let s := firstColumnsOf a
  let z := s.filter fun j => u j == 0
  let o := s.filter fun j => u j == 1
  have sN : s.Nodup := (((List.nodup_finRange 15).filter _).filter _)
  have hmem (j : Fin 15) : j ∈ s ↔ j ≠ 0 ∧ second j = a := by
    simp [s, firstColumnsOf, nonfirstColumns, and_comm]
  have fzero : z.length = f a - (if a = 0 then 1 else 0) := by
    have hx : z.toFinset = (univ.filter (fun j => second j = a ∧ u j = 0)).erase 0 := by
      ext j
      simp [z, hmem, and_assoc]
    rw [← List.toFinset_card_of_nodup (sN.filter _), hx]
    by_cases ha : a = 0
    · have hm : (0 : Fin 15) ∈ univ.filter (fun j => second j = a ∧ u j = 0) := by
        simp [show second 0 = 0 from rfl, ha, h0]
      rw [card_erase_of_mem hm, if_pos ha]
      change pairCount second u a 0 - 1 = _
      rw [hf, add_zero]
    · have hn : (0 : Fin 15) ∉ univ.filter (fun j => second j = a ∧ u j = 0) := by
        simp [show second 0 = 0 from rfl, Ne.symm ha]
      rw [erase_eq_of_notMem hn, if_neg ha]
      change pairCount second u a 0 = f a - 0
      simp [hf]
  have fone : o.length = f (a + 1) := by
    have hx : o.toFinset = univ.filter (fun j => second j = a ∧ u j = 1) := by
      ext j
      simp only [o, List.mem_toFinset, List.mem_filter, hmem, beq_iff_eq, mem_filter, mem_univ, true_and]
      constructor
      · exact fun ⟨⟨_,h⟩,h'⟩ => ⟨h,h'⟩
      · rintro ⟨h,h'⟩
        refine ⟨⟨?_,h⟩,h'⟩
        rintro rfl
        rw [h0] at h'
        exact (by decide : (0 : Phase) ≠ 1) h'
    rw [← List.toFinset_card_of_nodup (sN.filter _), hx]
    exact hf a 1
  have ho' : List.Sublist o (s.filter (fun j => !z.contains j)) := by
    have hoEq : o = (s.filter fun j => !z.contains j).filter (fun j => u j == 1) := by
      symm
      rw [List.filter_filter]
      apply List.filter_congr
      intro j hj
      have hne : u j = 1 → u j ≠ 0 := by
        intro he
        rw [he]
        decide
      have hz : j ∈ z ↔ u j = 0 := by simp [z,hj]
      apply Bool.eq_iff_iff.mpr
      simpa [hz] using hne
    rw [hoEq]
    exact List.filter_sublist
  apply List.mem_flatMap.mpr
  refine ⟨z, List.mem_sublistsLen.mpr ⟨List.filter_sublist, fzero⟩,?_⟩
  exact List.mem_map.mpr ⟨o, List.mem_sublistsLen.mpr ⟨ho',fone⟩,rfl⟩

private theorem mem_compactRowsFor {u : PhaseRow} (h0 : u 0 = 0)
    (f : Phase → ℕ) (hf : ∀ a b, pairCount second u a b = f (a + b)) :
    u ∈ compactRowsFor f := by
  let z (a : Phase) := (firstColumnsOf a).filter (fun j => u j == 0)
  let o (a : Phase) := (firstColumnsOf a).filter (fun j => u j == 1)
  apply List.mem_flatMap.mpr
  refine ⟨(z 0,o 0),mem_phaseSlots u f h0 hf 0,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(z 1,o 1),mem_phaseSlots u f h0 hf 1,?_⟩
  apply List.mem_map.mpr
  refine ⟨(z 2,o 2),mem_phaseSlots u f h0 hf 2,?_⟩
  funext j
  by_cases hj : j = 0
  · simp [rowOfSlots, hj, h0]
  have allPhases : ∀ a : Phase, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have ne02 : (0 : Phase) ≠ 2 := by decide
  have ne12 : (1 : Phase) ≠ 2 := by decide
  have ne20 : (2 : Phase) ≠ 0 := by decide
  have ne21 : (2 : Phase) ≠ 1 := by decide
  have zmem : j ∈ z 0 ++ z 1 ++ z 2 ↔ u j = 0 := by
    rcases allPhases (second j) with he | he | he <;>
      simp [z, firstColumnsOf, nonfirstColumns, he, hj, ne02, ne12, ne20, ne21]
  have omem : j ∈ o 0 ++ o 1 ++ o 2 ↔ u j = 1 := by
    rcases allPhases (second j) with he | he | he <;>
      simp [o, firstColumnsOf, nonfirstColumns, he, hj, ne02, ne12, ne20, ne21]
  simp only [rowOfSlots, hj, false_or, zmem, omem]
  have he : ∀ x : Phase, (if x = 0 then 0 else if x = 1 then 1 else 2) = x := by decide
  exact he (u j)

private def slotsMask (s : List (Fin 15)) : ℕ := packPhase 0 0 s

private def assembleSlots (z o : ℕ) : PackedRow :=
  let noZero := 32767 ^^^ z
  ⟨z, noZero &&& o, noZero &&& (32767 ^^^ o)⟩

private theorem slotsMask_append (p q : List (Fin 15)) :
    slotsMask (p ++ q) = slotsMask p ||| slotsMask q := by
  induction p with
  | nil => simp [slotsMask, packPhase]
  | cons i p ih =>
    simpa [slotsMask, packPhase, Nat.or_assoc] using congrArg (fun m => 2 ^ i.val ||| m) ih

private theorem assembleSlots_eq (z o : List (Fin 15)) :
    assembleSlots (slotsMask (0 :: z)) (slotsMask o) = pack (rowOfSlots z o) := by
  have ne10 : (1 : Phase) ≠ 0 := by decide
  have ne20 : (2 : Phase) ≠ 0 := by decide
  have ne01 : (0 : Phase) ≠ 1 := by decide
  have ne21 : (2 : Phase) ≠ 1 := by decide
  have ne02 : (0 : Phase) ≠ 2 := by decide
  have ne12 : (1 : Phase) ≠ 2 := by decide
  apply PackedRow.ext
  all_goals
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases h : k < 15
    · let j : Fin 15 := ⟨k,h⟩
      have hm : (32767 : ℕ).testBit j.val = true := by
        rw [show (32767 : ℕ) = 2^15-1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true h
      rw [show k = j.val from rfl]
      have hzbit : (slotsMask (0 :: z)).testBit j.val = decide (j = 0 ∨ j ∈ z) := by
        apply Bool.eq_iff_iff.mpr
        simp [slotsMask, testBit_packPhase, List.mem_cons]
      have hobit : (slotsMask o).testBit j.val = decide (j ∈ o) := by
        apply Bool.eq_iff_iff.mpr
        simp [slotsMask, testBit_packPhase]
      simp only [assembleSlots, pack, Nat.testBit_and, Nat.testBit_xor, hm, hzbit, hobit]
      apply Bool.eq_iff_iff.mpr
      by_cases hz : j = 0 ∨ j ∈ z <;> by_cases ho : j ∈ o <;>
        simp [testBit_packPhase, rowOfSlots, *]
    · have hk : 15 ≤ k := by omega
      have hm : (32767 : ℕ).testBit k = false := by
        rw [show (32767 : ℕ) = 2^15-1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false h
      simp [assembleSlots, slotsMask, pack, Nat.testBit_and, Nat.testBit_xor, hm,
        testBit_packPhase_ge _ _ _ _ hk]

private def maskSlots (f : Phase → ℕ) (a : Phase) : List (ℕ × ℕ) :=
  (phaseSlots f a).map fun p => (slotsMask p.1, slotsMask p.2)

private def packedRowsFor (f : Phase → ℕ) : List PackedRow :=
  let s := maskSlots f 1
  let t := maskSlots f 2
  (maskSlots f 0).flatMap fun p =>
    s.flatMap fun q =>
      t.map fun r => assembleSlots (1 ||| p.1 ||| q.1 ||| r.1) (p.2 ||| q.2 ||| r.2)

private theorem mem_packedRowsFor {f : Phase → ℕ} {u : PhaseRow} (h : u ∈ compactRowsFor f) :
    pack u ∈ packedRowsFor f := by
  obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp hs
  obtain ⟨r,hr,hrow⟩ := List.mem_map.mp hr
  rw [← hrow, ← assembleSlots_eq]
  apply List.mem_flatMap.mpr
  refine ⟨(slotsMask p.1, slotsMask p.2), List.mem_map_of_mem hp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(slotsMask q.1, slotsMask q.2), List.mem_map_of_mem hq,?_⟩
  apply List.mem_map.mpr
  refine ⟨(slotsMask r.1, slotsMask r.2), List.mem_map_of_mem hr,?_⟩
  have hhead (l) : slotsMask (0 :: l) = 1 ||| slotsMask l := rfl
  simp [hhead, slotsMask_append, Nat.or_assoc]

private def compactCandidates (t : Fin 5) : List PackedRow :=
  let b := pack (third t)
  (balanceProfiles.flatMap packedRowsFor).filter (fun r => packedAdj r b)

private theorem mem_compactCandidates {u : PhaseRow} {t : Fin 5}
    (h0 : u 0 = 0) (hzero : OrthogonalRows u 0)
    (hsecond : OrthogonalRows u second) (hthird : OrthogonalRows u (third t)) :
    pack u ∈ compactCandidates t := by
  have hbal := (orthogonalRows_iff_count u 0).mp hzero
  let f := pairCount second u 0
  have hs : ∀ a, count second a = 5 := by
    unfold count
    decide +kernel
  have hsum : f 0 + f 1 + f 2 = 5 :=
    (Fin.sum_univ_three f).symm.trans ((sum_pairCount _ _ _).trans (hs 0))
  have hf := balanced_pairCount second u hs (by simpa using hbal) (orthogonalRows_symm hsecond)
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr
    ⟨f,mem_balanceProfiles hsum,mem_packedRowsFor (mem_compactRowsFor h0 f hf)⟩,
    (packedAdj_iff _ _).mpr hthird⟩

/-- Common orthogonal neighbors of the three normalized rows. -/
def candidates (t : Fin 5) : List PhaseRow :=
  balancedRows.filter fun row => orthogonalityTest row second && orthogonalityTest row (third t)

/-- Every dephased common orthogonal neighbor occurs in the candidate list. -/
theorem mem_candidates {t : Fin 5} {u : PhaseRow} (h0 : u 0 = 0)
    (hzero : OrthogonalRows u 0) (hsecond : OrthogonalRows u second)
    (hthird : OrthogonalRows u (third t)) : u ∈ candidates t := by
  apply List.mem_filter.mpr
  exact ⟨mem_balancedRows h0 hzero, by simp [orthogonalityTest_correct, hsecond, hthird]⟩

/-- The finite obligation for each of the five triple types from the paper. -/
def ExcludesSeven (t : Fin 5) : Prop :=
  ∀ X : Fin 7 → PhaseRow, (∀ i, X i ∈ candidates t) →
    Pairwise (fun i j => OrthogonalRows (X i) (X j)) → False

/-- Exact search for a seven-clique in a normalized candidate list. -/
def candidateCheck (t : Fin 5) : Bool :=
  CliqueSearch.noClique packedAdj 7 ((candidates t).map pack)

/-- The clique checker implies the finite mathematical exclusion for its type. -/
theorem excludesSeven_of_candidateCheck {t : Fin 5} (h : candidateCheck t = true) :
    ExcludesSeven t := by
  intro X hmem horth
  have hi : Function.Injective X := by
    intro i j he
    by_contra hne
    have hh : OrthogonalRows (X i) (X j) := horth hne
    rw [he] at hh
    exact not_orthogonalRows_self _ hh
  let e : Fin 7 ↪ PackedRow := ⟨pack ∘ X, pack_injective.comp hi⟩
  let s := univ.map e
  apply CliqueSearch.noClique_sound packedAdj packedAdj_symm 7 _ h s (by simp [s])
  · intro row hrow
    obtain ⟨i,_,rfl⟩ := mem_map.mp hrow
    exact List.mem_map.mpr ⟨X i,hmem i,rfl⟩
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    exact (packedAdj_iff _ _).mpr (horth (fun e => hne (congrArg (pack ∘ X) e)))

/-- Exact triple norm of the five three-row normal forms. -/
def normalTripleNorm (t : Fin 5) : ℤ := ![225,117,63,36,9] t

private def normalTripleScore (t : Fin 5) : ℕ := ![225,153,117,99,81] t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem tripleNorm_normal (t : Fin 5) : tripleNorm 0 second (third t) = normalTripleNorm t := by
  fin_cases t <;> decide +kernel

private theorem tripleScore_eq' (t : Fin 5) :
    2 * normalTripleNorm t + 225 = 3 * (normalTripleScore t : ℤ) := by
  fin_cases t <;> decide

private def tripleTest (t : Fin 5) (x y z : PackedRow) : Bool :=
  decide (packedScore (packedAdd x (packedAdd y z)) ≤ normalTripleScore t)

private theorem tripleTest_pack (u v w : PhaseRow) (t : Fin 5) :
    tripleTest t (pack u) (pack v) (pack w) = true ↔ tripleNorm u v w ≤ normalTripleNorm t := by
  simp only [tripleTest, packedAdd_pack, decide_eq_true_eq, ← add_assoc]
  have h₁ := tripleNorm_eq_score u v w
  have h₂ := tripleScore_eq' t
  omega

private theorem packedAdd_comm (x y : PackedRow) : packedAdd x y = packedAdd y x := by
  apply PackedRow.ext <;> apply Nat.eq_of_testBit_eq <;> intro j <;>
    simp only [packedAdd, Nat.testBit_or, Nat.testBit_and] <;> ac_rfl

private def selectedCandidates (t : Fin 5) : List PackedRow :=
  let a := pack (0 : PhaseRow)
  let b := pack second
  let c := pack (third t)
  (compactCandidates t).filter fun w => tripleTest t a b w && tripleTest t a c w &&
    tripleTest t b c w

private def permittedEdge (t : Fin 5) (u v : PackedRow) : Bool :=
  packedAdj u v &&
    tripleTest t (pack (0 : PhaseRow)) u v &&
    tripleTest t (pack second) u v &&
    tripleTest t (pack (third t)) u v

private theorem permittedEdge_symm (t : Fin 5) {u v : PackedRow} (h : permittedEdge t u v = true) :
    permittedEdge t v u = true := by
  unfold permittedEdge tripleTest at *
  simp only [Bool.and_eq_true] at h ⊢
  rw [packedAdd_comm v u]
  exact ⟨⟨⟨packedAdj_symm h.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩

private def finishCheck (t : Fin 5) (l : List PackedRow) : Bool :=
  l.length < 5 || CliqueSearch.noClique (permittedEdge t) 5 l

private def secondCheck (t : Fin 5) (first : PackedRow) (l : List PackedRow) : Bool :=
  let m := cellMask t &&& sameNext first
  (l.filter (sortedMask m)).all fun secondRow => finishCheck t (l.filter (permittedEdge t secondRow))

/-- Check the normalized candidates after excluding larger triple norms.
The first two choices use stabilizer orbits of the fixed columns. -/
def reducedCaseCheck (t : Fin 5) : Bool :=
  let l := selectedCandidates t
  (l.filter (sortedMask (cellMask t))).all fun u =>
    secondCheck t u (l.filter (permittedEdge t u))

private structure Suffix (t : Fin 5) (X : Fin 7 → PhaseRow) : Prop where
  dephase : ∀ i, X i 0 = 0
  orthZero : ∀ i, OrthogonalRows (X i) 0
  orthSecond : ∀ i, OrthogonalRows (X i) second
  orthThird : ∀ i, OrthogonalRows (X i) (third t)
  orthPair : Pairwise fun i j => OrthogonalRows (X i) (X j)
  bound01 : ∀ i, tripleNorm 0 second (X i) ≤ normalTripleNorm t
  bound02 : ∀ i, tripleNorm 0 (third t) (X i) ≤ normalTripleNorm t
  bound12 : ∀ i, tripleNorm second (third t) (X i) ≤ normalTripleNorm t
  bound0Pair : Pairwise fun i j => tripleNorm 0 (X i) (X j) ≤ normalTripleNorm t
  bound1Pair : Pairwise fun i j => tripleNorm second (X i) (X j) ≤ normalTripleNorm t
  bound2Pair : Pairwise fun i j => tripleNorm (third t) (X i) (X j) ≤ normalTripleNorm t

private theorem suffix_perm {t : Fin 5} {X : Fin 7 → PhaseRow} (hX : Suffix t X)
    (p : Equiv.Perm (Fin 15)) (hp : p 0 = 0) (hcell : ∀ j, sameCell t (p j) = sameCell t j) :
    Suffix t (fun i => X i ∘ p) := by
  have h₁ : second ∘ p = second := funext (fun j => congrArg Prod.fst (hcell j))
  have h₂ : third t ∘ p = third t := funext (fun j => congrArg Prod.snd (hcell j))
  have ho₀ : (0 : PhaseRow) ∘ p = 0 := rfl
  have orth (u v : PhaseRow) (h : OrthogonalRows u v) : OrthogonalRows (u ∘ p) (v ∘ p) := by
    change OrthogonalRows (fun j => u (p j)) (fun j => v (p j))
    simpa only [Bool.false_eq_true, if_false, Pi.zero_apply, sub_zero, add_zero, Function.comp_apply]
      using orthogonalRows_affine u v 0 0 0 false p h
  have norm (u v w : PhaseRow) : tripleNorm (u ∘ p) (v ∘ p) (w ∘ p) = tripleNorm u v w := by
    change tripleNorm (fun j => u (p j)) (fun j => v (p j)) (fun j => w (p j)) = _
    simpa only [Bool.false_eq_true, if_false, Pi.zero_apply, sub_zero, add_zero, Function.comp_apply]
      using tripleNorm_affine u v w 0 0 0 0 false p
  refine ⟨fun i => by simp [Function.comp_apply,hp,hX.dephase],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simpa only [ho₀] using orth _ _ (hX.orthZero i)
  · intro i
    simpa only [h₁] using orth _ _ (hX.orthSecond i)
  · intro i
    simpa only [h₂] using orth _ _ (hX.orthThird i)
  · intro i j hij
    exact orth _ _ (hX.orthPair hij)
  · intro i
    rw [← ho₀, ← h₁, norm]
    exact hX.bound01 i
  · intro i
    rw [← ho₀, ← h₂, norm]
    exact hX.bound02 i
  · intro i
    rw [← h₁, ← h₂, norm]
    exact hX.bound12 i
  · intro i j hij
    rw [← ho₀, norm]
    exact hX.bound0Pair hij
  · intro i j hij
    rw [← h₁, norm]
    exact hX.bound1Pair hij
  · intro i j hij
    rw [← h₂, norm]
    exact hX.bound2Pair hij

private theorem suffix_selected {t : Fin 5} {X : Fin 7 → PhaseRow} (h : Suffix t X) (i : Fin 7) :
    pack (X i) ∈ selectedCandidates t := by
  apply List.mem_filter.mpr
  refine ⟨mem_compactCandidates (h.dephase i) (h.orthZero i) (h.orthSecond i) (h.orthThird i),?_⟩
  simp only [Bool.and_eq_true, tripleTest_pack, h.bound01 i, h.bound02 i, h.bound12 i, and_self]

private theorem suffix_edge {t : Fin 5} {X : Fin 7 → PhaseRow} (h : Suffix t X) {i j : Fin 7}
    (hn : i ≠ j) : permittedEdge t (pack (X i)) (pack (X j)) = true := by
  simp only [permittedEdge, Bool.and_eq_true, packedAdj_iff, tripleTest_pack, h.orthPair hn,
    h.bound0Pair hn, h.bound1Pair hn, h.bound2Pair hn, and_self]

private theorem reducedCaseCheck_sound {t : Fin 5} (h : reducedCaseCheck t = true)
    (X : Fin 7 → PhaseRow) (hX : Suffix t X) : False := by
  obtain ⟨p,hp,hpc,hsort⟩ := exists_sortedWithin (sameCell t) (X 0)
  let Y : Fin 7 → PhaseRow := fun i => X i ∘ p
  have hY : Suffix t Y := suffix_perm hX p hp hpc
  obtain ⟨q,hq,hqc,hsortQ⟩ := exists_sortedWithin (fun j => (sameCell t j, Y 0 j)) (Y 1)
  let Z : Fin 7 → PhaseRow := fun i => Y i ∘ q
  have hZ : Suffix t Z := suffix_perm hY q hq (fun j => congrArg Prod.fst (hqc j))
  have hz₀ : Z 0 = Y 0 := funext fun j => congrArg Prod.snd (hqc j)
  have hzsort : sortedMask (cellMask t) (pack (Z 0)) = true := by
    rw [hz₀]
    exact sortedMask_of_sorted t _ hsort
  have hzsortQ : sortedMask (cellMask t &&& sameNext (pack (Z 0))) (pack (Z 1)) = true := by
    rw [hz₀]
    exact sortedMask_of_sorted_refined t _ _ hsortQ
  let after₀ := (selectedCandidates t).filter (permittedEdge t (pack (Z 0)))
  have h₁ := List.all_eq_true.mp h _ (List.mem_filter.mpr ⟨suffix_selected hZ 0,hzsort⟩)
  have h₁m : pack (Z 1) ∈ after₀ := List.mem_filter.mpr
    ⟨suffix_selected hZ 1,suffix_edge hZ (by decide : (0 : Fin 7) ≠ 1)⟩
  have h₂ := List.all_eq_true.mp h₁ _ (List.mem_filter.mpr ⟨h₁m,hzsortQ⟩)
  let after₁ := after₀.filter (permittedEdge t (pack (Z 1)))
  have hZinj : Function.Injective Z := by
    intro i j he
    by_contra hn
    have hh := hZ.orthPair hn
    change OrthogonalRows (Z i) (Z j) at hh
    rw [he] at hh
    exact not_orthogonalRows_self _ hh
  let f : Fin 5 ↪ PackedRow :=
    ⟨fun i => pack (Z (i.addNat 2)), fun i j he => Fin.ext
      (Nat.add_right_cancel (congrArg Fin.val (hZinj (pack_injective he))))⟩
  let s := univ.map f
  have hsc : s.card = 5 := by simp [s]
  have hsub (x) (hx : x ∈ s) : x ∈ after₁ := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    have hn₀ : (0 : Fin 7) ≠ i.addNat 2 := by
      intro e
      have he : 0 = i.val + 2 := congrArg Fin.val e
      omega
    have hn₁ : (1 : Fin 7) ≠ i.addNat 2 := by
      intro e
      have he : 1 = i.val + 2 := congrArg Fin.val e
      omega
    exact List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨suffix_selected hZ _,suffix_edge hZ hn₀⟩,suffix_edge hZ hn₁⟩
  change finishCheck t after₁ = true at h₂
  simp only [finishCheck, Bool.or_eq_true, decide_eq_true_eq] at h₂
  rcases h₂ with hshort | hsearch
  · have hle := card_le_card (fun x hx => List.mem_toFinset.mpr (hsub x hx) :
      s ⊆ after₁.toFinset)
    have hlen := List.toFinset_card_le after₁
    omega
  · apply CliqueSearch.noClique_sound (permittedEdge t) (permittedEdge_symm t) 5 _ hsearch s hsc hsub
    intro u hu v hv hn
    obtain ⟨i,_,rfl⟩ := mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    exact suffix_edge hZ (fun he => hn (congrArg (fun k => pack (Z k)) he))

private theorem third_zero_neg : ∀ j, third 0 j = -second j := by decide

private theorem second_balanced : ∀ a, count second a = 5 := by
  unfold count
  decide +kernel

private theorem third_zero_balanced : ∀ a, count (third 0) a = 5 := by
  unfold count
  decide +kernel

private theorem pairCount_third_zero (u : PhaseRow) (a b : Phase) :
    pairCount (third 0) u a b = pairCount second u (-a) b := by
  unfold pairCount
  congr 1
  ext j
  simp [third_zero_neg, neg_eq_iff_eq_neg]

/-- The pattern `(5,0,0)` has no common orthogonal neighbor. The two
contingency tables force all three entries in the first row to coincide. -/
theorem no_common_neighbor_zero (u : PhaseRow) (h0 : OrthogonalRows u 0)
    (h1 : OrthogonalRows u second) (h2 : OrthogonalRows u (third 0)) : False := by
  have hu : ∀ a, count u a = 5 := by
    simpa using (orthogonalRows_iff_count u 0).mp h0
  have hpos := balanced_pairCount second u second_balanced hu (orthogonalRows_symm h1)
  have hneg := balanced_pairCount (third 0) u third_zero_balanced hu (orthogonalRows_symm h2)
  simp only [pairCount_third_zero, neg_zero] at hneg
  have hp₀ := hpos 2 0
  have hp₁ := hpos 2 1
  have hn₀ := hneg 1 0
  have hn₁ := hneg 1 1
  change pairCount second u 2 0 = pairCount second u 0 2 at hp₀
  change pairCount second u 2 1 = pairCount second u 0 0 at hp₁
  change pairCount second u 2 0 = pairCount second u 0 1 at hn₀
  change pairCount second u 2 1 = pairCount second u 0 2 at hn₁
  have he := (Fin.sum_univ_three (fun b : Phase => pairCount second u 0 b)).symm.trans
    ((sum_pairCount second u 0).trans (second_balanced 0))
  omega

theorem excludesSeven_zero : ExcludesSeven 0 := by
  intro X hX _
  have h : X 0 ∈ candidates 0 := hX 0
  obtain ⟨hb,ho⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, orthogonalityTest_correct] at ho
  exact no_common_neighbor_zero (X 0) (balancedRows_orthogonal hb) ho.1 ho.2

private theorem perm_first_three {a b c : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : Equiv.Perm (Fin 10), p 0 = a ∧ p 1 = b ∧ p 2 = c := by
  let f : Fin 3 → Fin 10 := Fin.castLE (by decide)
  let g : Fin 3 → Fin 10 := ![a,b,c]
  have hf : Function.Injective f := Fin.castLE_injective _
  have hg : Function.Injective g := by
    intro i j he
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (hab he).elim | exact (hab he.symm).elim |
      exact (hac he).elim | exact (hac he.symm).elim | exact (hbc he).elim | exact (hbc he.symm).elim
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨p,hp 0,hp 1,hp 2⟩

set_option maxHeartbeats 1000000 in
/-- Four reduced finite checks suffice for the entire capacity theorem.
In any extension to ten rows, choose a three-row subfamily with maximum
triple norm so every concurrent triple obeys the cutoff for its case. -/
theorem no_orthogonal_ten_of_reducedCaseCheck
    (hcert : ∀ t : Fin 5, t ≠ 0 → reducedCaseCheck t = true)
    (H : Fin 10 → PhaseRow) (hH : Pairwise fun i j => OrthogonalRows (H i) (H j)) : False := by
  let D : Finset (Fin 10 × Fin 10 × Fin 10) :=
    univ.filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
  let score (p : Fin 10 × Fin 10 × Fin 10) := tripleNorm (H p.1) (H p.2.1) (H p.2.2)
  have hD : D.Nonempty := ⟨(0,1,2),mem_filter.mpr ⟨mem_univ _,by decide⟩⟩
  obtain ⟨⟨a,b,c⟩,habc,hmax⟩ := D.exists_max_image score hD
  obtain ⟨hab,hac,hbc⟩ := (mem_filter.mp habc).2
  obtain ⟨p,hpa,hpb,hpc⟩ := perm_first_three hab hac hbc
  obtain ⟨t,K,hK,h0,h1,h2,hdephase,hinv⟩ :=
    normalize_three_with_invariance (m := 7) (H ∘ p) (fun _ _ e => hH (p.injective.ne e))
  have habcNorm : score (a,b,c) = normalTripleNorm t := by
    rw [← tripleNorm_normal t, ← h0, ← h1, ← h2, hinv]
    simp only [score, Function.comp_apply, hpa, hpb, hpc]
  have hnorm (i j k : Fin 10) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      tripleNorm (K i) (K j) (K k) ≤ normalTripleNorm t := by
    rw [hinv, ← habcNorm]
    exact hmax (p i,p j,p k)
      (mem_filter.mpr ⟨mem_univ _,p.injective.ne hij,p.injective.ne hik,p.injective.ne hjk⟩)
  let X (i : Fin 7) := K (i.addNat 3)
  have hne (i : Fin 7) (k : Fin 10) (hk : k.val < 3) : i.addNat 3 ≠ k := by
    intro e
    have he : i.val + 3 = k.val := congrArg Fin.val e
    omega
  have hne' (i j : Fin 7) (h : i ≠ j) : i.addNat 3 ≠ j.addNat 3 :=
    fun e => h (Fin.ext (Nat.add_right_cancel (congrArg Fin.val e)))
  have h01 : (0 : Fin 10) ≠ 1 := by decide
  have h02 : (0 : Fin 10) ≠ 2 := by decide
  have h12 : (1 : Fin 10) ≠ 2 := by decide
  have hz (i : Fin 7) : OrthogonalRows (X i) 0 := by
    rw [← h0]
    exact hK (hne i 0 (by decide))
  have ho (i : Fin 7) : OrthogonalRows (X i) second := by
    rw [← h1]
    exact hK (hne i 1 (by decide))
  have ht (i : Fin 7) : OrthogonalRows (X i) (third t) := by
    rw [← h2]
    exact hK (hne i 2 (by decide))
  by_cases hx : t = 0
  · subst t
    exact no_common_neighbor_zero (X 0) (hz 0) (ho 0) (ht 0)
  apply reducedCaseCheck_sound (hcert t hx) X
  refine ⟨hdephase,hz,ho,ht,(fun _ _ h => hK (hne' _ _ h)),?_,?_,?_,?_,?_,?_⟩
  · intro i
    simpa only [h0,h1] using hnorm 0 1 (i.addNat 3) h01 (hne i 0 (by decide)).symm
      (hne i 1 (by decide)).symm
  · intro i
    simpa only [h0,h2] using hnorm 0 2 (i.addNat 3) h02 (hne i 0 (by decide)).symm
      (hne i 2 (by decide)).symm
  · intro i
    simpa only [h1,h2] using hnorm 1 2 (i.addNat 3) h12 (hne i 1 (by decide)).symm
      (hne i 2 (by decide)).symm
  · intro i j hij
    simpa only [h0] using hnorm 0 (i.addNat 3) (j.addNat 3) (hne i 0 (by decide)).symm
      (hne j 0 (by decide)).symm (hne' i j hij)
  · intro i j hij
    simpa only [h1] using hnorm 1 (i.addNat 3) (j.addNat 3) (hne i 1 (by decide)).symm
      (hne j 1 (by decide)).symm (hne' i j hij)
  · intro i j hij
    simpa only [h2] using hnorm 2 (i.addNat 3) (j.addNat 3) (hne i 2 (by decide)).symm
      (hne j 2 (by decide)).symm (hne' i j hij)

/-- An exhaustive seven-clique exclusion on each of the five candidate lists
implies the length-fifteen capacity bound for any family of rows. -/
theorem no_orthogonal_ten_of_excludesSeven (hcert : ∀ t, ExcludesSeven t)
    (H : Fin 10 → PhaseRow) (hH : Pairwise fun i j => OrthogonalRows (H i) (H j)) : False := by
  obtain ⟨t,K,hK,h0,h1,h2,hdephase⟩ := normalize_three (m := 7) H hH
  let X (i : Fin 7) := K (i.addNat 3)
  have hne (i : Fin 7) (k : Fin 10) (hk : k.val < 3) : i.addNat 3 ≠ k := by
    intro e
    have he : i.val + 3 = k.val := congrArg Fin.val e
    omega
  have hX (i : Fin 7) : X i ∈ candidates t := by
    apply mem_candidates (hdephase i)
    · rw [← h0]
      exact hK (hne i 0 (by decide))
    · rw [← h1]
      exact hK (hne i 1 (by decide))
    · rw [← h2]
      exact hK (hne i 2 (by decide))
  apply hcert t X hX
  exact fun _ _ h => hK (fun he => h (Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))))

end OrthogonalCapacity

/-- The length-fifteen orthogonal row bound, reduced to the five finite
seven-clique exclusions. It applies to any subset of rows of a square matrix. -/
theorem orthogonal_rows_card_le_nine_of_excludesSeven
    (hcert : ∀ t, OrthogonalCapacity.ExcludesSeven t)
    (H : Exponents 15) (s : Finset (Fin 15))
    (horth : (s : Set (Fin 15)).Pairwise (fun i j => rowGram H i j = 0)) : s.card ≤ 9 := by
  by_contra! h
  have hc : Fintype.card (Fin 10) ≤ s.card := by simp; omega
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset hc
  apply OrthogonalCapacity.no_orthogonal_ten_of_excludesSeven hcert (fun i j => H (e i) j)
  intro i j hij
  change (∑ k, root (H (e i) k - H (e j) k)) = 0
  rw [← rowGram_apply]
  exact horth (he ⟨i, rfl⟩) (he ⟨j, rfl⟩) (fun h => hij (e.injective h))

namespace OrthogonalCapacity

/-- A checked family of nine pairwise orthogonal rows. -/
def witness : Fin 9 → PhaseRow := ![
  0, second, third 2,
  ![0,1,2,1,2,1,2,0,0,1,0,0,1,2,2],
  ![0,1,1,2,0,0,2,1,2,0,0,1,2,1,2],
  ![0,2,1,1,0,1,0,2,0,2,2,0,2,1,1],
  ![0,0,2,1,1,2,2,1,0,0,1,2,2,0,1],
  ![0,2,0,2,1,1,2,0,2,1,2,1,0,0,1],
  ![0,0,2,2,2,1,1,1,2,2,1,0,0,1,0]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem witness_orthogonal : Pairwise (fun i j => OrthogonalRows (witness i) (witness j)) := by
  change ∀ i j : Fin 9, i ≠ j → (∑ k, root (witness i k - witness j k)) = 0
  decide +kernel

end OrthogonalCapacity
end Det15
