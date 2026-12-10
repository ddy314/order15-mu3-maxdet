import Det15.EqualityCompletion
import Det15.FanoSupport
import Mathlib.Data.List.FinRange

namespace Det15

open Finset

/-- A spanning tree of the complementary incidence graph fixes pair swaps.
Each required block has distinct entries. -/
def fanoOrientationPlaces : Fin 7 → Finset (Fin 7) :=
  ![{0,1,3,6}, {0,4,5}, {3}, {0,2}, {1}, {1}, {0}]

private def orientRowBits (w : Fin 7 → Fin 7 → Bool) : Fin 7 → Bool :=
  ![false, xor (w 1 0) (w 0 0), xor (w 2 3) (w 0 3), xor (w 3 0) (w 0 0),
    xor (w 4 1) (w 0 1), xor (w 5 1) (w 0 1), xor (w 6 0) (w 0 0)]

private def orientColBits (w : Fin 7 → Fin 7 → Bool) : Fin 7 → Bool :=
  ![w 0 0, w 0 1, xor (w 3 2) (orientRowBits w 3), w 0 3,
    xor (w 1 4) (orientRowBits w 1), xor (w 1 5) (orientRowBits w 1), w 0 6]

private theorem orientation_parity (w : Fin 7 → Fin 7 → Bool) (i j : Fin 7)
    (h : j ∈ fanoOrientationPlaces i) : xor (orientRowBits w i) (orientColBits w j) = w i j := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (by decide : ¬ (_ ∈ fanoOrientationPlaces _)) h |>.elim
    | simp [fanoOrientationPlaces, orientRowBits, orientColBits, Bool.xor_comm,
        Bool.xor_left_comm] at *

private theorem ascending_orient (c : Phase × Phase) :
    (orientFriendshipBlock (decide (c.2.val < c.1.val)) c).1.val ≤
      (orientFriendshipBlock (decide (c.2.val < c.1.val)) c).2.val := by
  rcases c with ⟨a,b⟩
  by_cases h : b.val < a.val
  · simpa [orientFriendshipBlock, h] using h.le
  · simpa [orientFriendshipBlock, h] using le_of_not_gt h

private theorem orient_equal (b : Bool) (c : Phase × Phase) :
    (orientFriendshipBlock b c).1 = (orientFriendshipBlock b c).2 ↔ c.1 = c.2 := by
  cases b <;> simp [orientFriendshipBlock, eq_comm]

private theorem blockCount_orient (a : Fin 7 → Phase × Phase) (q : Equiv.Perm (Fin 7))
    (u : Fin 7 → Bool) (e : Phase) :
    blockRowCount (fun j => orientFriendshipBlock (u j) (a (q j))) e = blockRowCount a e := by
  unfold blockRowCount
  conv_rhs =>
    rw [← Equiv.sum_comp q (fun x => (if (a x).1 = e then (1 : ℤ) else 0) + (if (a x).2 = e then 1 else 0))]
  apply sum_congr rfl
  intro j _
  cases hu : u j <;> simp [orientFriendshipBlock, hu, add_comm]

private def cellInner (a b : Phase × Phase) (cross : Bool) : Eisenstein :=
  if cross then root (a.1-b.2) + root (a.2-b.1) else root (a.1-b.1) + root (a.2-b.2)

private theorem cellInner_orient (a b : Phase × Phase) (x y z cross : Bool) :
    cellInner (orientFriendshipBlock (xor x z) a) (orientFriendshipBlock (xor y z) b) cross =
      cellInner a b (xor (xor x y) cross) := by
  cases x <;> cases y <;> cases z <;> cases cross <;>
    simp [cellInner, orientFriendshipBlock, add_comm]

private theorem pairedInner_orient (a b : Fin 7 → Phase × Phase) (q : Equiv.Perm (Fin 7))
    (x y cross : Bool) (z : Fin 7 → Bool) :
    pairedInner (fun j => orientFriendshipBlock (xor x (z j)) (a (q j)))
      (fun j => orientFriendshipBlock (xor y (z j)) (b (q j))) cross =
      pairedInner a b (xor (xor x y) cross) := by
  change (∑ j, cellInner _ _ cross) = ∑ j, cellInner (a j) (b j) (xor (xor x y) cross)
  conv_rhs => rw [← Equiv.sum_comp q (fun j => cellInner (a j) (b j) (xor (xor x y) cross))]
  exact sum_congr rfl (fun j _ => cellInner_orient _ _ _ _ _ _)

/-- The necessary conditions used by the exact search on symmetric paired rows. -/
structure FanoPairedBlocks (B : Fin 7 → Fin 7 → Phase × Phase) : Prop where
  counts : ∀ i, blockRowCount (B i) 0 = 6 ∧ blockRowCount (B i) 1 = 4 ∧ blockRowCount (B i) 2 = 4
  incidence : ∀ i j, (B i j).1 = (B i j).2 ↔ j ∈ fanoLines i
  orientation : ∀ i j, j ∈ fanoOrientationPlaces i → (B i j).1.val ≤ (B i j).2.val
  inner : ∀ i k, i ≠ k → ∀ cross : Bool, pairedInner (B i) (B k) cross = -1

/-- Pair and point relabelings put every friendship factor into the search domain. -/
theorem FriendshipPairedFactor.exists_fano_paired_blocks {H : Exponents 15} (h : FriendshipPairedFactor H) :
    ∃ B : Fin 7 → Fin 7 → Phase × Phase, MonomialEquivalent H (assembleFriendshipBlocks B) ∧
      FanoPairedBlocks B := by
  obtain ⟨p,q,hpq⟩ := fano_lines_normalize (fun i => equalBlocks (friendshipBlock H i))
    h.equal_rows_card h.equal_overlap_eq_one
  let R (i j : Fin 7) := friendshipBlock H (p i) (q j)
  let w (i j : Fin 7) := decide ((R i j).2.val < (R i j).1.val)
  let u := orientRowBits w
  let v := orientColBits w
  let B (i j : Fin 7) := orientFriendshipBlock (xor (u i) (v j)) (R i j)
  refine ⟨B,h.equiv_assembled_blocks p q u v,⟨?_,?_,?_,?_⟩⟩
  · intro i
    simpa only [B,R,blockCount_orient] using h.block_row_counts (p i)
  · intro i j
    change (orientFriendshipBlock _ (R i j)).1 = (orientFriendshipBlock _ (R i j)).2 ↔ _
    rw [orient_equal]
    exact ((mem_equalBlocks (row := friendshipBlock H (p i)) (j := q j)).symm.trans (hpq i j).symm)
  · intro i j hj
    simpa only [B,u,v,orientation_parity w i j hj] using ascending_orient (R i j)
  · intro i k hik cross
    rw [show B i = _ from rfl, show B k = _ from rfl, pairedInner_orient]
    exact h.block_row_inner (p i) (p k) (p.injective.ne hik) _

/-- List representation of a row in the order of the seven point labels. -/
abbrev FanoRow := List (Phase × Phase)

def encodeFanoRow (B : Fin 7 → Phase × Phase) : FanoRow := (List.finRange 7).map B

def decodeFanoRow (r : FanoRow) (j : Fin 7) : Phase × Phase :=
  r[j.val]?.getD (0,0)

@[simp] theorem decode_encodeFanoRow (r : Fin 7 → Phase × Phase) (j : Fin 7) :
    decodeFanoRow (encodeFanoRow r) j = r j := by
  unfold decodeFanoRow encodeFanoRow
  rw [← List.ofFn_eq_map, List.getElem?_ofFn, dif_pos j.isLt]
  rfl

def encodeFanoTable (B : Fin 7 → Fin 7 → Phase × Phase) : List FanoRow :=
  (List.finRange 7).map (encodeFanoRow ∘ B)

def decodeFanoTable (B : List FanoRow) (i j : Fin 7) : Phase × Phase :=
  decodeFanoRow (B[i.val]?.getD []) j

@[simp] theorem decode_encodeFanoTable (B : Fin 7 → Fin 7 → Phase × Phase) (i j : Fin 7) :
    decodeFanoTable (encodeFanoTable B) i j = B i j := by
  unfold decodeFanoTable encodeFanoTable
  rw [← List.ofFn_eq_map, List.getElem?_ofFn, dif_pos i.isLt]
  exact decode_encodeFanoRow _ _

private def phasePairs : List (Phase × Phase) :=
  (List.finRange 3).flatMap (fun a => (List.finRange 3).map (fun b => (a,b)))

private theorem mem_phasePairs (ab : Phase × Phase) : ab ∈ phasePairs := by
  cases ab with
  | mk a b => exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩⟩

private def fanoCells (i j : Fin 7) : List (Phase × Phase) :=
  phasePairs.filter (fun ab => decide ((ab.1 = ab.2 ↔ j ∈ fanoLines i) ∧
    (j ∈ fanoOrientationPlaces i → ab.1.val ≤ ab.2.val)))

private def wordsOfChoices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | choices :: more => choices.flatMap fun x => (wordsOfChoices more).map (x :: ·)

private theorem map_mem_wordsOfChoices {α β : Type} (l : List α) (r : α → β)
    (opts : α → List β) (h : ∀ j ∈ l, r j ∈ opts j) :
    l.map r ∈ wordsOfChoices (l.map opts) := by
  induction l with
  | nil => simp [wordsOfChoices]
  | cons j rest ih =>
    simp only [List.map_cons, wordsOfChoices]
    exact List.mem_flatMap.mpr ⟨r j, h _ (by simp),
      List.mem_map.mpr ⟨rest.map r, ih (fun i hi => h i (by simp [hi])), rfl⟩⟩

/-- Each seven-cell row with the required phase counts. -/
def fanoRowOptions (i : Fin 7) : List FanoRow :=
  (wordsOfChoices ((List.finRange 7).map (fanoCells i))).filter (fun r =>
    let b := decodeFanoRow r
    decide (blockRowCount b 0 = 6 ∧ blockRowCount b 1 = 4 ∧ blockRowCount b 2 = 4))

theorem FanoPairedBlocks.row_mem {B : Fin 7 → Fin 7 → Phase × Phase} (h : FanoPairedBlocks B) (i : Fin 7) :
    encodeFanoRow (B i) ∈ fanoRowOptions i := by
  apply List.mem_filter.mpr
  refine ⟨map_mem_wordsOfChoices _ _ _ (fun j _ => ?_), ?_⟩
  · exact List.mem_filter.mpr ⟨mem_phasePairs _,decide_eq_true ⟨h.incidence i j,h.orientation i j⟩⟩
  · simpa only [decide_eq_true_eq, funext (decode_encodeFanoRow (B i))] using h.counts i

/-- Verify the two required Gram inner products between candidate paired rows. -/
def fanoRowsCompatible (a b : FanoRow) : Bool :=
  decide (pairedInner (decodeFanoRow a) (decodeFanoRow b) false = -1 ∧
    pairedInner (decodeFanoRow a) (decodeFanoRow b) true = -1)

/-- Prefix search with both paired inner-product tests on every extension. -/
def visitFanoRows : List (Fin 7) → List FanoRow → List (List FanoRow)
  | [], prev => [prev]
  | i :: rest, prev =>
    ((fanoRowOptions i).filter (fun r => prev.all (fanoRowsCompatible r))).flatMap fun r =>
      visitFanoRows rest (prev ++ [r])

private theorem visitFanoRows_complete {B : Fin 7 → Fin 7 → Phase × Phase} (h : FanoPairedBlocks B)
    (rest prev : List (Fin 7)) (hn : (prev ++ rest).Nodup) :
    (prev ++ rest).map (encodeFanoRow ∘ B) ∈ visitFanoRows rest (prev.map (encodeFanoRow ∘ B)) := by
  induction rest generalizing prev with
  | nil => simp [visitFanoRows]
  | cons i rest ih =>
    let r := encodeFanoRow (B i)
    apply List.mem_flatMap.mpr
    refine ⟨r,List.mem_filter.mpr ⟨h.row_mem i,?_⟩,?_⟩
    · apply List.all_eq_true.mpr
      intro b hb
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
      have hki : i ≠ k := fun e => (List.nodup_append.mp hn).2.2 k hk i (by simp) e.symm
      exact decide_eq_true (by
        simp only [r, Function.comp_apply, funext (decode_encodeFanoRow (B _))]
        exact ⟨h.inner i k hki false,h.inner i k hki true⟩)
    · have hh := ih (prev ++ [i]) (by simpa [List.append_assoc] using hn)
      simpa [r,List.append_assoc] using hh

def fanoTables : List (List FanoRow) := visitFanoRows (List.finRange 7) []

theorem FanoPairedBlocks.table_mem {B : Fin 7 → Fin 7 → Phase × Phase} (h : FanoPairedBlocks B) :
    encodeFanoTable B ∈ fanoTables := by
  exact visitFanoRows_complete h (List.finRange 7) [] (List.nodup_finRange 7)

end Det15
