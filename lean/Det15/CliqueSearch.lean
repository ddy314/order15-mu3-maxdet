import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

namespace Det15.CliqueSearch

open Finset

variable {α : Type*}

private def independent (adj : α → α → Bool) : List α → List α
  | [] => []
  | v :: tail => v :: independent adj (tail.filter fun w => !(adj v w))
termination_by l => l.length
decreasing_by
  simpa using Nat.lt_succ_of_le (List.length_filter_le (fun w => !(adj v w.val)) tail.attach)

private theorem independent_subset (adj : α → α → Bool) (p : List α) :
    ∀ v ∈ independent adj p, v ∈ p := by
  cases p with
  | nil => simp [independent]
  | cons v tail =>
    intro w hw
    rw [independent, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mp (independent_subset adj _ w hw)).1
termination_by p.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

variable [DecidableEq α]

private theorem independent_sound (adj : α → α → Bool)
    (hsym : ∀ {v w}, adj v w = true → adj w v = true)
    (p : List α) :
    ((independent adj p).toFinset : Set α).Pairwise (fun v w => adj v w = false) := by
  cases p with
  | nil => simp [independent]
  | cons v tail =>
    let q := tail.filter fun w => !(adj v w)
    change ∀ ⦃i⦄, i ∈ (independent adj (v :: tail)).toFinset →
      ∀ ⦃j⦄, j ∈ (independent adj (v :: tail)).toFinset → i ≠ j → adj i j = false
    intro i hi j hj hij
    simp only [independent, List.mem_toFinset, List.mem_cons] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact (hij rfl).elim
    · have hm := List.mem_filter.mp (independent_subset adj q j hj)
      simpa using hm.2
    · have hm := List.mem_filter.mp (independent_subset adj q i hi)
      apply Bool.eq_false_iff.mpr
      intro h
      have hf : adj j i = false := by simpa using hm.2
      exact Bool.false_ne_true (hf.symm.trans (hsym h))
    · exact independent_sound adj hsym q (by simpa using hi) (by simpa using hj) hij
termination_by p.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private def remainder (adj : α → α → Bool) : ℕ → List α → List α
  | 0, p => p
  | k+1, p =>
    let col := independent adj p
    remainder adj k (p.filter fun v => decide (v ∉ col))

private theorem clique_meets_remainder (adj : α → α → Bool)
    (hsym : ∀ {v w}, adj v w = true → adj w v = true) (k : ℕ) (p : List α)
    (s : Finset α) (hcard : k < s.card) (hsub : ∀ v ∈ s, v ∈ p)
    (hclq : (s : Set α).Pairwise fun v w => adj v w = true) :
    ∃ v ∈ s, v ∈ remainder adj k p := by
  induction k generalizing p s with
  | zero =>
    obtain ⟨v,hv⟩ := card_pos.mp hcard
    exact ⟨v,hv,hsub _ hv⟩
  | succ k ih =>
    let col := independent adj p
    let inside := s.filter fun v => v ∈ col
    let outside := s.filter fun v => v ∉ col
    have hle : inside.card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro a b ha hb
      obtain ⟨has,hac⟩ := mem_filter.mp ha
      obtain ⟨hbs,hbc⟩ := mem_filter.mp hb
      by_contra hne
      have hfalse := independent_sound adj hsym p
        (show a ∈ col.toFinset from List.mem_toFinset.mpr hac)
        (show b ∈ col.toFinset from List.mem_toFinset.mpr hbc) hne
      exact Bool.false_ne_true (hfalse.symm.trans (hclq has hbs hne))
    have he : inside.card + outside.card = s.card :=
      card_filter_add_card_filter_not (s := s) (fun v => v ∈ col)
    have hsmall : k < outside.card := by omega
    have houtside (v : α) (hv : v ∈ outside) :
        v ∈ p.filter (fun w => decide (w ∉ col)) := by
      obtain ⟨hv,hvc⟩ := mem_filter.mp hv
      exact List.mem_filter.mpr ⟨hsub _ hv, decide_eq_true hvc⟩
    obtain ⟨v,hv,hrem⟩ := ih _ outside hsmall houtside
      (fun _ ha _ hb hn => hclq (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn)
    exact ⟨v,(mem_filter.mp hv).1,hrem⟩

private def branches (adj : α → α → Bool) (check : List α → Bool) :
    List α → List α → Bool
  | _, [] => true
  | p, v :: tail =>
    check (p.filter (adj v)) &&
      branches adj check (p.filter fun w => decide (w ≠ v)) tail

/-- Check that a graph has no clique of the requested size. Each branch
deletes a vertex from the remaining candidates. A greedy independent set
removes one possible member of a clique and limits the branching vertices. -/
def noClique (adj : α → α → Bool) : ℕ → List α → Bool
  | 0, _ => false
  | k+1, p => branches adj (noClique adj k) p (remainder adj k p)

private theorem branches_sound (adj : α → α → Bool) (check : List α → Bool) (k : ℕ)
    (hcheck : ∀ p, check p = true → ∀ s : Finset α, s.card = k →
      (∀ v ∈ s, v ∈ p) → (s : Set α).Pairwise (fun v w => adj v w = true) → False)
    (roots p : List α) (h : branches adj check p roots = true)
    (s : Finset α) (hcard : s.card = k + 1) (hsub : ∀ v ∈ s, v ∈ p)
    (hclq : (s : Set α).Pairwise fun v w => adj v w = true) :
    ∀ v ∈ s, v ∉ roots := by
  induction roots generalizing p with
  | nil => simp
  | cons a tail ih =>
    simp only [branches, Bool.and_eq_true] at h
    have ha : a ∉ s := by
      intro ha
      let t := s.erase a
      have ht : t.card = k := by simp [t, card_erase_of_mem ha, hcard]
      apply hcheck _ h.1 t ht
      · intro v hv
        obtain ⟨hne,hv⟩ := mem_erase.mp hv
        exact List.mem_filter.mpr ⟨hsub _ hv, hclq ha hv hne.symm⟩
      · exact fun _ hu _ hv hne => hclq (mem_erase.mp hu).2 (mem_erase.mp hv).2 hne
    intro v hv
    have hne : v ≠ a := fun he => ha (he ▸ hv)
    have htail := ih _ h.2 (fun w hw => List.mem_filter.mpr
      ⟨hsub _ hw, decide_eq_true (fun e => ha (e ▸ hw))⟩) v hv
    simp [hne, htail]

/-- Every successful computation excludes cliques in its entire input set. -/
theorem noClique_sound (adj : α → α → Bool) (hsym : ∀ {v w}, adj v w = true → adj w v = true)
    (k : ℕ) (p : List α) (h : noClique adj k p = true)
    (s : Finset α) (hcard : s.card = k) (hsub : ∀ v ∈ s, v ∈ p)
    (hclq : (s : Set α).Pairwise (fun v w => adj v w = true)) : False := by
  induction k generalizing p s with
  | zero => simp [noClique] at h
  | succ k ih =>
    obtain ⟨v,hv,hmem⟩ := clique_meets_remainder adj hsym k p s (by omega) hsub hclq
    exact branches_sound adj _ k ih _ _ h s hcard hsub hclq v hv hmem

end Det15.CliqueSearch
