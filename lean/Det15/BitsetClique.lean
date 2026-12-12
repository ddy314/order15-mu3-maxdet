import Det15.CliqueSearch

namespace Det15.BitsetClique

open Finset

/-- Remove all marked vertices. The two input masks may have different widths. -/
def difference (p q : Nat) : Nat := p &&& (p ^^^ q)

theorem testBit_difference (p q i : Nat) :
    (difference p q).testBit i = (p.testBit i && !q.testBit i) := by
  simp only [difference, Nat.testBit_and, Nat.testBit_xor]
  cases p.testBit i <;> cases q.testBit i <;> decide

private def erase (p i : Nat) : Nat := difference p (2^i)

private theorem testBit_erase (p i j : Nat) :
    (erase p i).testBit j = (p.testBit j && decide (j ≠ i)) := by
  rw [erase, testBit_difference, Nat.testBit_two_pow]
  simp [eq_comm]

/-- A greedy independent set, built by removing a chosen vertex and all of its
neighbours before extending the set. -/
private def independent (adj : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, p =>
    if p = 0 then 0 else
      let i := p.log2
      2^i ||| independent adj fuel (difference (erase p i) (adj i))

private theorem independent_subset (adj : Nat → Nat) (fuel p j : Nat)
    (h : (independent adj fuel p).testBit j = true) : p.testBit j = true := by
  induction fuel generalizing p with
  | zero => simp [independent] at h
  | succ fuel ih =>
    by_cases hp : p = 0
    · simp [independent, hp] at h
    · simp only [independent, hp, if_false, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_two_pow, decide_eq_true_eq] at h
      rcases h with rfl | hj
      · exact Nat.testBit_log2 hp
      · have hh := ih _ hj
        simp only [testBit_difference, testBit_erase, Bool.and_eq_true] at hh
        exact hh.1.1

private theorem independent_sound (adj : Nat → Nat) (fuel p i j : Nat)
    (hi : (independent adj fuel p).testBit i = true)
    (hj : (independent adj fuel p).testBit j = true) (hn : i ≠ j) :
    (adj i).testBit j = false ∨ (adj j).testBit i = false := by
  induction fuel generalizing p with
  | zero => simp [independent] at hi
  | succ fuel ih =>
    by_cases hp : p = 0
    · simp [independent, hp] at hi
    · simp only [independent, hp, if_false, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_two_pow, decide_eq_true_eq] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact (hn (hi.symm.trans hj)).elim
      · subst i
        have hh := independent_subset adj _ _ _ hj
        simp only [testBit_difference, Bool.and_eq_true, Bool.not_eq_true'] at hh
        exact Or.inl hh.2
      · subst j
        have hh := independent_subset adj _ _ _ hi
        simp only [testBit_difference, Bool.and_eq_true, Bool.not_eq_true'] at hh
        exact Or.inr hh.2
      · exact ih _ hi hj

private def remainder (adj : Nat → Nat) : Nat → Nat → Nat
  | 0, p => p
  | k+1, p => remainder adj k (difference p (independent adj (p.log2 + 1) p))

private theorem clique_meets_remainder (adj : Nat → Nat) (k p : Nat)
    (s : Finset Nat) (hcard : k < s.card) (hsub : ∀ v ∈ s, p.testBit v = true)
    (hclq : (s : Set Nat).Pairwise fun v w => (adj v).testBit w = true) :
    ∃ v ∈ s, (remainder adj k p).testBit v = true := by
  induction k generalizing p s with
  | zero =>
    obtain ⟨v, hv⟩ := card_pos.mp hcard
    exact ⟨v, hv, hsub _ hv⟩
  | succ k ih =>
    let col := independent adj (p.log2 + 1) p
    let inside := s.filter fun v => col.testBit v = true
    let outside := s.filter fun v => ¬ col.testBit v = true
    have hsmall : inside.card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro a b ha hb
      obtain ⟨has, hac⟩ := mem_filter.mp ha
      obtain ⟨hbs, hbc⟩ := mem_filter.mp hb
      by_contra hne
      rcases independent_sound adj _ _ a b hac hbc hne with e | e
      · exact Bool.false_ne_true (e.symm.trans (hclq has hbs hne))
      · exact Bool.false_ne_true (e.symm.trans (hclq hbs has (Ne.symm hne)))
    have he : inside.card + outside.card = s.card :=
      card_filter_add_card_filter_not (s := s) (fun v => col.testBit v = true)
    obtain ⟨v, hv, hrem⟩ := ih (difference p col) outside (by omega) (by
      intro v hv
      obtain ⟨hv, hn⟩ := mem_filter.mp hv
      simp [testBit_difference, hsub v hv, hn]) (by
      intro a ha b hb hn
      exact hclq (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn)
    exact ⟨v, (mem_filter.mp hv).1, hrem⟩

private def explore (adj : Nat → Nat) (check : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, roots, _ => roots == 0
  | fuel+1, roots, p =>
    if roots = 0 then true else
      let i := roots.log2
      let tail := erase p i
      check (tail &&& adj i) && explore adj check fuel (erase roots i) tail

/-- Test for the absence of a clique of a specified size. Each search level
uses greedy independent sets to determine which vertices require branching. -/
def noClique (adj : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, p =>
    let roots := remainder adj k p
    explore adj (noClique adj k) (roots.log2 + 1) roots p

private theorem explore_sound (adj : Nat → Nat) (check : Nat → Bool) (k : Nat)
    (cert : ∀ p, check p = true → ∀ s : Finset Nat, s.card = k →
      (∀ v ∈ s, p.testBit v = true) →
      (s : Set Nat).Pairwise (fun v w => (adj v).testBit w = true) → False)
    (fuel roots p : Nat) (h : explore adj check fuel roots p = true)
    (s : Finset Nat) (hcard : s.card = k+1) (hsub : ∀ v ∈ s, p.testBit v = true)
    (hclq : (s : Set Nat).Pairwise fun v w => (adj v).testBit w = true) :
    ∀ v ∈ s, roots.testBit v = false := by
  induction fuel generalizing p roots with
  | zero =>
    have hzero : roots = 0 := by simpa [explore] using h
    simp [hzero]
  | succ fuel ih =>
    by_cases hzero : roots = 0
    · simp [hzero]
    · simp only [explore, hzero, if_false, Bool.and_eq_true] at h
      let a := roots.log2
      have ha : a ∉ s := by
        intro ha
        let t := s.erase a
        apply cert (erase p a &&& adj a) h.1 t (by simp [t, card_erase_of_mem ha, hcard])
        · intro v hv
          obtain ⟨hne, hv⟩ := mem_erase.mp hv
          simp [testBit_erase, hsub v hv, hne, hclq ha hv hne.symm]
        · intro v hv w hw hn
          exact hclq (mem_erase.mp hv).2 (mem_erase.mp hw).2 hn
      have hn (j : Nat) (hj : j ∈ s) : j ≠ a := fun e => ha (e ▸ hj)
      have hh := ih _ _ h.2 (fun v hv => by
        have hv' : v ≠ roots.log2 := hn v hv
        simp [testBit_erase, hsub v hv, hv'])
      intro v hv
      have hv' : v ≠ roots.log2 := hn v hv
      simpa [testBit_erase, hv'] using hh v hv

/-- A successful bitset replay rules out a clique in every graph whose edges
are included in the supplied adjacency masks. -/
theorem noClique_sound (adj : Nat → Nat) (k p : Nat) (h : noClique adj k p = true)
    (s : Finset Nat) (hcard : s.card = k) (hsub : ∀ v ∈ s, p.testBit v = true)
    (hclq : (s : Set Nat).Pairwise fun v w => (adj v).testBit w = true) : False := by
  induction k generalizing p s with
  | zero => simp [noClique] at h
  | succ k ih =>
    obtain ⟨v,hv,hm⟩ := clique_meets_remainder adj k p s (by omega) hsub hclq
    have he := explore_sound adj (noClique adj k) k ih _ _ _ h s hcard hsub hclq v hv
    exact Bool.false_ne_true (he.symm.trans hm)

end Det15.BitsetClique
