import Det15.HubEnergy

namespace Det15

open Finset

/-- Nonzero Gram pairs within a set of rows, listed once in increasing order. -/
def internalEdges {n : ℕ} (H : Exponents n) (s : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (s ×ˢ s).filter fun p => p.1 < p.2 ∧ rowGram H p.1 p.2 ≠ 0

theorem mem_internalEdges {n : ℕ} {H : Exponents n} {s : Finset (Fin n)} {i j : Fin n} :
    (i,j) ∈ internalEdges H s ↔ i ∈ s ∧ j ∈ s ∧ i < j ∧ rowGram H i j ≠ 0 := by
  simp [internalEdges, and_assoc]

/-- Deleting one endpoint per edge leaves an orthogonal row family. -/
theorem card_le_orthogonal_capacity_add_edges {n cap : ℕ} (H : Exponents n)
    (s : Finset (Fin n))
    (hcap : ∀ t : Finset (Fin n), (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram H i j = 0) →
      t.card ≤ cap) :
    s.card ≤ cap + (internalEdges H s).card := by
  let E := internalEdges H s
  let cover := E.image Prod.fst
  have hsubset : cover ⊆ s := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (mem_filter.mp hp).1).1
  have hortho : ∀ i ∈ s \ cover, ∀ j ∈ s \ cover, i ≠ j → rowGram H i j = 0 := by
    intro i hi j hj hij
    obtain ⟨his, hic⟩ := mem_sdiff.mp hi
    obtain ⟨hjs, hjc⟩ := mem_sdiff.mp hj
    by_contra hz
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hic (mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨his,hjs⟩,hlt,hz⟩, rfl⟩)
    · have hne : rowGram H j i ≠ 0 := by
        rw [← rowGram_star_apply, star_ne_zero]
        exact hz
      exact hjc (mem_image.mpr ⟨(j,i), mem_filter.mpr ⟨mem_product.mpr ⟨hjs,his⟩,hlt,hne⟩, rfl⟩)
  have hremain := hcap (s \ cover) hortho
  have hcover : cover.card ≤ E.card := card_image_le
  have hsum := card_sdiff_add_card_eq_card hsubset
  change s.card ≤ cap + E.card
  omega

/-- The energy pays for the crossing pairs of a colour fibre and for every
nonzero pair within the fibre. This bound uses each unordered pair once. -/
theorem energy_ge_cut_add_internal {n : ℕ} (H : Exponents n) (hn : n % 3 = 0)
    (c : Phase) :
    let s := colourFibre H c
    3 * (s.card : ℤ) * ((n : ℤ) - s.card) + 9 * (internalEdges H s).card ≤ energy H := by
  dsimp only
  let s := colourFibre H c
  let pack (p : Fin n × Fin n) := if p.1 < p.2 then p else p.swap
  let crossing := (s ×ˢ sᶜ).image pack
  let E := internalEdges H s
  let allPairs : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2
  let w := fun p : Fin n × Fin n => (rowGram H p.1 p.2).norm
  have hcardCross : crossing.card = s.card * (sᶜ : Finset (Fin n)).card := by
    rw [card_image_of_injOn, card_product]
    intro a ha b hb he
    obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb
    change (if a.1 < a.2 then a else a.swap) = (if b.1 < b.2 then b else b.swap) at he
    split at he <;> split at he
    · exact he
    · have hab : a.1 = b.2 := congrArg Prod.fst he
      exact ((mem_compl.mp hb₂) (hab ▸ ha₁)).elim
    · have hab : a.2 = b.1 := congrArg Prod.fst he
      exact ((mem_compl.mp ha₂) (hab.symm ▸ hb₁)).elim
    · exact Prod.swap_injective he
  have hcsub : crossing ⊆ allPairs := by
    rintro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
    have hne : q.1 ≠ q.2 := fun he => (mem_compl.mp hq₂) (he ▸ hq₁)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [allPairs, pack, h]
    · simp [allPairs, pack, h, not_lt_of_gt h]
  have hesub : E ⊆ allPairs := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
  have hdis : Disjoint crossing E := disjoint_left.mpr fun p hp he => by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨_,hq₂⟩ := mem_product.mp hq
    obtain ⟨he₁,he₂⟩ := mem_product.mp (mem_filter.mp he).1
    by_cases h : q.1 < q.2
    · exact (mem_compl.mp hq₂) (by simpa [pack, h] using he₂)
    · exact (mem_compl.mp hq₂) (by simpa [pack, h] using he₁)
  have hcross (p) (hp : p ∈ crossing) : (3 : ℤ) ≤ w p := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
    have hne : rowColour H q.1 ≠ rowColour H q.2 := by
      intro he
      exact (mem_compl.mp hq₂) (mem_filter.mpr ⟨mem_univ _, he.symm.trans (mem_filter.mp hq₁).2⟩)
    by_cases h : q.1 < q.2
    · simpa [w, pack, h] using gram_different_colours H hn q.1 q.2 hne
    · simpa [w, pack, h] using gram_different_colours H hn q.2 q.1 hne.symm
  have he (p) (hp : p ∈ E) : (9 : ℤ) ≤ w p := by
    obtain ⟨hm,_,hz⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    have hc := ((mem_filter.mp ha).2 : rowColour H p.1 = c).trans (mem_filter.mp hb).2.symm
    have hd := (gram_colour_arithmetic H hn p.1 p.2).2
    rw [if_pos hc] at hd
    have hpos : 0 < w p := lt_of_le_of_ne (norm_nonneg _) (fun hh => hz (norm_eq_zero.mp hh.symm))
    change w p % 9 = 0 at hd
    omega
  have hsum : ∑ p ∈ allPairs, w p = energy H := by
    simp only [allPairs, sum_filter, ← univ_product_univ, sum_product, energy, w]
  have hcomp : ((sᶜ : Finset (Fin n)).card : ℤ) = (n : ℤ) - s.card := by
    rw [card_compl, Fintype.card_fin, Int.natCast_sub (by simpa using card_le_univ (s := s))]
  have hsumle := add_le_add (sum_le_sum hcross) (sum_le_sum he)
  rw [← sum_union hdis, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hcardCross, Nat.cast_mul, hcomp] at hsumle
  have hx := sum_le_sum_of_subset_of_nonneg (f := w) (union_subset hcsub hesub)
      (fun _ _ _ => norm_nonneg _)
  rw [hsum] at hx
  linarith [hsumle.trans hx]

/-- The capacity bound strengthens the cut for every colour, independently
of the determinant and of the other colour multiplicities. -/
theorem energy_ge_cut_of_capacity {n cap : ℕ} (H : Exponents n) (hn : n % 3 = 0)
    (hcap : ∀ t : Finset (Fin n), (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram H i j = 0) →
      t.card ≤ cap) (c : Phase) :
    let a := (colourFibre H c).card
    3 * (a : ℤ) * ((n : ℤ) - a) + 9 * ((a - cap : ℕ) : ℤ) ≤ energy H := by
  dsimp only
  have h := card_le_orthogonal_capacity_add_edges H (colourFibre H c) hcap
  have hh : (colourFibre H c).card - cap ≤ (internalEdges H (colourFibre H c)).card := by omega
  have hi : ((colourFibre H c).card - cap : ℕ) ≤ ((internalEdges H (colourFibre H c)).card : ℤ) := by
    exact_mod_cast hh
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hi (by decide : (0 : ℤ) ≤ 9)) _).trans
    (energy_ge_cut_add_internal H hn c)

/-- With capacity nine, any mixed colouring below energy 114 has a single
minority row, and its energy is at least 87. -/
theorem mixed_energy_of_capacity_nine (H : Exponents 15)
    (hcap : ∀ t : Finset (Fin 15), (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram H i j = 0) →
      t.card ≤ 9) (hp : ¬ PureRows H) (hQ : energy H < 114) :
    (∃ h c, SingleMinority H h c) ∧ 87 ≤ energy H := by
  classical
  let C := colourFibre H
  have hsum : ∑ c : Phase, (C c).card = 15 := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 15)))
      (t := (univ : Finset Phase)) (f := rowColour H) (fun _ _ => mem_univ _)
    simpa [C, colourFibre] using h.symm
  have hx : ∃ c, 5 ≤ (C c).card := by
    by_contra! hn
    have hsumle := sum_le_sum (s := (univ : Finset Phase)) fun c _ => show (C c).card ≤ 4 by
      have := hn c
      omega
    rw [hsum] at hsumle
    have hc : Fintype.card Phase = 3 := rfl
    simp [hc] at hsumle
  obtain ⟨c,hc⟩ := hx
  have hhi : (C c).card ≤ 15 := by simpa using card_le_univ (s := C c)
  have hlt : (C c).card < 15 := by
    by_contra! he
    have hU : C c = univ := eq_univ_of_card (C c) (by simp; omega)
    have hcolour (i : Fin 15) : rowColour H i = c :=
      (mem_filter.mp (show i ∈ C c by rw [hU]; exact mem_univ _)).2
    exact hp (fun i j => (hcolour i).trans (hcolour j).symm)
  have hcut := energy_ge_cut_of_capacity H (by decide) hcap c
  change 3 * ((C c).card : ℤ) * (15 - (C c).card) + 9 * (((C c).card - 9 : ℕ) : ℤ) ≤
    energy H at hcut
  have h14 : (C c).card = 14 := by
    by_contra! he
    have hlo : (114 : ℤ) ≤ 3 * ((C c).card : ℤ) * (15 - (C c).card) +
        9 * (((C c).card - 9 : ℕ) : ℤ) := by
      have hh : (C c).card ≤ 13 := by omega
      interval_cases (C c).card <;> norm_num
    omega
  have hf : ((C c)ᶜ : Finset (Fin 15)).card = 1 := by simp [card_compl, h14]
  obtain ⟨i,hi⟩ := card_eq_one.mp hf
  refine ⟨⟨i,c,?_,?_⟩,?_⟩
  · intro hz
    have hm : i ∈ (C c)ᶜ := by simp [hi]
    exact (mem_compl.mp hm) (mem_filter.mpr ⟨mem_univ _, hz⟩)
  · intro j hj
    have hm : j ∉ (C c)ᶜ := by simp [hi, hj]
    have hmj : j ∈ colourFibre H c := by simpa [C] using hm
    exact (mem_filter.mp hmj).2
  · rw [h14] at hcut
    norm_num at hcut
    exact hcut

end Det15
