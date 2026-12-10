import Det15.PureEnergy

namespace Det15

open Finset

/-- All rows except the hub have colour `c`, and the hub has a different colour. -/
def SingleMinority (H : Exponents 15) (h : Fin 15) (c : Phase) : Prop :=
  rowColour H h ≠ c ∧ ∀ i, i ≠ h → rowColour H i = c

/-- A mixed colouring below energy 78 has one minority row. -/
theorem small_energy_pure_or_single_minority (H : Exponents 15) (hE : energy H < 78) :
    PureRows H ∨ ∃ h c, SingleMinority H h c := by
  classical
  let C := colourFibre H
  have hsum : ∑ c : Phase, (C c).card = 15 := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 15)))
      (t := (univ : Finset Phase)) (f := rowColour H) (fun _ _ => mem_univ _)
    simpa [C, colourFibre] using h.symm
  have hsome : ∃ c, 2 ≤ (C c).card := by
    by_contra! hn
    have hh := sum_le_sum (s := (univ : Finset Phase)) (fun c _ => show (C c).card ≤ 1 from by
      have := hn c
      omega)
    rw [hsum] at hh
    have hc : Fintype.card Phase = 3 := rfl
    simp [hc] at hh
  obtain ⟨c,hc⟩ := hsome
  have hlt : 14 ≤ (C c).card := by
    by_contra! hb
    have ht := energy_colour_cut H (by decide) c
    change 3 * ((C c).card : ℤ) * (15 - (C c).card) ≤ energy H at ht
    have hm : 0 ≤ ((C c).card - 2 : ℤ) * (13 - (C c).card) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have hhi : (C c).card ≤ 15 := by simpa using card_le_univ (s := C c)
  have hh : (C c).card = 14 ∨ (C c).card = 15 := by omega
  rcases hh with hh | hh
  · have hcompl : ((C c)ᶜ : Finset (Fin 15)).card = 1 := by simp [card_compl, hh]
    obtain ⟨i,hi⟩ := card_eq_one.mp hcompl
    refine Or.inr ⟨i,c,?_,?_⟩
    · intro he
      have hm : i ∈ (C c)ᶜ := by simp [hi]
      exact (mem_compl.mp hm) (mem_filter.mpr ⟨mem_univ _, he⟩)
    · intro j hj
      have hm : j ∉ (C c)ᶜ := by simp [hi, hj]
      have hmj : j ∈ colourFibre H c := by simpa [C] using hm
      exact (mem_filter.mp hmj).2
  · have hU : C c = univ := eq_univ_of_card (C c) (by simpa using hh)
    have he (i : Fin 15) : rowColour H i = c := by
      have hi : i ∈ colourFibre H c := by
        change i ∈ C c
        rw [hU]
        exact mem_univ _
      exact (mem_filter.mp hi).2
    exact Or.inl (fun i j => (he i).trans (he j).symm)

theorem single_minority_energy_residue (H : Exponents 15) (h : Fin 15) (c : Phase)
    (hs : SingleMinority H h c) : energy H % 9 = 6 := by
  have he : (∑ i ∈ univ.erase h, rowColour H i) = 14 • c := by
    calc
      _ = ∑ _i ∈ univ.erase h, c := sum_congr rfl fun i hi => hs.2 i (mem_erase.mp hi).1
      _ = _ := by simp [card_erase_of_mem (mem_univ h)]
  have h14 : 14 • c = -c := by fin_cases c <;> rfl
  have htot : ∑ i, rowColour H i = rowColour H h - c := by
    rw [← sum_erase_add (s := univ) (rowColour H) (mem_univ h), he, h14]
    abel
  rw [energy_residue_of_colour_sum, htot, if_neg (sub_ne_zero.mpr hs.1)]

/-- The first pure shells also vanish when purity is inferred from energy alone. -/
theorem energy_mod_nine_zero_at_least_72 (H : Exponents 15) (hmod : energy H % 9 = 0) :
    72 ≤ energy H := by
  by_contra! he
  have hp (K : Exponents 15) (h : energy K = energy H) : PureRows K := by
    rcases small_energy_pure_or_single_minority K (by omega) with hp | ⟨i,c,hic⟩
    · exact hp
    · have hr := single_minority_energy_residue K i c hic
      omega
  exact (not_lt_of_ge (pure_pure_energy_at_least_72 H (hp H rfl)
    (hp (adjointExponents H) (energy_adjoint H)))) he

/-- Ordered pairs of distinct majority rows. -/
def majorityPairs (h : Fin 15) : Finset (Fin 15 × Fin 15) :=
  ((univ.erase h).product (univ.erase h)).filter fun p => p.1 ≠ p.2

theorem mem_majorityPairs {h i j : Fin 15} : (i,j) ∈ majorityPairs h ↔ i ≠ h ∧ j ≠ h ∧ i ≠ j := by
  simp [majorityPairs, and_assoc]

theorem majority_energy_eq (H : Exponents 15) (h : Fin 15) :
    ∑ p ∈ majorityPairs h, (rowGram H p.1 p.2).norm = 2 * (energy H - rowEnergy H h) := by
  let s := (univ.erase h : Finset (Fin 15))
  let g (i j : Fin 15) := (rowGram H i j).norm
  let a (i : Fin 15) := ∑ j ∈ s.filter (fun j => i ≠ j), g i j
  have hs : (∑ p ∈ majorityPairs h, g p.1 p.2) = ∑ i ∈ s, a i := by
    simp only [majorityPairs, sum_filter, a, s]
    exact sum_product _ _ (fun p => if p.1 ≠ p.2 then g p.1 p.2 else 0)
  have ha (i : Fin 15) (hi : i ∈ s) : rowEnergy H i = a i + g i h := by
    have hh : h ∈ (univ.erase i : Finset (Fin 15)) :=
      mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, mem_univ _⟩
    have hset : s.filter (fun j => i ≠ j) = (univ.erase i).erase h := by
      ext j
      simp only [s, mem_filter, mem_erase, mem_univ, and_true]
      tauto
    exact (sum_erase_add (univ.erase i) (g i) hh).symm.trans (by simp only [a, hset])
  have ht : (∑ i ∈ s, rowEnergy H i) + rowEnergy H h = 2 * energy H := by
    rw [show s = univ.erase h by rfl, sum_erase_add _ _ (mem_univ _), sum_rowEnergy_eq_twiceEnergy,
      twiceEnergy_eq_two_mul]
  have hsym (i : Fin 15) : g i h = g h i := by
    have he := congrArg QuadraticAlgebra.norm (rowGram_star_apply H i h)
    simpa only [QuadraticAlgebra.norm_star] using he
  rw [sum_congr rfl ha, sum_add_distrib] at ht
  simp_rw [hsym] at ht
  change (∑ i ∈ s, a i) + rowEnergy H h + rowEnergy H h = _ at ht
  rw [hs]
  omega

theorem single_minority_spoke_energy_lower (H : Exponents 15) {h : Fin 15} {c : Phase}
    (hs : SingleMinority H h c) : 42 ≤ rowEnergy H h := by
  have hlo (j : Fin 15) (hj : j ∈ univ.erase h) : 3 ≤ (rowGram H h j).norm :=
    gram_different_colours H (by decide) h j (by simpa only [hs.2 j (mem_erase.mp hj).1] using hs.1)
  have hb := sum_le_sum (s := univ.erase h) hlo
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin] at hb
  exact hb

end Det15
