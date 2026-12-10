import Det15.Shells
import Det15.Support

namespace Det15

open Finset

def rowEnergy {n : ℕ} (H : Exponents n) (i : Fin n) : ℤ :=
  ∑ j ∈ univ.erase i, (rowGram H i j).norm

theorem sum_rowEnergy_eq_twiceEnergy {n : ℕ} (H : Exponents n) :
    ∑ i, rowEnergy H i = twiceEnergy H := by
  have hei (i : Fin n) : (∑ j, (rowGram H i j).norm) = rowEnergy H i + (n : ℤ)^2 := by
    rw [← sum_erase_add (s := univ) (fun j => (rowGram H i j).norm) (mem_univ i)]
    simp [rowEnergy]
  unfold twiceEnergy
  simp_rw [hei, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def colourFibre {n : ℕ} (H : Exponents n) (c : Phase) : Finset (Fin n) :=
  univ.filter fun i => rowColour H i = c

/-- The two sides of any colour cut already contribute this much energy. -/
theorem energy_colour_cut {n : ℕ} (H : Exponents n) (hn : n % 3 = 0) (c : Phase) :
    3 * (colourFibre H c).card * ((n : ℤ) - (colourFibre H c).card) ≤ energy H := by
  let s := colourFibre H c
  have hcross {i j : Fin n} (hi : i ∈ s) (hj : j ∉ s) : rowColour H i ≠ rowColour H j := by
    have hi' : rowColour H i = c := (mem_filter.mp hi).2
    intro he
    exact hj (mem_filter.mpr ⟨mem_univ _, he.symm.trans hi'⟩)
  have hl (i : Fin n) (hi : i ∈ s) : 3 * ((sᶜ : Finset (Fin n)).card : ℤ) ≤ rowEnergy H i := by
    have hsubset : sᶜ ⊆ univ.erase i := by
      intro j hj
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact (mem_compl.mp hj) hi
    calc
      _ = ∑ _j ∈ sᶜ, (3 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ j ∈ sᶜ, (rowGram H i j).norm :=
        sum_le_sum fun j hj => gram_different_colours H hn i j (hcross hi (mem_compl.mp hj))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => norm_nonneg _)
  have hr (i : Fin n) (hi : i ∈ sᶜ) : 3 * (s.card : ℤ) ≤ rowEnergy H i := by
    have hsubset : s ⊆ univ.erase i := by
      intro j hj
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact (mem_compl.mp hi) hj
    calc
      _ = ∑ _j ∈ s, (3 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ j ∈ s, (rowGram H i j).norm :=
        sum_le_sum fun j hj => gram_different_colours H hn i j (hcross hj (mem_compl.mp hi)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => norm_nonneg _)
  have h := add_le_add (sum_le_sum hl) (sum_le_sum hr)
  rw [sum_add_sum_compl, sum_rowEnergy_eq_twiceEnergy, twiceEnergy_eq_two_mul] at h
  simp only [sum_const, nsmul_eq_mul] at h
  have hs : s.card ≤ n := by simpa using card_le_univ (s := s)
  have ht : ((sᶜ : Finset (Fin n)).card : ℤ) = (n : ℤ) - s.card := by
    rw [card_compl, Fintype.card_fin, Int.natCast_sub hs]
  rw [ht] at h
  change 3 * (s.card : ℤ) * ((n : ℤ) - s.card) ≤ _
  linarith

def PureRows {n : ℕ} (H : Exponents n) : Prop := ∀ i j, rowColour H i = rowColour H j

theorem energy_lt_42_implies_pure (H : Exponents 15) (hE : energy H < 42) : PureRows H := by
  intro i j
  by_contra hij
  let s := colourFibre H (rowColour H i)
  have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hj : j ∉ s := fun h => hij ((mem_filter.mp h).2.symm)
  have hlo : 1 ≤ s.card := card_pos.mpr ⟨i,hi⟩
  have hhi : s.card ≤ 14 := by
    have hh := card_lt_card (ssubset_univ_iff.mpr (fun h => hj (h.symm ▸ mem_univ j)) : s ⊂ univ)
    have hh' : s.card < 15 := by simpa using hh
    omega
  have ha := energy_colour_cut H (by decide) (rowColour H i)
  change 3 * (s.card : ℤ) * (15 - s.card) ≤ energy H at ha
  have hpos : 0 ≤ ((s.card : ℤ) - 1) * (14 - s.card) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

theorem pure_energy_dvd_nine (H : Exponents 15) (hp : PureRows H) : (9 : ℤ) ∣ energy H := by
  unfold energy
  refine dvd_sum fun i _ => dvd_sum fun j _ => ?_
  apply Int.dvd_of_emod_eq_zero
  simpa [hp i j] using (gram_colour_arithmetic H (by decide) i j).2

private theorem norm_ge_nine_of_pure (H : Exponents 15) (hp : PureRows H) (i j : Fin 15)
    (h : rowGram H i j ≠ 0) : 9 ≤ (rowGram H i j).norm := by
  have hm := (gram_colour_arithmetic H (by decide) i j).2
  rw [if_pos (hp i j)] at hm
  have hn : 0 < (rowGram H i j).norm := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (mt norm_eq_zero.mp h))
  omega

private theorem rowEnergy_single (H : Exponents 15) (i j : Fin 15) (h : j ≠ i) :
    (rowGram H i j).norm ≤ rowEnergy H i :=
  single_le_sum (fun _ _ => norm_nonneg _) (mem_erase.mpr ⟨h, mem_univ _⟩)

private theorem rowEnergy_pair (H : Exponents 15) (i j k : Fin 15)
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    (rowGram H i j).norm + (rowGram H i k).norm ≤ rowEnergy H i := by
  have hs : ({j,k} : Finset (Fin 15)) ⊆ univ.erase i := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_erase.mpr ⟨hji, mem_univ _⟩
    · exact mem_erase.mpr ⟨hki, mem_univ _⟩
  have h := sum_le_sum_of_subset_of_nonneg hs
    (f := fun b => (rowGram H i b).norm) (fun _ _ _ => norm_nonneg _)
  simpa [rowEnergy, hjk] using h

theorem exists_row_edge (H : Exponents 15) :
    ∃ i j, j ≠ i ∧ rowGram H i j ≠ 0 := by
  by_contra! h
  apply no_hadamard_order15 H
  apply Matrix.ext
  intro i j
  by_cases he : i = j
  · subst j
    simp
  · simp [h i j (Ne.symm he), Matrix.one_apply_ne he]

private theorem star_nonzero_rowGram (H : Exponents 15) {i j : Fin 15}
    (h : rowGram H i j ≠ 0) : rowGram H j i ≠ 0 := by
  rwa [← rowGram_star_apply, star_ne_zero]

theorem energy_adjoint {n : ℕ} (H : Exponents n) : energy (adjointExponents H) = energy H := by
  have h := twiceEnergy_adjoint H
  rw [twiceEnergy_eq_two_mul, twiceEnergy_eq_two_mul] at h
  omega

/-- No small nonempty support survives on both sides. Below energy 42 both
colourings are pure. At energy below 27 there must be an isolate, which
forces every active vertex on the opposite side to have at least two neighbours. -/
theorem energy_at_least_27 (H : Exponents 15) : 27 ≤ energy H := by
  by_contra! hlow
  have hp := energy_lt_42_implies_pure H (by omega)
  let K := adjointExponents H
  have heK : energy K = energy H := energy_adjoint H
  have hpK := energy_lt_42_implies_pure K (by omega)
  have hiso : ∃ i, ∀ j, j ≠ i → rowGram H i j = 0 := by
    by_contra! hn
    have hdeg (i : Fin 15) : 9 ≤ rowEnergy H i := by
      obtain ⟨j, hji, hj⟩ := hn i
      exact (norm_ge_nine_of_pure H hp i j hj).trans (rowEnergy_single H i j hji)
    have hb := sum_le_sum (s := univ) (fun i _ => hdeg i)
    rw [sum_rowEnergy_eq_twiceEnergy, twiceEnergy_eq_two_mul] at hb
    norm_num at hb
    omega
  obtain ⟨v, hv⟩ := hiso
  have hmore (i j : Fin 15) (hji : j ≠ i) (hij : rowGram K i j ≠ 0) :
      ∃ k, k ≠ i ∧ k ≠ j ∧ rowGram K i k ≠ 0 := by
    by_contra! hh
    apply star_nonzero_rowGram K hij
    rw [rowGram_adjointExponents]
    apply row_isolate_excludes_column_leaf H v i j hji.symm hv
    intro k hki hkj
    have hz := congrArg star (hh k hki hkj)
    rw [rowGram_star_apply, star_zero, rowGram_adjointExponents] at hz
    exact hz
  have hdeg (i j : Fin 15) (hji : j ≠ i) (hij : rowGram K i j ≠ 0) : 18 ≤ rowEnergy K i := by
    obtain ⟨k, hki, hkj, hik⟩ := hmore i j hji hij
    have h := rowEnergy_pair K i j k hji hki hkj.symm
    have hj := norm_ge_nine_of_pure K hpK i j hij
    have hk := norm_ge_nine_of_pure K hpK i k hik
    omega
  obtain ⟨i, j, hji, hij⟩ := exists_row_edge K
  obtain ⟨k, hki, hkj, hik⟩ := hmore i j hji hij
  have h₁ := hdeg i j hji hij
  have h₂ := hdeg j i hji.symm (star_nonzero_rowGram K hij)
  have h₃ := hdeg k i hki.symm (star_nonzero_rowGram K hik)
  have hs : ({i,j,k} : Finset (Fin 15)) ⊆ univ := subset_univ _
  have hb := sum_le_sum_of_subset_of_nonneg hs (f := rowEnergy K)
    (fun b _ _ => sum_nonneg fun _ _ => norm_nonneg (rowGram K b _))
  have hnot : i ∉ ({j,k} : Finset (Fin 15)) := by simp [hji.symm, hki.symm]
  rw [sum_insert hnot, sum_pair hkj.symm, sum_rowEnergy_eq_twiceEnergy,
    twiceEnergy_eq_two_mul, heK] at hb
  omega

def neighbours (H : Exponents 15) (i : Fin 15) : Finset (Fin 15) :=
  (univ.erase i).filter fun j => rowGram H i j ≠ 0

theorem mem_neighbours {H : Exponents 15} {i j : Fin 15} :
    j ∈ neighbours H i ↔ j ≠ i ∧ rowGram H i j ≠ 0 := by
  simp [neighbours]

theorem rowEnergy_ge_degree (H : Exponents 15) (hp : PureRows H) (i : Fin 15) :
    9 * (neighbours H i).card ≤ rowEnergy H i := by
  calc
    _ = ∑ _j ∈ neighbours H i, (9 : ℤ) := by simp [mul_comm]
    _ ≤ ∑ j ∈ neighbours H i, (rowGram H i j).norm :=
      sum_le_sum fun j hj => norm_ge_nine_of_pure H hp i j (mem_neighbours.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)

private theorem exists_isolate_of_low_energy (H : Exponents 15) (hQ : energy H < 42) :
    ∃ i, ∀ j, j ≠ i → rowGram H i j = 0 := by
  by_contra! hn
  have hd i : 9 ≤ rowEnergy H i := by
    obtain ⟨j, hj, he⟩ := hn i
    exact (norm_ge_nine_of_pure H (energy_lt_42_implies_pure H hQ) i j he).trans
      (rowEnergy_single H i j hj)
  have h := sum_le_sum (s := univ) (fun i _ => hd i)
  rw [sum_rowEnergy_eq_twiceEnergy, twiceEnergy_eq_two_mul] at h
  norm_num at h
  omega

private theorem column_degree_ne_one (H : Exponents 15)
    (hiso : ∃ i, ∀ j, j ≠ i → rowGram H i j = 0) (i : Fin 15) :
    (neighbours (adjointExponents H) i).card ≠ 1 := by
  obtain ⟨v, hv⟩ := hiso
  intro h
  obtain ⟨j, hj⟩ := card_eq_one.mp h
  have hm : j ∈ neighbours (adjointExponents H) i := by simp [hj]
  have ⟨hji, hij⟩ := mem_neighbours.mp hm
  apply star_nonzero_rowGram (adjointExponents H) hij
  rw [rowGram_adjointExponents]
  apply row_isolate_excludes_column_leaf H v i j hji.symm hv
  intro k hki hkj
  have he : rowGram (adjointExponents H) i k = 0 := by
    by_contra hn
    have hm := (mem_neighbours (H := adjointExponents H)).mpr ⟨hki, hn⟩
    simp [hj, hkj] at hm
  have hh := congrArg star he
  rw [rowGram_star_apply (adjointExponents H), star_zero, rowGram_adjointExponents] at hh
  exact hh

def activeRows (H : Exponents 15) : Finset (Fin 15) :=
  univ.filter fun i => 0 < (neighbours H i).card

theorem active_card_bound (H : Exponents 15) (d : ℤ)
    (hd : ∀ i ∈ activeRows H, d ≤ rowEnergy H i) : (activeRows H).card * d ≤ 2 * energy H := by
  calc
    _ = ∑ _i ∈ activeRows H, d := by simp
    _ ≤ ∑ i ∈ activeRows H, rowEnergy H i := sum_le_sum hd
    _ ≤ ∑ i, rowEnergy H i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    _ = _ := (sum_rowEnergy_eq_twiceEnergy H).trans (twiceEnergy_eq_two_mul H)

private theorem three_active_rows (H : Exponents 15)
    (hn : ∀ i, (neighbours H i).card ≠ 1) : 3 ≤ (activeRows H).card := by
  obtain ⟨i,j,hji,hij⟩ := exists_row_edge H
  have hj : j ∈ neighbours H i := mem_neighbours.mpr ⟨hji,hij⟩
  have h₂ : 1 < (neighbours H i).card := by
    have hpos : 0 < (neighbours H i).card := card_pos.mpr ⟨j,hj⟩
    have := hn i
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h₂
  have hia : a ≠ i := (mem_neighbours.mp ha).1
  have hib : b ≠ i := (mem_neighbours.mp hb).1
  have hact {j k : Fin 15} (hm : k ∈ neighbours H j) : j ∈ activeRows H :=
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨k,hm⟩⟩
  have hai : i ∈ neighbours H a := mem_neighbours.mpr
    ⟨hia.symm, star_nonzero_rowGram H (mem_neighbours.mp ha).2⟩
  have hbi : i ∈ neighbours H b := mem_neighbours.mpr
    ⟨hib.symm, star_nonzero_rowGram H (mem_neighbours.mp hb).2⟩
  have hs : ({i,a,b} : Finset (Fin 15)) ⊆ activeRows H := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hact ha
    · exact hact hai
    · exact hact hbi
  simpa [card_insert_of_notMem, hia.symm, hib.symm, hab] using card_le_card hs

private theorem two_neighbours_of_low_energy (H : Exponents 15) (hp : PureRows H)
    (hQ : energy H ≤ 36) (hn : ∀ i, (neighbours H i).card ≠ 1) :
    ∃ i, (neighbours H i).card = 2 := by
  by_contra! h
  have hd (i : Fin 15) (hi : i ∈ activeRows H) : 27 ≤ rowEnergy H i := by
    have hpos := (mem_filter.mp hi).2
    have he := rowEnergy_ge_degree H hp i
    have := hn i
    have := h i
    omega
  have h₁ := three_active_rows H hn
  have h₂ := active_card_bound H 27 hd
  omega

private theorem eisenstein_mul_cancel {x y z : Eisenstein} (hx : x ≠ 0) (he : x*y = x*z) : y = z := by
  have h : x*(y-z) = 0 := by rw [mul_sub, he, sub_self]
  have hh : x.norm * (y-z).norm = 0 := by
    rw [← map_mul, h, QuadraticAlgebra.norm_zero]
  have hne : x.norm ≠ 0 := mt norm_eq_zero.mp hx
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hne))

private theorem root_inj : Function.Injective root := by
  intro a b h
  have ha : ∀ a b : Fin 3, root a = root b → a = b :=
    checkEntries (fun _ _ => inferInstance) (by rfl)
  exact ha a b h

theorem column_isolate_zero (H : Exponents 15) {l u : Fin 15} (hu : u ≠ l)
    (hiso : neighbours (adjointExponents H) l = ∅) : columnGram H u l = 0 := by
  have he : rowGram (adjointExponents H) l u = 0 := by
    by_contra hh
    have hm := (mem_neighbours (H := adjointExponents H)).mpr ⟨hu, hh⟩
    rw [hiso] at hm
    exact (notMem_empty _) hm
  have hh := congrArg star he
  rw [rowGram_star_apply (adjointExponents H), star_zero, rowGram_adjointExponents] at hh
  exact hh

theorem neighbour_sum_zero_at_isolated_column (H : Exponents 15) (i l : Fin 15)
    (hiso : neighbours (adjointExponents H) l = ∅) :
    ∑ u ∈ neighbours H i, rowGram H i u * root (H u l) = 0 := by
  have he : (∑ u, rowGram H i u * root (H u l)) = ∑ u, root (H i u) * columnGram H u l :=
    congr_fun (congr_fun (gram_intertwines H) i) l
  have hr : (∑ u, root (H i u) * columnGram H u l) = (15 : Eisenstein) * root (H i l) := by
    rw [sum_eq_single l]
    · rw [columnGram_diag, mul_comm]; rfl
    · exact fun u _ hu => by rw [column_isolate_zero H hu hiso, mul_zero]
    · simp
  rw [hr, ← sum_erase_add (s := univ) (fun u => rowGram H i u * root (H u l)) (mem_univ i),
    rowGram_diag] at he
  have hzero : (∑ u ∈ univ.erase i, rowGram H i u * root (H u l)) = 0 :=
    add_right_cancel (he.trans (zero_add _).symm)
  rw [neighbours, sum_filter]
  refine (sum_congr rfl (fun u _ => ?_)).trans hzero
  by_cases hu : rowGram H i u = 0 <;> simp [hu]

/-- At a degree-two row, the neighbouring rows differ by a fixed phase on all isolated columns. -/
theorem column_isolate_agreement (H : Exponents 15) (i j k : Fin 15)
    (hn : neighbours H i = {j,k}) (hjk : j ≠ k) {s : Finset (Fin 15)} (hs : s.Nonempty)
    (hiso : ∀ l ∈ s, neighbours (adjointExponents H) l = ∅) :
    ∃ c, ∀ l ∈ s, H j l - H k l = c := by
  have hje : j ∈ neighbours H i := by simp [hn]
  have hne := (mem_neighbours.mp hje).2
  have hsum (l : Fin 15) (hl : l ∈ s) :
      rowGram H i j * root (H j l - H k l) = -rowGram H i k := by
    have hp := neighbour_sum_zero_at_isolated_column H i l (hiso l hl)
    rw [hn, sum_pair hjk] at hp
    have hh := congrArg (fun x => x * star (root (H k l))) hp
    simp only [add_mul, mul_assoc, ← root_sub, sub_self, root_zero, mul_one, zero_mul] at hh
    linear_combination hh
  obtain ⟨l,hl⟩ := hs
  refine ⟨H j l - H k l, fun u hu => root_inj ?_⟩
  exact eisenstein_mul_cancel hne ((hsum u hu).trans (hsum l hl).symm)

private theorem gram_norm_of_agreement (H : Exponents 15) (j k : Fin 15)
    (s : Finset (Fin 15)) (hcard : 11 ≤ s.card) (c : Phase)
    (hc : ∀ l ∈ s, H j l - H k l = c) : 81 ≤ (rowGram H j k).norm := by
  let z := ∑ l : Fin 15, root ((H j l - H k l) - c)
  have hm : z = rowGram H j k * star (root c) := by
    simp only [z, rowGram_apply, sum_mul, root_sub]
  have hn : z.norm = (rowGram H j k).norm := by
    have hroot : (root c).norm = 1 := by fin_cases c <;> decide
    rw [hm, map_mul, QuadraticAlgebra.norm_star, hroot, mul_one]
  have htr (e : Phase) : QuadraticAlgebra.trace (root e) = if e = 0 then 2 else -1 := by
    fin_cases e <;> rfl
  have hfold : 3 * (s.card : ℤ) - 15 ≤ QuadraticAlgebra.trace z := by
    have hl (i : Fin 15) (hi : i ∈ s) : (2 : ℤ) ≤
        QuadraticAlgebra.trace (root ((H j i - H k i)-c)) := by rw [hc i hi, sub_self, htr, if_pos rfl]
    have hr (i : Fin 15) (_ : i ∈ sᶜ) : (-1 : ℤ) ≤
        QuadraticAlgebra.trace (root ((H j i - H k i)-c)) := by rw [htr]; split <;> omega
    have hh := add_le_add (sum_le_sum hl) (sum_le_sum hr)
    rw [sum_add_sum_compl, ← map_sum] at hh
    have hcard' : s.card ≤ 15 := by simpa using card_le_univ (s := s)
    simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, Int.natCast_sub hcard'] at hh
    change _ ≤ QuadraticAlgebra.trace z at hh
    norm_num at hh
    linarith
  have hz : 18 ≤ QuadraticAlgebra.trace z := by omega
  have hnorm := sq_nonneg z.im
  rw [QuadraticAlgebra.trace_def] at hz
  rw [← hn, QuadraticAlgebra.norm_def]
  nlinarith [mul_nonneg (show 0 ≤ 2*z.re-z.im-18 by linarith) (show 0 ≤ 2*z.re-z.im+18 by linarith)]

/-- The pure-colour shells at energies 27 and 36 are impossible. A degree-two
row forces two rows to agree projectively on at least eleven columns. -/
theorem energy_at_least_42 (H : Exponents 15) : 42 ≤ energy H := by
  by_contra! hQ
  let K := adjointExponents H
  have he : energy K = energy H := energy_adjoint H
  have hK : adjointExponents K = H := by
    apply Matrix.ext
    intro i j
    exact neg_neg _
  have hp := energy_lt_42_implies_pure H hQ
  have hpk := energy_lt_42_implies_pure K (by omega)
  obtain ⟨t, ht⟩ := pure_energy_dvd_nine H hp
  have hQ' : energy H ≤ 36 := by omega
  have hn : ∀ i, (neighbours H i).card ≠ 1 := by
    intro i
    have h := column_degree_ne_one K (exists_isolate_of_low_energy K (by omega)) i
    rwa [hK] at h
  have hnk : ∀ i, (neighbours K i).card ≠ 1 :=
    column_degree_ne_one H (exists_isolate_of_low_energy H hQ)
  obtain ⟨i,hi⟩ := two_neighbours_of_low_energy H hp hQ' hn
  obtain ⟨j,k,hjk,hpair⟩ := card_eq_two.mp hi
  let s := (activeRows K)ᶜ
  have hb (u : Fin 15) (hu : u ∈ activeRows K) : 18 ≤ rowEnergy K u := by
    have hp := (mem_filter.mp hu).2
    have he := rowEnergy_ge_degree K hpk u
    have := hnk u
    omega
  have hca := active_card_bound K 18 hb
  have hs : 11 ≤ s.card := by
    dsimp [s]
    rw [card_compl, Fintype.card_fin]
    omega
  have hiso (l : Fin 15) (hl : l ∈ s) : neighbours K l = ∅ := by
    have hn := mem_compl.mp hl
    apply card_eq_zero.mp
    by_contra h
    exact hn (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  obtain ⟨c,hc⟩ := column_isolate_agreement H i j k hpair hjk
    (card_pos.mp (by omega : 0 < s.card)) hiso
  have hgram := gram_norm_of_agreement H j k s hs c hc
  have hrow := rowEnergy_single H j k hjk.symm
  have ht := single_le_sum (f := rowEnergy H) (s := univ)
    (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ j)
  rw [sum_rowEnergy_eq_twiceEnergy, twiceEnergy_eq_two_mul] at ht
  omega

end Det15
