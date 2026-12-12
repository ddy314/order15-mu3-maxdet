import Det15.ThirteenSupport
import Det15.MatchingBranch

namespace Det15

open Finset

open private exists_colour_support_partition colour_component_count_from_predecessors
  from Det15.ThirteenSupport

/-- An isolate-free colour fibre of size fourteen at the determinant threshold
is a union of seven pairs. This step is independent of the capacity bound. -/
theorem competitive_fourteen_isolate_free_pairs (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (c : Phase) (hc : (colourFibre H c).card = 14)
    (hiso : ∀ i : colourFibre H c, ∃ j : colourFibre H c,
      i ≠ j ∧ rowGram H i.val j.val ≠ 0) :
    ∃ e : (Fin 2 × Fin 7) ≃ (colourFibre H c : Finset (Fin 15)),
      (∀ a b, a.2 ≠ b.2 → rowGram H (e a).val (e b).val = 0) ∧
      (∀ k, rowGram H (e (0,k)).val (e (1,k)).val ≠ 0) := by
  classical
  obtain ⟨k,size,e,hpos,hoff,hconn⟩ := exists_colour_support_partition H c hc
  have hk : 7 ≤ k :=
    colour_component_count_from_predecessors H c hc size e hpos hconn
      (competitive_colour_fourteen_forbids_eight_predecessors H ht c hc)
  have hs : (∑ i, size i) = 14 := by
    have he := Fintype.card_congr e
    simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe, hc] using he
  have htwo (i : Fin k) : 2 ≤ size i := by
    let a : Fin (size i) := ⟨0, hpos i⟩
    obtain ⟨v,hv,hn⟩ := hiso (e ⟨i,a⟩)
    obtain ⟨⟨j,b⟩,he⟩ := e.surjective v
    have hij : i = j := by
      by_contra h
      exact hn (he ▸ hoff ⟨i,a⟩ ⟨j,b⟩ h)
    subst j
    have hab : a ≠ b := fun h => hv (h ▸ he)
    have ht := Fintype.one_lt_card_iff_nontrivial.mpr ⟨a,b,hab⟩
    rw [Fintype.card_fin] at ht
    omega
  have hk' : k = 7 := by
    have hle := sum_le_sum (s := (univ : Finset (Fin k))) fun i _ => htwo i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hs] at hle
    have hh : k * 2 ≤ 14 := by exact_mod_cast hle
    omega
  subst k
  have ht_eq (i : Fin 7) : size i = 2 := by
    have hle := sum_le_sum (s := univ.erase i) fun j _ => htwo j
    have hsum := sum_erase_add (s := univ) size (mem_univ i)
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    rw [hs] at hsum
    have he := htwo i
    omega
  let f : (Fin 2 × Fin 7) ≃ (Σ i, Fin (size i)) :=
    (Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans
      (Equiv.sigmaCongrRight (fun i => finCongr (ht_eq i).symm)))
  let q := f.trans e
  have hform (a : Fin 2 × Fin 7) : q a = e ⟨a.2, finCongr (ht_eq a.2).symm a.1⟩ := rfl
  refine ⟨q, ?_, ?_⟩
  · intro a b h
    rw [hform, hform]
    exact hoff _ _ h
  · intro i
    obtain ⟨v,hv,hn⟩ := hiso (q (0,i))
    obtain ⟨⟨a,j⟩,rfl⟩ := q.surjective v
    have hij : i = j := by
      by_contra h
      rw [hform, hform] at hn
      exact hn (hoff _ _ h)
    subst j
    have ha : a = 1 := by
      fin_cases a
      · exact (hv rfl).elim
      · rfl
    simpa only [ha] using hn

/-- An isolate-free majority of size fourteen at the threshold gives the
seven-pair equality class on that side. -/
theorem competitive_fourteen_isolate_free_complete (H : Exponents 15)
    (ht : bound ≤ squaredDet H) (c : Phase) (hc : (colourFibre H c).card = 14)
    (hiso : ∀ i : colourFibre H c, ∃ j : colourFibre H c,
      i ≠ j ∧ rowGram H i.val j.val ≠ 0) :
    squaredDet H = bound ∧ energy H = 105 ∧
      ∃ r : Fin 9 × Bool, MonomialEquivalent H (attainingMatrices r) := by
  obtain ⟨e,hoff,hpair⟩ := competitive_fourteen_isolate_free_pairs H ht c hc hiso
  let s := colourFibre H c
  let C := {i : Fin 15 // i ∉ s}
  have hC : Fintype.card C = 1 := by
    rw [show Fintype.card C = Fintype.card {i : Fin 15 // i ∉ s} by rfl,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    exact congrArg (15 - ·) hc
  let f : Fin 1 ≃ C := (finCongr hC.symm).trans (Fintype.equivFin C).symm
  let p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15 :=
    (Equiv.sumCongr e f).trans (Equiv.sumCompl (· ∈ s))
  have hleft (a : Fin 2 × Fin 7) : p (.inl a) = (e a).val := rfl
  have hright (i : Fin 1) : p (.inr i) = (f i).val := rfl
  have hh : p (.inr 0) ∉ s := by rw [hright]; exact (f 0).2
  have hminor : SingleMinority H (p (.inr 0)) c := by
    refine ⟨fun h => hh (mem_filter.mpr ⟨mem_univ _, h⟩), ?_⟩
    intro i hi
    obtain ⟨a,rfl⟩ := p.surjective i
    cases a with
    | inl a =>
      rw [hleft]
      exact (mem_filter.mp (e a).2).2
    | inr j => exact (hi (congrArg p (congrArg Sum.inr (Subsingleton.elim j 0)))).elim
  apply single_minority_matching_complete H ht p c hminor
  · intro k
    simpa only [hleft] using hpair k
  · intro i j h
    simpa only [hleft] using hoff i j h

end Det15
