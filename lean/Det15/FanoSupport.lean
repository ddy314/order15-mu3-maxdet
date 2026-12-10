import Det15.Model
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype

namespace Det15

open Finset

/-- A fixed labeling of the seven lines of the Fano plane. -/
def fanoLines : Fin 7 → Finset (Fin 7) :=
  ![{2,4,5}, {2,3,6}, {0,1,2}, {1,4,6}, {0,3,4}, {0,5,6}, {1,3,5}]

private def anchor : Finset (Fin 7) := {0,1,2}

/-- Every line after the distinguished line meets it in one point. -/
private def eligible : Finset (Finset (Fin 7)) :=
  ((univ : Finset (Fin 7)).powersetCard 3).filter fun t => (t ∩ anchor).card = 1

private def badPairs (C : Finset (Finset (Fin 7))) : Finset ((Finset (Fin 7)) × Finset (Fin 7)) :=
  (C ×ˢ C).filter fun ab => ab.1 ≠ ab.2 ∧ (ab.1 ∩ ab.2).card ≠ 1

private def anchoredDesign : Fin 6 → Finset (Finset (Fin 7)) :=
 ![
  {{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}},
  {{0,3,4},{0,5,6},{1,3,6},{1,4,5},{2,3,5},{2,4,6}},
  {{0,3,5},{0,4,6},{1,3,4},{1,5,6},{2,3,6},{2,4,5}},
  {{0,3,5},{0,4,6},{1,3,6},{1,4,5},{2,3,4},{2,5,6}},
  {{0,3,6},{0,4,5},{1,3,4},{1,5,6},{2,3,5},{2,4,6}},
  {{0,3,6},{0,4,5},{1,3,5},{1,4,6},{2,3,4},{2,5,6}}]

private def relabeling : Fin 6 → Fin 7 → Fin 7 :=
 ![
  ![0,1,2,3,4,5,6],
  ![0,1,2,3,4,6,5],
  ![0,1,2,3,5,4,6],
  ![0,1,2,3,5,6,4],
  ![0,1,2,3,6,4,5],
  ![0,1,2,3,6,5,4]]

private def eligibleList : List (Finset (Fin 7)) :=
  [{0,3,4}, {0,3,5}, {0,3,6}, {0,4,5}, {0,4,6}, {0,5,6}, {1,3,4}, {1,3,5}, {1,3,6}, {1,4,5}, {1,4,6}, {1,5,6}, {2,3,4}, {2,3,5}, {2,3,6}, {2,4,5}, {2,4,6}, {2,5,6}]

private theorem eligibleList_toFinset : eligibleList.toFinset = eligible := by decide +kernel

private def catalogFrom : List (Finset (Fin 7)) → Finset (Finset (Fin 7)) →
    List (Finset (Finset (Fin 7)))
  | [], C => if C.card = 6 then [C] else []
  | a :: rest, C =>
      let D := insert a C
      catalogFrom rest C ++
        if D.card ≤ 6 ∧ badPairs D = ∅ then catalogFrom rest D else []

/-- Coverage of the search, including its two pruning tests. -/
private theorem catalogFrom_complete (xs : List (Finset (Fin 7)))
    {C D : Finset (Finset (Fin 7))} (hsub : C ⊆ D) (hd : D.card = 6)
    (hpair : badPairs D = ∅) (hxs : ∀ x, x ∈ D → x ∉ C → x ∈ xs) :
    D ∈ catalogFrom xs C := by
  induction xs generalizing C with
  | nil =>
      have hdsub : D ⊆ C := by
        intro x hx
        by_contra hn
        exact List.not_mem_nil (hxs x hx hn)
      have he := Subset.antisymm hsub hdsub
      subst C
      simp [catalogFrom, hd]
  | cons a rest ih =>
      simp only [catalogFrom, List.mem_append]
      by_cases ha : a ∈ D
      · apply Or.inr
        have hi : insert a C ⊆ D := insert_subset ha hsub
        have hc : (insert a C).card ≤ 6 := (card_le_card hi).trans_eq hd
        have hp : badPairs (insert a C) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro ⟨x,y⟩ hxy
          obtain ⟨hm,hbad⟩ := mem_filter.mp hxy
          obtain ⟨hx,hy⟩ := mem_product.mp hm
          have hh : (x,y) ∈ badPairs D :=
            mem_filter.mpr ⟨mem_product.mpr ⟨hi hx,hi hy⟩,hbad⟩
          simp [hpair] at hh
        rw [if_pos ⟨hc,hp⟩]
        apply ih hi
        intro x hx hn
        have hne : x ≠ a := fun he => hn (he ▸ mem_insert_self a C)
        have hn' : x ∉ C := fun hm => hn (mem_insert_of_mem hm)
        exact (List.mem_cons.mp (hxs x hx hn')).resolve_left hne
      · apply Or.inl
        apply ih hsub
        intro x hx hn
        have hne : x ≠ a := fun he => ha (he ▸ hx)
        exact (List.mem_cons.mp (hxs x hx hn)).resolve_left hne

private theorem checked_designs :
    (catalogFrom eligibleList ∅).toFinset = (univ : Finset (Fin 6)).image anchoredDesign := by
  decide +kernel

theorem fano_lines_injective : Function.Injective fanoLines := by
  suffices ∀ i j, fanoLines i = fanoLines j → i = j from this
  decide +kernel

private theorem relabeling_bijective (c : Fin 6) : Function.Bijective (relabeling c) := by
  refine Finite.injective_iff_bijective.mp ?_
  suffices ∀ i j, relabeling c i = relabeling c j → i = j from this
  revert c
  decide +kernel

private noncomputable def relabel (c : Fin 6) : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective _ (relabeling_bijective c)

private theorem relabel_fanoLines (c : Fin 6) (i : Fin 7) :
    (fanoLines i).map (relabel c).toEmbedding ∈ insert anchor (anchoredDesign c) := by
  revert c i
  decide +kernel

/-- A system of seven triples on seven points meeting pairwise in one point
has the displayed Fano incidence relation up to independent relabeling of
points and lines. -/
theorem fano_lines_normalize (L : Fin 7 → Finset (Fin 7))
    (hcard : ∀ i, (L i).card = 3)
    (hpair : ∀ i j, i ≠ j → (L i ∩ L j).card = 1) :
    ∃ p q : Equiv.Perm (Fin 7), ∀ i j, j ∈ fanoLines i ↔ q j ∈ L (p i) := by
  classical
  let e : anchor ≃ L 0 := equivOfCardEq ((by decide : anchor.card = 3).trans (hcard 0).symm)
  let q0 := e.extendSubtype
  have hq0 (j : Fin 7) : q0 j ∈ L 0 ↔ j ∈ anchor := by
    constructor
    · intro hj
      by_contra hn
      exact e.extendSubtype_not_mem _ hn hj
    · exact e.extendSubtype_mem j
  let S (i : Fin 7) := (L i).map q0.symm.toEmbedding
  have hS (i j : Fin 7) : j ∈ S i ↔ q0 j ∈ L i := by simp [S]
  have hS0 : S 0 = anchor := by
    ext j
    exact (hS _ _).trans (hq0 _)
  have hsc (i : Fin 7) : (S i).card = 3 := by simp [S, hcard]
  have hsi (i j : Fin 7) (hij : i ≠ j) : (S i ∩ S j).card = 1 := by
    rw [show S i ∩ S j = (L i ∩ L j).map q0.symm.toEmbedding by
      ext k; simp [hS], card_map, hpair _ _ hij]
  have hsinj : Function.Injective S := by
    intro i j he
    by_contra hij
    have hh := hsi i j hij
    rw [← he, inter_self, hsc] at hh
    contradiction
  let C := ((univ : Finset (Fin 7)).image S).erase anchor
  have ha : anchor ∈ (univ : Finset (Fin 7)).image S :=
    mem_image.mpr ⟨0, mem_univ _, hS0⟩
  have hCc : C.card = 6 := by
    rw [card_erase_of_mem ha, card_image_of_injective _ hsinj, card_univ, Fintype.card_fin]
  have hCel : C ⊆ eligible := by
    intro t ht
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have hi : i ≠ 0 := fun he => hne (he ▸ hS0)
    have hp := hsi i 0 hi
    rw [hS0] at hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hsc i⟩,hp⟩
  have hCpair : badPairs C = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ hab
    obtain ⟨hm,hne,hbad⟩ := mem_filter.mp hab
    obtain ⟨ha',hb'⟩ := mem_product.mp hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_erase.mp ha').2
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_erase.mp hb').2
    exact hbad (hsi _ _ (fun he => hne (congrArg S he)))
  have hcat' := catalogFrom_complete eligibleList (empty_subset C) hCc hCpair
    (fun x hx _ => List.mem_toFinset.mp (eligibleList_toFinset.symm ▸ hCel hx))
  have hcat := List.mem_toFinset.mpr hcat'
  rw [checked_designs] at hcat
  obtain ⟨c,_,hc⟩ := mem_image.mp hcat
  have hrow (i : Fin 7) :
      ∃ k : Fin 7, S k = (fanoLines i).map (relabel c).toEmbedding := by
    have hm := relabel_fanoLines c i
    rw [hc] at hm
    rcases mem_insert.mp hm with hm | hm
    · exact ⟨0,hS0.trans hm.symm⟩
    · obtain ⟨k,_,hk⟩ := mem_image.mp (mem_erase.mp hm).2
      exact ⟨k,hk⟩
  choose p hp using hrow
  have hpinj : Function.Injective p := by
    intro i j he
    apply fano_lines_injective
    apply map_injective (relabel c).toEmbedding
    rw [← hp i, ← hp j, he]
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj), (relabel c).trans q0, ?_⟩
  intro i j
  change j ∈ fanoLines i ↔ q0 (relabel c j) ∈ L (p i)
  rw [← hS, hp]
  simpa using (mem_map_equiv (s := fanoLines i) (f := relabel c) (b := relabel c j)).symm

end Det15
