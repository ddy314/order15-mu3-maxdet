import Det15.ThirteenExclusion
import Det15.FourteenSupport

namespace Det15

open Finset

private theorem single_minority_fibre_card (H : Exponents 15) {h : Fin 15} {c : Phase}
    (hs : SingleMinority H h c) : (colourFibre H c).card = 14 := by
  have he : colourFibre H c = univ.erase h := by
    ext i
    by_cases hi : i = h
    · subst i
      simp [colourFibre, hs.1]
    · simp [colourFibre, hi, hs.2 i hi]
  rw [he, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin]

private theorem exists_isolate_of_not_all_active (H : Exponents 15) (c : Phase)
    (h : ¬ ∀ i : colourFibre H c, ∃ j : colourFibre H c,
      i ≠ j ∧ rowGram H i.val j.val ≠ 0) :
    ∃ i : colourFibre H c, ∀ j : colourFibre H c, i ≠ j → rowGram H i.val j.val = 0 := by
  classical
  push Not at h
  exact h

/-- With capacity nine, the only competitive matrices left to check are
pure on both sides or have a majority isolate on both sides. The other
matrices are in the classified energy-105 branch. -/
theorem competitive_classified_or_residual_support (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (hcap : ∀ K : Exponents 15, ∀ t : Finset (Fin 15),
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram K i j = 0) → t.card ≤ 9) :
    (squaredDet H = bound ∧ energy H = 105 ∧
      ∃ r : Fin 9 × Bool, MonomialEquivalent H (attainingMatrices r)) ∨
    (PureRows H ∧ PureRows (adjointExponents H)) ∨
      ∃ c c' : Phase, (colourFibre H c).card = 14 ∧
        (colourFibre (adjointExponents H) c').card = 14 ∧
        (∃ i : colourFibre H c, ∀ j : colourFibre H c, i ≠ j → rowGram H i.val j.val = 0) ∧
        (∃ i : colourFibre (adjointExponents H) c',
          ∀ j : colourFibre (adjointExponents H) c',
          i ≠ j → rowGram (adjointExponents H) i.val j.val = 0) := by
  classical
  let K := adjointExponents H
  rcases competitive_colour_types_of_capacity_nine H ht hcap with hp | ⟨⟨h,c,hs⟩,⟨h',c',hs'⟩⟩
  · exact Or.inr (Or.inl hp)
  have ht' : bound ≤ squaredDet K := by
    change bound ≤ squaredDet (adjointExponents H)
    rwa [squaredDet_adjointExponents]
  have hc := single_minority_fibre_card H hs
  have hc' := single_minority_fibre_card K hs'
  by_cases hactive : ∀ i : colourFibre H c, ∃ j : colourFibre H c,
      i ≠ j ∧ rowGram H i.val j.val ≠ 0
  · exact Or.inl (competitive_fourteen_isolate_free_complete H ht c hc hactive)
  by_cases hactive' : ∀ i : colourFibre K c', ∃ j : colourFibre K c',
      i ≠ j ∧ rowGram K i.val j.val ≠ 0
  · obtain ⟨hd,hq,_⟩ := competitive_fourteen_isolate_free_complete K ht' c' hc' hactive'
    change squaredDet (adjointExponents H) = bound at hd
    change energy (adjointExponents H) = 105 at hq
    rw [squaredDet_adjointExponents] at hd
    rw [energy_adjoint] at hq
    exact Or.inl ⟨hd,hq,attaining_105_complete H hq hd⟩
  exact Or.inr (Or.inr ⟨c,c',hc,hc',exists_isolate_of_not_all_active H c hactive,
    exists_isolate_of_not_all_active K c' hactive'⟩)

end Det15
