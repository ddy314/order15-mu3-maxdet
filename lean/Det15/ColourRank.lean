import Det15.EqualityBoundary
import Det15.CapacityCuts

namespace Det15

open Finset
open scoped Matrix

/-- Nonsingularity of the full Gram defect forces a large principal defect
to have high rank. Each internal edge can support at most two of its rows. -/
theorem attaining_internal_edge_lower (H : Exponents 15) (ht : squaredDet H = bound)
    (s : Finset (Fin 15)) :
    s.card ≤ 7 + (internalEdges H s).card := by
  classical
  let D₀ := rowGram H - (15 : Eisenstein) • 1
  let D := D₀.map toComplex
  let U := {i : Fin 15 // i ∉ s}
  let A : Matrix s s ℂ := D.submatrix Subtype.val Subtype.val
  let q : s ⊕ U ≃ Fin 15 := Equiv.sumCompl (· ∈ s)
  let M := D.submatrix q q
  have hd : M.det ≠ 0 := by
    rw [show M.det = D.det from Matrix.det_submatrix_equiv_self _ _]
    have he : D.det = toComplex D₀.det := (RingHom.map_det toComplex.toRingHom _).symm
    rw [he]
    exact toComplex_ne_zero (gram_defect_nonsingular_of_attaining H ht)
  have he : A = M.toBlocks₁₁ := rfl
  have hd' : (Matrix.fromBlocks A M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).det ≠ 0 := by
    rwa [he, Matrix.fromBlocks_toBlocks]
  have hnull := block_kernel_finrank_le hd'
  have hnull' : Module.finrank ℂ (LinearMap.ker A.mulVecLin) ≤ 15 - s.card := by
    simpa only [U, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] using hnull
  have hdim := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hdim
  change A.rank + _ = _ at hdim
  let E := internalEdges H s
  let T := E.biUnion fun p => {p.1,p.2}
  let t : Finset s := univ.filter (fun i => i.val ∈ T)
  have htcard : t.card ≤ T.card := by
    apply card_le_card_of_injOn (fun i : s => i.val)
    · intro i hi
      exact (mem_filter.mp hi).2
    · exact Subtype.val_injective.injOn
  have hTs : T.card ≤ 2 * E.card := by
    refine card_biUnion_le.trans ?_
    have hs : (∑ p ∈ E, ({p.1,p.2} : Finset (Fin 15)).card) ≤ ∑ _p ∈ E, 2 :=
      sum_le_sum fun p _ => (card_insert_le _ _).trans (by simp)
    simpa [nsmul_eq_mul,mul_comm] using hs
  have hsupport : Function.support A.row ⊆ t := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra hn
    apply hi
    funext j
    change toComplex (D₀ i.val j.val) = 0
    by_cases he : i = j
    · subst j
      simp [D₀,Matrix.sub_apply]
    · have hh : i.val ≠ j.val := Subtype.val_injective.ne he
      have hz : rowGram H i.val j.val = 0 := by
        by_contra hnz
        apply hn
        rcases lt_or_gt_of_ne hh with h | h
        · exact mem_biUnion.mpr ⟨(i.val,j.val),
            mem_internalEdges.mpr ⟨i.property,j.property,h,hnz⟩,mem_insert_self _ _⟩
        · have hnz' : rowGram H j.val i.val ≠ 0 := by
            rwa [← rowGram_star_apply H i.val j.val,star_ne_zero]
          exact mem_biUnion.mpr ⟨(j.val,i.val),mem_internalEdges.mpr ⟨j.property,i.property,h,hnz'⟩,
            mem_insert_of_mem (mem_singleton_self _)⟩
      simp [D₀,Matrix.sub_apply,Matrix.one_apply_ne hh,hz]
  have hr := A.rank_le_card_of_support_subset t hsupport
  have hS : s.card ≤ 15 := by simpa using card_le_univ (s := s)
  change s.card ≤ 7 + E.card
  omega

private theorem attaining_colour_size_numeric (a e : ℕ) (hlo : 5 ≤ a) (hhi : a ≤ 13)
    (hbound : 3 * (a : ℤ) * (15-a) + 9 * e ≤ 105) (hr : a ≤ 7 + e) : False := by
  have he : (0 : ℤ) ≤ (e : ℤ) := Int.natCast_nonneg _
  interval_cases a <;> norm_num at hr hbound <;> omega

/-- At energy 105, the colour cut and nonsingularity at eigenvalue fifteen
force a single minority row in any matrix attaining the witness. -/
theorem attaining_105_single_minority (H : Exponents 15) (hq : energy H = 105)
    (ht : squaredDet H = bound) : ∃ h c, SingleMinority H h c := by
  classical
  let C := colourFibre H
  have hsum : ∑ c : Phase, (C c).card = 15 := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 15)))
      (t := (univ : Finset Phase)) (f := rowColour H) (fun _ _ => mem_univ _)
    simpa [C,colourFibre] using h.symm
  have hx : ∃ c, 5 ≤ (C c).card := by
    by_contra! hn
    have hh := sum_le_sum (s := (univ : Finset Phase)) (fun c _ =>
      show (C c).card ≤ 4 by have := hn c; omega)
    rw [hsum, sum_const, card_univ, show Fintype.card Phase = 3 by rfl] at hh
    norm_num at hh
  obtain ⟨c,hc⟩ := hx
  have hhi : (C c).card ≤ 15 := by simpa using card_le_univ (s := C c)
  have hnotPure : ¬ PureRows H := by
    intro hp
    obtain ⟨k,hk⟩ := pure_energy_dvd_nine H hp
    omega
  have hn15 : (C c).card ≠ 15 := by
    intro he
    have hU : C c = univ := eq_univ_of_card (C c) (by simpa using he)
    have hm (i : Fin 15) : i ∈ C c := by rw [hU]; exact mem_univ _
    exact hnotPure (fun i j => (mem_filter.mp (hm i)).2.trans (mem_filter.mp (hm j)).2.symm)
  have hbound := energy_ge_cut_add_internal H (by decide) c
  change 3 * ((C c).card : ℤ) * (15 - (C c).card) + 9 * (internalEdges H (C c)).card ≤ energy H at hbound
  have hr := attaining_internal_edge_lower H ht (C c)
  have h14 : (C c).card = 14 := by
    by_contra! hn
    have hh : (C c).card ≤ 13 := by omega
    exact attaining_colour_size_numeric _ _ hc hh (hq ▸ hbound) hr
  have hf : ((C c)ᶜ : Finset (Fin 15)).card = 1 := by rw [card_compl,Fintype.card_fin,h14]
  obtain ⟨i,hi⟩ := card_eq_one.mp hf
  refine ⟨i,c,?_,?_⟩
  · intro hz
    have hm : i ∈ (C c)ᶜ := by rw [hi]; exact mem_singleton_self _
    exact (mem_compl.mp hm) (mem_filter.mpr ⟨mem_univ _,hz⟩)
  · intro j hj
    have hm : j ∉ (C c)ᶜ := by rw [hi]; exact fun hm => hj (mem_singleton.mp hm)
    have hmj : j ∈ colourFibre H c := by
      by_contra hn
      exact hm (mem_compl.mpr hn)
    exact (mem_filter.mp hmj).2

end Det15
