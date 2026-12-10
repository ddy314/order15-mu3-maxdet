import Det15.HubEnergy
import Det15.CapacityCuts
import Det15.EqualityBoundary
import Det15.EqualityCompletion
import Det15.MatchingHub
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Det15.OrthogonalCompletion

namespace Det15

open Finset
open scoped Matrix

/-- An edge is recorded by its two endpoints. -/
private def majorityEdges (H : Exponents 15) (h : Fin 15) : Finset (Finset (Fin 15)) :=
  ((majorityPairs h).filter fun p => p.1 < p.2 ∧ rowGram H p.1 p.2 ≠ 0).image
    fun p => {p.1,p.2}

private theorem mem_majorityEdges (H : Exponents 15) (h i j : Fin 15)
    (hi : i ≠ h) (hj : j ≠ h) (hij : i ≠ j) :
    {i,j} ∈ majorityEdges H h ↔ rowGram H i j ≠ 0 := by
  classical
  constructor
  · rintro hm
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp hm
    obtain ⟨_,hlt,hne⟩ := mem_filter.mp hab
    have ha : a = i ∨ a = j := mem_insert.mp (he ▸ mem_insert_self a {b}) |>.imp_right mem_singleton.mp
    have hb : b = i ∨ b = j := mem_insert.mp (he ▸ mem_insert_of_mem (mem_singleton_self b)) |>.imp_right mem_singleton.mp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (lt_irrefl _ hlt).elim
    · exact hne
    · simpa only [rowGram_star_apply] using (star_ne_zero.mpr hne)
    · exact (lt_irrefl _ hlt).elim
  · intro hne
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_majorityPairs.mpr ⟨hi,hj,hij⟩,hlt,hne⟩,rfl⟩
    · have hne' := (star_ne_zero.mpr hne)
      rw [rowGram_star_apply] at hne'
      exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_majorityPairs.mpr ⟨hj,hi,hij.symm⟩,hlt,hne'⟩,
        pair_comm _ _⟩

private theorem majorityEdge_properties {H : Exponents 15} {h : Fin 15} {e : Finset (Fin 15)}
    (he : e ∈ majorityEdges H h) :
    ∃ i j, i ≠ h ∧ j ≠ h ∧ i ≠ j ∧ rowGram H i j ≠ 0 ∧ e = {i,j} := by
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp he
  obtain ⟨hm,_,hz⟩ := mem_filter.mp hp
  obtain ⟨hi,hj,hij⟩ := mem_majorityPairs.mp hm
  exact ⟨i,j,hi,hj,hij,hz,rfl⟩

private theorem majorityEdges_nonempty (H : Exponents 15) (h : Fin 15) :
    (majorityEdges H h).Nonempty := by
  by_contra! he
  apply no_orthogonal_fourteen_rows H h
  intro i j hi hj hij
  by_contra! hne
  have hm := (mem_majorityEdges H h i j hi hj hij).mpr hne
  simp [he] at hm

private theorem majorityEdges_card_le_of_budget (H : Exponents 15) {h : Fin 15} {c : Phase} {d : ℕ}
    (hs : SingleMinority H h c) (hQ : energy H ≤ 42 + 9*d) :
    (majorityEdges H h).card ≤ d := by
  let S := (majorityPairs h).filter fun p => rowGram H p.1 p.2 ≠ 0
  let forward := S.filter fun p => p.1 < p.2
  let backward := S.filter fun p => p.2 < p.1
  let swap : (Fin 15 × Fin 15) ≃ (Fin 15 × Fin 15) := Equiv.prodComm _ _
  have hsum : ∑ p ∈ S, (rowGram H p.1 p.2).norm = 2 * (energy H - rowEnergy H h) := by
    rw [← majority_energy_eq]
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    have hz : rowGram H p.1 p.2 = 0 := by
      by_contra! hz
      exact hn (mem_filter.mpr ⟨hp,hz⟩)
    simp [hz]
  have hmin (p) (hp : p ∈ S) : 9 ≤ (rowGram H p.1 p.2).norm := by
    obtain ⟨hm,hne⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,_⟩ := mem_majorityPairs.mp hm
    have hn := (gram_colour_arithmetic H (by decide) p.1 p.2).2
    rw [if_pos ((hs.2 p.1 h₁).trans (hs.2 p.2 h₂).symm)] at hn
    have hpos : 0 < (rowGram H p.1 p.2).norm :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun h => hne (norm_eq_zero.mp h)))
    omega
  have hsc := sum_le_sum hmin
  rw [sum_const, nsmul_eq_mul, hsum] at hsc
  have hlo := single_minority_spoke_energy_lower H hs
  have hcard : S.card ≤ 2*d := by omega
  have hpartition : forward ∪ backward = S := by
    ext p
    simp only [mem_union, forward, backward, mem_filter]
    constructor
    · exact fun he => he.elim And.left And.left
    · intro hp
      have hne := (mem_majorityPairs.mp (mem_filter.mp hp).1).2.2
      exact (lt_or_gt_of_ne hne).imp (And.intro hp) (And.intro hp)
  have hdisj : Disjoint forward backward := disjoint_left.mpr fun p h₁ h₂ =>
    (mem_filter.mp h₁).2.not_gt (mem_filter.mp h₂).2
  have hswap : forward.map swap.toEmbedding = backward := by
    ext ⟨i,j⟩
    constructor
    · intro hp
      obtain ⟨⟨a,b⟩,hp,he⟩ := mem_map.mp hp
      change (b,a) = (i,j) at he
      cases he
      obtain ⟨hS,hlt⟩ := mem_filter.mp hp
      obtain ⟨hm,hne⟩ := mem_filter.mp hS
      obtain ⟨h₁,h₂,h₃⟩ := mem_majorityPairs.mp hm
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_majorityPairs.mpr ⟨h₂,h₁,h₃.symm⟩,?_⟩,hlt⟩
      simpa only [rowGram_star_apply] using (star_ne_zero.mpr hne)
    · intro hp
      obtain ⟨hS,hlt⟩ := mem_filter.mp hp
      obtain ⟨hm,hne⟩ := mem_filter.mp hS
      obtain ⟨h₁,h₂,h₃⟩ := mem_majorityPairs.mp hm
      refine mem_map.mpr ⟨(j,i),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_majorityPairs.mpr ⟨h₂,h₁,h₃.symm⟩,?_⟩,hlt⟩,rfl⟩
      rw [← rowGram_star_apply H i j, star_ne_zero]
      exact hne
  have he : backward.card = forward.card := by rw [← hswap, card_map]
  have hsumcard := card_union_of_disjoint hdisj
  rw [hpartition, he] at hsumcard
  have hsub : ((majorityPairs h).filter fun p => p.1 < p.2 ∧ rowGram H p.1 p.2 ≠ 0) = forward := by
    ext p
    simp [S, forward, and_left_comm, and_comm]
  unfold majorityEdges
  rw [hsub]
  exact card_image_le.trans (by omega)

private theorem majorityEdges_card_le_three (H : Exponents 15) {h : Fin 15} {c : Phase}
    (hs : SingleMinority H h c) (hQ : energy H ≤ 69) :
    (majorityEdges H h).card ≤ 3 :=
  majorityEdges_card_le_of_budget H hs hQ

private theorem card_union_biUnion_le_four {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (hcard : E.card ≤ 3) (hne : E.Nonempty)
    (hsize : ∀ p ∈ E, p.card = 2)
    (hadj : ∀ p ∈ E, ∃ q ∈ E, q ≠ p ∧ (p ∩ q).Nonempty) :
    (E.biUnion id).card ≤ 4 := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨q,hq,hqp,hmeet⟩ := hadj p hp
  let S : Finset (Finset α) := {p,q}
  have hS : S ⊆ E := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · obtain rfl := mem_singleton.mp hx
      exact hq
  have hSc : S.card = 2 := by
    rw [show S = insert p {q} by rfl, card_insert_of_notMem (fun he => hqp (mem_singleton.mp he).symm)]
    rfl
  have hget : (p ∪ q).card ≤ 3 := by
    have ht := card_union_add_card_inter p q
    have ho := card_pos.mpr hmeet
    rw [hsize p hp, hsize q hq] at ht
    omega
  have htail : (E \ S).card ≤ 1 := by
    have he := card_sdiff_add_card_eq_card hS
    omega
  by_cases hmore : (E \ S).Nonempty
  · have he : (E \ S).card = 1 := by have := card_pos.mpr hmore; omega
    obtain ⟨r,hr⟩ := card_eq_one.mp he
    have hrE : r ∈ E := (mem_sdiff.mp (show r ∈ E \ S by rw [hr]; exact mem_singleton_self _)).1
    have hrS : r ∉ S := (mem_sdiff.mp (show r ∈ E \ S by rw [hr]; exact mem_singleton_self _)).2
    obtain ⟨s,hs,hsr,hint⟩ := hadj r hrE
    have hsS : s ∈ S := by
      by_contra! hsS
      have hh : s ∈ E \ S := mem_sdiff.mpr ⟨hs,hsS⟩
      rw [hr] at hh
      exact hsr (mem_singleton.mp hh)
    have hincl : s ⊆ p ∪ q := by
      rcases mem_insert.mp hsS with rfl | hs'
      · exact subset_union_left
      · obtain rfl := mem_singleton.mp hs'
        exact subset_union_right
    have hmeet' : ((p ∪ q) ∩ r).Nonempty := by
      obtain ⟨x,hx⟩ := hint
      exact ⟨x,mem_inter.mpr ⟨hincl (mem_inter.mp hx).2,(mem_inter.mp hx).1⟩⟩
    have hult := card_union_add_card_inter (p ∪ q) r
    have hlt := card_pos.mpr hmeet'
    rw [hsize r hrE] at hult
    have he' : E.biUnion id ⊆ (p ∪ q) ∪ r := by
      intro x hx
      obtain ⟨w,hw,hx⟩ := mem_biUnion.mp hx
      by_cases hwS : w ∈ S
      · apply mem_union_left
        rcases mem_insert.mp hwS with rfl | hwS
        · exact mem_union_left _ hx
        · obtain rfl := mem_singleton.mp hwS
          exact mem_union_right _ hx
      · have hmem : w ∈ E \ S := mem_sdiff.mpr ⟨hw,hwS⟩
        rw [hr] at hmem
        obtain rfl := mem_singleton.mp hmem
        exact mem_union_right _ hx
    have := card_le_card he'
    omega
  · have he : E.biUnion id ⊆ p ∪ q := by
      intro x hx
      obtain ⟨w,hw,hx⟩ := mem_biUnion.mp hx
      have hwS : w ∈ S := by by_contra! hf; exact hmore ⟨w,mem_sdiff.mpr ⟨hw,hf⟩⟩
      rcases mem_insert.mp hwS with rfl | hwS
      · exact mem_union_left _ hx
      · obtain rfl := mem_singleton.mp hwS
        exact mem_union_right _ hx
    exact (card_le_card he).trans (by omega)

private def majorityActive (H : Exponents 15) (h : Fin 15) : Finset (Fin 15) :=
  (majorityEdges H h).biUnion id

private def majorityIsolates (H : Exponents 15) (h : Fin 15) : Finset (Fin 15) :=
  (univ.erase h) \ majorityActive H h

private theorem majorityEdge_card {H : Exponents 15} {h : Fin 15} {e : Finset (Fin 15)}
    (he : e ∈ majorityEdges H h) : e.card = 2 := by
  obtain ⟨i,j,_,_,hne,_,rfl⟩ := majorityEdge_properties he
  rw [card_insert_of_notMem (fun he => hne (mem_singleton.mp he)), card_singleton]

private theorem majorityActive_subset (H : Exponents 15) (h : Fin 15) :
    majorityActive H h ⊆ univ.erase h := by
  intro i hi
  obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
  obtain ⟨a,b,ha,hb,_,_,rfl⟩ := majorityEdge_properties he
  rcases mem_insert.mp hi with rfl | hi
  · exact mem_erase.mpr ⟨ha,mem_univ _⟩
  · obtain rfl := mem_singleton.mp hi
    exact mem_erase.mpr ⟨hb,mem_univ _⟩

private theorem isolates_card_eq (H : Exponents 15) (h : Fin 15) :
    (majorityIsolates H h).card + (majorityActive H h).card = 14 := by
  unfold majorityIsolates
  rw [card_sdiff_add_card_eq_card (majorityActive_subset H h), card_erase_of_mem (mem_univ h),
    card_univ, Fintype.card_fin]

private theorem isolates_card_ge_eight (H : Exponents 15) {h : Fin 15} {c : Phase}
    (hs : SingleMinority H h c) (hQ : energy H ≤ 69) : 8 ≤ (majorityIsolates H h).card := by
  have hl := card_biUnion_le (s := majorityEdges H h) (t := id)
  have hsum : (∑ e ∈ majorityEdges H h, e.card) = (majorityEdges H h).card * 2 := by
    rw [sum_congr rfl (fun e he => majorityEdge_card he), sum_const]
    rfl
  change (majorityActive H h).card ≤ ∑ e ∈ majorityEdges H h, e.card at hl
  rw [hsum] at hl
  have he := isolates_card_eq H h
  have hc := majorityEdges_card_le_three H hs hQ
  omega

private theorem majority_isolate_zero (H : Exponents 15) {h k : Fin 15}
    (hk : k ∈ majorityIsolates H h) {j : Fin 15} (hj : j ≠ k) (hh : j ≠ h) :
    rowGram H k j = 0 := by
  obtain ⟨hkH,hkA⟩ := mem_sdiff.mp hk
  by_contra! hn
  apply hkA
  exact mem_biUnion.mpr ⟨{k,j},(mem_majorityEdges H h k j (mem_erase.mp hkH).1 hh hj.symm).mpr hn,
    mem_insert_self _ _⟩

private theorem defect_rank_ge_two (H : Exponents 15) (u : Finset (Fin 15))
    {a b : u} (hab : a ≠ b) (hz : rowGram H a.val b.val ≠ 0) :
    2 ≤ (((rowGram H).map toComplex).submatrix (fun i : u => i.val) (fun j : u => j.val) -
      (15 : ℂ) • 1).rank := by
  classical
  let D := ((rowGram H).map toComplex).submatrix (fun i : u => i.val) (fun j : u => j.val) -
    (15 : ℂ) • 1
  let v : Fin 2 → u := ![a,b]
  let A := D.submatrix v v
  have h15 : toComplex (15 : Eisenstein) = (15 : ℂ) := map_natCast toComplex 15
  have hd (i : u) : D i i = 0 := by
    change toComplex (rowGram H i.val i.val) - ((15 : ℂ) • (1 : Matrix u u ℂ)) i i = 0
    simp [h15]
  have he (i j : u) (hne : i ≠ j) : D i j = toComplex (rowGram H i.val j.val) := by
    change toComplex (rowGram H i.val j.val) - ((15 : ℂ) • (1 : Matrix u u ℂ)) i j = _
    simp [Matrix.one_apply_ne hne]
  have hmat : A = !![0, toComplex (rowGram H a.val b.val); toComplex (rowGram H b.val a.val), 0] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact hd a
    · exact he a b hab
    · exact he b a hab.symm
    · exact hd b
  have hnbl : rowGram H b.val a.val ≠ 0 := by
    rw [← rowGram_star_apply H a.val b.val, star_ne_zero]
    exact hz
  have hn : A.det ≠ 0 := by
    rw [hmat, Matrix.det_fin_two_of, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero (toComplex_ne_zero hz) (toComplex_ne_zero hnbl)
  have hr : A.rank = 2 := by rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin]
  have hl := Matrix.rank_submatrix_le D v v
  change A.rank ≤ D.rank at hl
  rwa [hr] at hl

private theorem majority_cut_frame (H : Exponents 15) {h h' : Fin 15}
    (u : Finset (Fin 15)) (hh : h ∉ u)
    (hiso : (majorityIsolates H h).Nonempty)
    (hiso' : (majorityIsolates (adjointExponents H) h').Nonempty)
    (hu : ∀ e ∈ majorityEdges H h, (e ∩ u).Nonempty → e ⊆ u)
    (he : ∃ e ∈ majorityEdges H h, e ⊆ u) :
    (u.card+1) * (majorityIsolates (adjointExponents H) h').card ≤ 15 * (u.card - 2 + 1) := by
  obtain ⟨i₀,hi₀⟩ := hiso
  let r := majorityIsolates (adjointExponents H) h'
  have hh' : h' ∉ r := fun hmem => (mem_erase.mp (mem_sdiff.mp hmem).1).1 rfl
  have hz (i) (hi : i ∈ u) (k) (hk : k ∉ u) (hkh : k ≠ h) : rowGram H i k = 0 := by
    have hik : i ≠ k := fun he => hk (he ▸ hi)
    by_contra! hn
    have he := (mem_majorityEdges H h i k (fun he => hh (he ▸ hi)) hkh hik).mpr hn
    exact hk (hu {i,k} he ⟨i,mem_inter.mpr ⟨mem_insert_self _ _,hi⟩⟩
      (mem_insert_of_mem (mem_singleton_self _)))
  have hcol (j) (hj : j ∈ r) (k) (hkj : k ≠ j) (hkh : k ≠ h') : columnGram H k j = 0 := by
    rw [← rowGram_adjointExponents, ← rowGram_star_apply (adjointExponents H) j k,
      majority_isolate_zero (adjointExponents H) hj hkj hkh, star_zero]
  have hb := hub_isolates_frame_bound H u r hh hh' hiso' hz
    (fun _ => majority_isolate_zero H hi₀) hcol
  obtain ⟨e,he,hes⟩ := he
  obtain ⟨a,b,_,_,hab,hzab,rfl⟩ := majorityEdge_properties he
  have h₂ := defect_rank_ge_two H u
    (a := ⟨a,hes (mem_insert_self _ _)⟩) (b := ⟨b,hes (mem_insert_of_mem (mem_singleton_self _))⟩)
    (fun h => hab (congrArg Subtype.val h)) hzab
  dsimp only at hb
  change (u.card+1) * (majorityIsolates (adjointExponents H) h').card ≤ _ at hb
  exact hb.trans (by omega)

/-- In both one-minority orientations, a support of at most three edges is
incompatible with the isolate rank bound. -/
private theorem mixed_both_energy_gt_69 (H : Exponents 15)
    {h h' : Fin 15} {c c' : Phase}
    (hs : SingleMinority H h c) (hs' : SingleMinority (adjointExponents H) h' c')
    (hQ : energy H ≤ 69) : False := by
  have hadj : adjointExponents (adjointExponents H) = H := Matrix.ext fun _ _ => neg_neg _
  have h8 := isolates_card_ge_eight H hs hQ
  have h8' := isolates_card_ge_eight (adjointExponents H) hs' (by rwa [energy_adjoint])
  have no_single (K : Exponents 15) (x y : Fin 15)
      (h₈ : 8 ≤ (majorityIsolates K x).card)
      (h₈' : 8 ≤ (majorityIsolates (adjointExponents K) y).card)
      (e) (he : e ∈ majorityEdges K x) :
      ∃ f ∈ majorityEdges K x, f ≠ e ∧ (e ∩ f).Nonempty := by
    by_contra! hn
    have hec := majorityEdge_card he
    have hx : x ∉ e := fun hx => (mem_erase.mp (majorityActive_subset K x
      (mem_biUnion.mpr ⟨e,he,hx⟩))).1 rfl
    have hcut (f) (hf : f ∈ majorityEdges K x) (hm : (f ∩ e).Nonempty) : f ⊆ e := by
      by_cases hf' : f = e
      · subst f; exact subset_rfl
      · rw [inter_comm, hn f hf hf'] at hm
        exact (not_nonempty_empty hm).elim
    have heframe := majority_cut_frame K (h' := y) e hx (card_pos.mp (by omega))
      (card_pos.mp (by omega)) hcut ⟨e,he,subset_rfl⟩
    rw [hec] at heframe
    omega
  have h₄ : (majorityActive H h).card ≤ 4 :=
    card_union_biUnion_le_four _ (majorityEdges_card_le_three H hs hQ) (majorityEdges_nonempty H h)
      (fun _ => majorityEdge_card) (no_single H h h' h8 h8')
  have h₄' : (majorityActive (adjointExponents H) h').card ≤ 4 :=
    card_union_biUnion_le_four _ (majorityEdges_card_le_three _ hs' (by rwa [energy_adjoint]))
      (majorityEdges_nonempty _ _) (fun _ => majorityEdge_card)
      (no_single (adjointExponents H) h' h h8' (by rwa [hadj]))
  let u := majorityActive H h
  have hh : h ∉ u := fun hh => (mem_erase.mp (majorityActive_subset H h hh)).1 rfl
  have he (e) (he : e ∈ majorityEdges H h) : e ⊆ u := fun k hk => mem_biUnion.mpr ⟨e,he,hk⟩
  obtain ⟨e,heE⟩ := majorityEdges_nonempty H h
  have hsize := (card_le_card (he e heE))
  rw [majorityEdge_card heE] at hsize
  have h10 := isolates_card_eq (adjointExponents H) h'
  have h10' : 10 ≤ (majorityIsolates (adjointExponents H) h').card := by omega
  have hb := majority_cut_frame H (h' := h') u hh (card_pos.mp (by omega)) (card_pos.mp (by omega))
    (fun e heE _ => he e heE) ⟨e,heE,he e heE⟩
  change u.card ≤ 4 at h₄
  have hc : u.card = 2 ∨ u.card = 3 ∨ u.card = 4 := by omega
  rcases hc with hc | hc | hc <;> rw [hc] at hb <;> omega

/-- All order-15 third-root matrices have energy at least 72. -/
theorem energy_at_least_72 (H : Exponents 15) : 72 ≤ energy H := by
  by_contra! hlow
  rcases energy_residues H with hm | hm
  · exact (not_lt_of_ge (energy_mod_nine_zero_at_least_72 H hm)) hlow
  have single (K : Exponents 15) (he : energy K = energy H) :
      ∃ h c, SingleMinority K h c := by
    rcases small_energy_pure_or_single_minority K (by omega) with hp | hs
    · obtain ⟨k,hk⟩ := pure_energy_dvd_nine K hp
      omega
    · exact hs
  obtain ⟨h,c,hs⟩ := single H rfl
  obtain ⟨h',c',hs'⟩ := single (adjointExponents H) (energy_adjoint H)
  exact mixed_both_energy_gt_69 H hs hs' (by omega)

private theorem majority_cover_ge_five (H : Exponents 15) (h : Fin 15) (S : Finset (Fin 15))
    (hcap : ∀ t : Finset (Fin 15), (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram H i j = 0) →
      t.card ≤ 9)
    (hc : ∀ e ∈ majorityEdges H h, (e ∩ S).Nonempty) :
    5 ≤ S.card := by
  let R := (univ.erase h) \ S
  have horth : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → rowGram H i j = 0 := by
    intro i hi j hj hij
    by_contra hn
    obtain ⟨hiH,hiS⟩ := mem_sdiff.mp hi
    obtain ⟨hjH,hjS⟩ := mem_sdiff.mp hj
    have hE := (mem_majorityEdges H h i j (mem_erase.mp hiH).1 (mem_erase.mp hjH).1 hij).mpr hn
    obtain ⟨v,hv⟩ := hc _ hE
    rcases mem_insert.mp (mem_inter.mp hv).1 with rfl | hv'
    · exact hiS (mem_inter.mp hv).2
    · obtain rfl := mem_singleton.mp hv'
      exact hjS (mem_inter.mp hv).2
  have hR := hcap R horth
  have hS := card_sdiff_add_card_inter (univ.erase h : Finset (Fin 15)) S
  have hh : ((univ.erase h) : Finset (Fin 15)).card = 14 := by simp
  change R.card + ((univ.erase h : Finset (Fin 15)) ∩ S).card = _ at hS
  have hle := card_le_card (inter_subset_right (s₁ := univ.erase h) (s₂ := S))
  omega

private theorem majority_edges_are_matching (H : Exponents 15) (h : Fin 15)
    (hcap : ∀ t : Finset (Fin 15), (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram H i j = 0) →
      t.card ≤ 9)
    (hb : (majorityEdges H h).card ≤ 5) :
    (majorityEdges H h).card = 5 ∧
      (↑(majorityEdges H h) : Set (Finset (Fin 15))).PairwiseDisjoint id := by
  classical
  let E := majorityEdges H h
  have hx (e) : e ∈ E → ∃ i, i ∈ e := by
    intro he
    obtain ⟨i,j,_,_,_,_,rfl⟩ := majorityEdge_properties he
    exact ⟨i,mem_insert_self _ _⟩
  let pick (e : Finset (Fin 15)) := if hE : e ∈ E then Classical.choose (hx e hE) else h
  have hp (e) (he : e ∈ E) : pick e ∈ e := by
    simpa only [pick, dif_pos he] using Classical.choose_spec (hx e he)
  have hc : 5 ≤ (E.image pick).card := by
    apply majority_cover_ge_five H h _ hcap
    intro e he
    exact ⟨pick e, mem_inter.mpr ⟨hp e he, mem_image_of_mem _ he⟩⟩
  have hi := card_image_le (s := E) (f := pick)
  have h5 : E.card = 5 := by change E.card ≤ 5 at hb; omega
  refine ⟨h5, ?_⟩
  intro e he g hg heg
  apply disjoint_left.mpr
  intro i hie hig
  let S := insert i ((E \ {e,g}).image pick)
  have hle : S.card ≤ 4 := by
    have hpair : ({e,g} : Finset (Finset (Fin 15))).card = 2 := by
      rw [card_insert_of_notMem (fun hm => heg (mem_singleton.mp hm)), card_singleton]
    have hsub : ({e,g} : Finset (Finset (Fin 15))) ⊆ E := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact he
      · obtain rfl := mem_singleton.mp ha
        exact hg
    have hrest := card_sdiff_add_card_eq_card hsub
    have hi := card_image_le (s := E \ {e,g}) (f := pick)
    have hx := card_insert_le i ((E \ {e,g}).image pick)
    change S.card ≤ _ at hx
    omega
  have hs := majority_cover_ge_five H h S hcap (by
    intro a ha
    by_cases hae : a = e
    · subst a
      exact ⟨i, mem_inter.mpr ⟨hie, mem_insert_self _ _⟩⟩
    by_cases hag : a = g
    · subst a
      exact ⟨i, mem_inter.mpr ⟨hig, mem_insert_self _ _⟩⟩
    have hr : a ∈ E \ {e,g} := mem_sdiff.mpr ⟨ha, by simp [hae,hag]⟩
    exact ⟨pick a, mem_inter.mpr ⟨hp a ha, mem_insert_of_mem (mem_image_of_mem _ hr)⟩⟩)
  omega

private theorem matching_active_rank (H : Exponents 15) (h : Fin 15)
    (hm : (↑(majorityEdges H h) : Set (Finset (Fin 15))).PairwiseDisjoint id) :
    let u := majorityActive H h
    (((rowGram H).map toComplex).submatrix (fun i : u => i.val) (fun j : u => j.val) -
      (15 : ℂ) • 1).rank = u.card := by
  classical
  dsimp only
  let u := majorityActive H h
  let T := ((rowGram H).map toComplex).submatrix (fun i : u => i.val) (fun j : u => j.val) -
    (15 : ℂ) • 1
  have hdiag (i : u) : T i i = 0 := by
    have ht : toComplex (15 : Eisenstein) = 15 := map_natCast toComplex 15
    simp [T, Matrix.sub_apply, ht]
  have hoff (i j : u) (hn : i ≠ j) : T i j = toComplex (rowGram H i.val j.val) := by
    simp [T, Matrix.sub_apply, Matrix.one_apply_ne hn]
  have hrow (i : u) : ∃ j : u, i ≠ j ∧ rowGram H i.val j.val ≠ 0 ∧
      ∀ k : u, k ≠ i → k ≠ j → rowGram H i.val k.val = 0 := by
    obtain ⟨e,he,hi⟩ := mem_biUnion.mp i.property
    obtain ⟨a,b,ha,hb,hab,hn,rfl⟩ := majorityEdge_properties he
    have hfinish (j : u) (heq : ({i.val,j.val} : Finset (Fin 15)) = {a,b}) :
        ∀ k : u, k ≠ i → k ≠ j → rowGram H i.val k.val = 0 := by
      intro k hki hkj
      by_contra hn
      have hm' := (mem_majorityEdges H h i.val k.val
        (mem_erase.mp (majorityActive_subset H h i.property)).1
        (mem_erase.mp (majorityActive_subset H h k.property)).1
        (Subtype.val_injective.ne hki.symm)).mpr hn
      have hnE : ({a,b} : Finset (Fin 15)) ≠ {i.val,k.val} := by
        intro hh
        have hx : k.val ∈ ({i.val,j.val} : Finset (Fin 15)) := by
          rw [heq, hh]
          simp
        rcases mem_insert.mp hx with h0 | h0
        · exact hki (Subtype.ext h0)
        · exact hkj (Subtype.ext (mem_singleton.mp h0))
      exact (disjoint_left.mp (hm he hm' hnE)) hi (mem_insert_self _ _)
    let aa : u := ⟨a,mem_biUnion.mpr ⟨{a,b},he,mem_insert_self _ _⟩⟩
    let bb : u := ⟨b,mem_biUnion.mpr ⟨{a,b},he,mem_insert_of_mem (mem_singleton_self _)⟩⟩
    rcases mem_insert.mp hi with hi' | hi'
    · have heq : i = aa := Subtype.ext hi'
      subst i
      have hne : aa ≠ bb := fun hh => hab (congrArg Subtype.val hh)
      exact ⟨bb,hne,hn,hfinish bb rfl⟩
    · have heq : i = bb := Subtype.ext (mem_singleton.mp hi')
      subst i
      have hne : bb ≠ aa := fun hh => hab (congrArg Subtype.val hh).symm
      have hn' : rowGram H b a ≠ 0 := by
        rw [← rowGram_star_apply, star_ne_zero]
        exact hn
      exact ⟨aa,hne,hn',hfinish aa (pair_comm _ _)⟩
  have hdet : T.det ≠ 0 := by
    intro hdet
    obtain ⟨v,hv,hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    apply hv
    funext j
    obtain ⟨i,hji,hjiNZ,_⟩ := hrow j
    obtain ⟨k,hik,hikNZ,hrest⟩ := hrow i
    have hijNZ : rowGram H i.val j.val ≠ 0 := by
      rw [← rowGram_star_apply, star_ne_zero]
      exact hjiNZ
    have hjk : j = k := by
      by_contra hn
      exact hijNZ (hrest j hji hn)
    subst k
    have hh : T i j * v j = 0 := by
      have h := congr_fun hTv i
      change (∑ k, T i k * v k) = 0 at h
      rw [sum_eq_single j] at h
      · exact h
      · intro k _ hn
        by_cases hki : k = i
        · subst k
          simp [hdiag]
        · rw [hoff i k (fun h => hki h.symm), hrest k hki hn, map_zero, zero_mul]
      · simp
    exact (mul_eq_zero.mp hh).resolve_left (by rw [hoff i j hji.symm]; exact toComplex_ne_zero hijNZ)
  change T.rank = _
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_coe]

/-- Capacity nine and the two-sided hub frame exclude the first mixed shell
after the capacity cutoff. -/
theorem mixed_energy_ne_87_of_capacity_nine (H : Exponents 15)
    (hcap : ∀ K : Exponents 15, ∀ t : Finset (Fin 15),
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram K i j = 0) → t.card ≤ 9) :
    energy H ≠ 87 := by
  intro hQ
  let H' := adjointExponents H
  have hQ' : energy H' = 87 := (energy_adjoint H).trans hQ
  have hsingle (K : Exponents 15) (he : energy K = 87) : ∃ h c, SingleMinority K h c := by
    have hn : ¬ PureRows K := by
      intro hp
      obtain ⟨k,hk⟩ := pure_energy_dvd_nine K hp
      omega
    exact (mixed_energy_of_capacity_nine K (hcap K) hn (by omega)).1
  obtain ⟨h,c,hs⟩ := hsingle H hQ
  obtain ⟨h',c',hs'⟩ := hsingle H' hQ'
  have h5 (K : Exponents 15) {b : Fin 15} {c : Phase} (hs : SingleMinority K b c)
      (he : energy K = 87) :=
    majority_edges_are_matching K b (hcap K) (majorityEdges_card_le_of_budget (d := 5) K hs (by omega))
  obtain ⟨he,hm⟩ := h5 H hs hQ
  obtain ⟨he',hm'⟩ := h5 H' hs' hQ'
  have ha (K : Exponents 15) (b : Fin 15) (he : (majorityEdges K b).card = 5)
      (hm : (↑(majorityEdges K b) : Set (Finset (Fin 15))).PairwiseDisjoint id) :
      (majorityActive K b).card = 10 := by
    rw [majorityActive, card_biUnion hm]
    change (∑ e ∈ majorityEdges K b, e.card) = _
    rw [sum_congr rfl (fun e he => majorityEdge_card he), sum_const, nsmul_eq_mul, he]
    decide
  have hA := ha H h he hm
  have hA' := ha H' h' he' hm'
  have hr : (majorityIsolates H h).card = 4 := by have := isolates_card_eq H h; omega
  have hr' : (majorityIsolates H' h').card = 4 := by have := isolates_card_eq H' h'; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (majorityIsolates H h).card by omega)
  let u := majorityActive H h
  let r := majorityIsolates H' h'
  have hu : h ∉ u := fun hh => (mem_erase.mp (majorityActive_subset H h hh)).1 rfl
  have hh' : h' ∉ r := fun hh => (mem_erase.mp (mem_sdiff.mp hh).1).1 rfl
  have hzero (i) (hi : i ∈ u) (j) (hj : j ∉ u) (hjh : j ≠ h) : rowGram H i j = 0 := by
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    by_contra hn
    have he := (mem_majorityEdges H h i j (fun e => hu (e ▸ hi)) hjh hij).mpr hn
    exact hj (mem_biUnion.mpr ⟨{i,j},he,mem_insert_of_mem (mem_singleton_self _)⟩)
  have hc (j) (hj : j ∈ r) (k) (hkj : k ≠ j) (hkh : k ≠ h') : columnGram H k j = 0 := by
    have hh : rowGram H' j k = 0 := majority_isolate_zero H' hj hkj hkh
    change rowGram (adjointExponents H) j k = 0 at hh
    rw [← rowGram_adjointExponents, ← rowGram_star_apply, hh, star_zero]
  have hframe := hub_isolates_frame_bound H u r (i₀ := i) hu hh'
    (card_pos.mp (by change 0 < (majorityIsolates H' h').card; omega))
    hzero (fun _ => majority_isolate_zero H hi) hc
  dsimp only at hframe
  rw [matching_active_rank H h hm] at hframe
  change (u.card+1)*r.card ≤ 15*(u.card-u.card+1) at hframe
  change u.card = 10 at hA
  change r.card = 4 at hr'
  rw [hA,hr'] at hframe
  norm_num at hframe

private abbrev majorityRows (h : Fin 15) := {i : Fin 15 // i ≠ h}

private noncomputable def majorityDefect (H : Exponents 15) (h : Fin 15) :
    Matrix (majorityRows h) (majorityRows h) ℂ :=
  ((rowGram H - (15 : Eisenstein) • 1).map toComplex).submatrix Subtype.val Subtype.val

private theorem majorityDefect_diag (H : Exponents 15) (h : Fin 15) (i : majorityRows h) :
    majorityDefect H h i i = 0 := by
  change toComplex (rowGram H i.val i.val - ((15 : Eisenstein) • 1 : Matrix _ _ _) i.val i.val) = 0
  simp

private theorem majorityDefect_off (H : Exponents 15) (h : Fin 15)
    {i j : majorityRows h} (hne : i ≠ j) :
    majorityDefect H h i j = toComplex (rowGram H i.val j.val) := by
  change toComplex (rowGram H i.val j.val - ((15 : Eisenstein) • 1 : Matrix _ _ _) i.val j.val) = _
  simp [Matrix.one_apply_ne (Subtype.val_injective.ne hne)]

private theorem majorityDefect_rank_ge_thirteen (H : Exponents 15) (h : Fin 15)
    (ht : squaredDet H = bound) : 13 ≤ (majorityDefect H h).rank := by
  classical
  let A := majorityDefect H h
  let D := (rowGram H - (15 : Eisenstein) • 1).map toComplex
  let q : majorityRows h ⊕ {i : Fin 15 // ¬ i ≠ h} ≃ Fin 15 := Equiv.sumCompl (· ≠ h)
  let M := D.submatrix q q
  have hd : M.det ≠ 0 := by
    rw [show M.det = D.det from Matrix.det_submatrix_equiv_self _ _]
    change ((rowGram H - (15 : Eisenstein) • 1).map toComplex).det ≠ 0
    rw [show ((rowGram H - (15 : Eisenstein) • 1).map toComplex).det =
      toComplex (rowGram H - (15 : Eisenstein) • 1).det from
      (RingHom.map_det toComplex.toRingHom _).symm]
    exact toComplex_ne_zero (gram_defect_nonsingular_of_attaining H ht)
  have he : A = M.toBlocks₁₁ := rfl
  have hd' : (Matrix.fromBlocks A M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).det ≠ 0 := by
    rwa [he, Matrix.fromBlocks_toBlocks]
  have hn := block_kernel_finrank_le hd'
  have hc : Fintype.card {i : Fin 15 // ¬ i ≠ h} = 1 := by
    simp only [not_ne_iff, Fintype.card_subtype_eq]
  rw [hc] at hn
  have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hm : Fintype.card (majorityRows h) = 14 := by
    unfold majorityRows
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [Module.finrank_fintype_fun_eq_card, hm] at hr
  change A.rank + _ = _ at hr
  change 13 ≤ A.rank
  omega

private theorem majorityDefect_zero_row_of_isolate (H : Exponents 15) (h : Fin 15)
    (i : majorityRows h) (hi : i.val ∈ majorityIsolates H h) : (majorityDefect H h).row i = 0 := by
  funext j
  change majorityDefect H h i j = 0
  by_cases hn : i = j
  · subst j
    exact majorityDefect_diag H h i
  · rw [majorityDefect_off H h hn, majority_isolate_zero H hi (Subtype.val_injective.ne (fun he => hn he.symm)) j.property,
      map_zero]

private theorem majorityIsolates_card_le_one_of_attaining (H : Exponents 15) (h : Fin 15)
    (ht : squaredDet H = bound) : (majorityIsolates H h).card ≤ 1 := by
  classical
  let A := majorityDefect H h
  let s : Finset (majorityRows h) := univ.filter fun i => i.val ∈ majorityActive H h
  have hsupp : Function.support A.row ⊆ s := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra hn
    exact hi (majorityDefect_zero_row_of_isolate H h i
      (mem_sdiff.mpr ⟨mem_erase.mpr ⟨i.property, mem_univ _⟩, hn⟩))
  have hs : s.card = (majorityActive H h).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro _ _ _ _ he
      exact Subtype.ext he
    · intro j hj
      let i : majorityRows h := ⟨j, (mem_erase.mp (majorityActive_subset H h hj)).1⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  have hk := A.rank_le_card_of_support_subset s hsupp
  have h13 : 13 ≤ A.rank := majorityDefect_rank_ge_thirteen H h ht
  have hsum := isolates_card_eq H h
  omega

private def majorityNeighbours (H : Exponents 15) (h i : Fin 15) : Finset (Fin 15) :=
  if i = h then ∅ else (univ.erase h).filter (fun j => j ≠ i ∧ rowGram H i j ≠ 0)

private theorem mem_majorityNeighbours {H : Exponents 15} {h i j : Fin 15} :
    j ∈ majorityNeighbours H h i ↔ i ≠ h ∧ j ≠ h ∧ j ≠ i ∧ rowGram H i j ≠ 0 := by
  by_cases hi : i = h <;> simp [majorityNeighbours, hi]

private theorem majorityNeighbours_symm {H : Exponents 15} {h i j : Fin 15}
    (hj : j ∈ majorityNeighbours H h i) : i ∈ majorityNeighbours H h j := by
  obtain ⟨hi,hj,hji,hNZ⟩ := mem_majorityNeighbours.mp hj
  apply mem_majorityNeighbours.mpr
  refine ⟨hj,hi,hji.symm,?_⟩
  rwa [← rowGram_star_apply, star_ne_zero]

private theorem card_majorityNeighbours_pos_iff (H : Exponents 15) (h i : Fin 15) :
    0 < (majorityNeighbours H h i).card ↔ i ∈ majorityActive H h := by
  rw [card_pos]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨hi,hj,hji,hNZ⟩ := mem_majorityNeighbours.mp hj
    exact mem_biUnion.mpr ⟨{i,j}, (mem_majorityEdges H h i j hi hj hji.symm).mpr hNZ,
      mem_insert_self _ _⟩
  · intro hi
    obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
    obtain ⟨a,b,ha,hb,hab,hNZ,rfl⟩ := majorityEdge_properties he
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨b,mem_majorityNeighbours.mpr ⟨ha,hb,hab.symm,hNZ⟩⟩
    · obtain rfl := mem_singleton.mp hi
      exact ⟨a,majorityNeighbours_symm (mem_majorityNeighbours.mpr ⟨ha,hb,hab.symm,hNZ⟩)⟩

private theorem majority_degree_sum (H : Exponents 15) (h : Fin 15) :
    (∑ i, (majorityNeighbours H h i).card) = 2 * (majorityEdges H h).card := by
  classical
  let E := majorityEdges H h
  have hlocal (i : Fin 15) : (majorityNeighbours H h i).card = (E.filter (i ∈ ·)).card := by
    apply card_bij (fun j _ => ({i,j} : Finset (Fin 15)))
    · intro j hj
      obtain ⟨hi,hj,hji,hNZ⟩ := mem_majorityNeighbours.mp hj
      exact mem_filter.mpr ⟨(mem_majorityEdges H h i j hi hj hji.symm).mpr hNZ, mem_insert_self _ _⟩
    · intro j hj k hk he
      have hm : j ∈ ({i,k} : Finset (Fin 15)) := he ▸ mem_insert_of_mem (mem_singleton_self j)
      rcases mem_insert.mp hm with hji | hjk
      · exact ((mem_majorityNeighbours.mp hj).2.2.1 hji).elim
      · exact mem_singleton.mp hjk
    · intro e he
      obtain ⟨he,hi⟩ := mem_filter.mp he
      obtain ⟨a,b,ha,hb,hab,hNZ,rfl⟩ := majorityEdge_properties he
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨b,mem_majorityNeighbours.mpr ⟨ha,hb,hab.symm,hNZ⟩,rfl⟩
      · obtain rfl := mem_singleton.mp hi
        exact ⟨a,majorityNeighbours_symm (mem_majorityNeighbours.mpr ⟨ha,hb,hab.symm,hNZ⟩),pair_comm _ _⟩
  simp_rw [hlocal, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones]
  rw [sum_congr rfl (fun e he => majorityEdge_card he), sum_const, nsmul_eq_mul, mul_comm]
  rfl

private theorem excess_degree_sum (H : Exponents 15) (h : Fin 15) :
    (∑ i ∈ majorityActive H h, ((majorityNeighbours H h i).card - 1)) +
      (majorityActive H h).card = 2 * (majorityEdges H h).card := by
  have he (i : Fin 15) (hi : i ∈ majorityActive H h) :
      (majorityNeighbours H h i).card - 1 + 1 = (majorityNeighbours H h i).card :=
    Nat.sub_add_cancel ((card_majorityNeighbours_pos_iff H h i).mpr hi)
  have hs : ∑ i ∈ majorityActive H h, (majorityNeighbours H h i).card =
      ∑ i, (majorityNeighbours H h i).card := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hh : ¬ 0 < (majorityNeighbours H h i).card :=
      fun hpos => hi ((card_majorityNeighbours_pos_iff H h i).mp hpos)
    omega
  have heq := sum_congr rfl he
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hs, majority_degree_sum] at heq
  exact heq

private theorem rank_le_card_spanning_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : Finset ι)
    (h : ∀ i, A.row i ∈ Submodule.span ℂ (A.row '' (s : Set ι))) :
    A.rank ≤ s.card := by
  classical
  rw [A.rank_eq_finrank_span_row]
  have hspan : Submodule.span ℂ (Set.range A.row) ≤ Submodule.span ℂ (A.row '' (s : Set ι)) :=
    Submodule.span_le.mpr (by
      rintro x ⟨i,hi⟩
      rw [← hi]
      exact h i)
  refine (Submodule.finrank_mono hspan).trans ?_
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

private theorem majorityIsolates_empty_of_attaining_105 (H : Exponents 15) {h : Fin 15}
    {c : Phase} (hs : SingleMinority H h c) (hq : energy H = 105) (ht : squaredDet H = bound) :
    majorityIsolates H h = ∅ := by
  classical
  by_contra hn
  let U := majorityActive H h
  let E := majorityEdges H h
  let deg (i : Fin 15) := (majorityNeighbours H h i).card
  let a (i : Fin 15) := deg i - 1
  have hb : E.card ≤ 7 :=
    majorityEdges_card_le_of_budget (d := 7) H hs (by omega)
  have hir := majorityIsolates_card_le_one_of_attaining H h ht
  obtain ⟨i₀,hi₀⟩ := nonempty_iff_ne_empty.mpr hn
  have hi : (majorityIsolates H h).card = 1 := by
    have hpos := card_pos.mpr (show (majorityIsolates H h).Nonempty from ⟨i₀, hi₀⟩)
    omega
  have hU : U.card = 13 := by
    have hh := isolates_card_eq H h
    change (majorityIsolates H h).card + U.card = 14 at hh
    omega
  have hx : (∑ i ∈ U, a i) = 1 := by
    have hh := excess_degree_sum H h
    change (∑ i ∈ U, a i) + U.card = 2 * E.card at hh
    omega
  obtain ⟨k,hk,hkpos⟩ : ∃ k ∈ U, 0 < a k := by
    by_contra! hh
    have hz := sum_eq_zero (s := U) (f := a) (fun i hi => Nat.eq_zero_of_le_zero (hh i hi))
    rw [hx] at hz
    exact Nat.one_ne_zero hz
  have hkone : a k = 1 := by
    have hh := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hk
    omega
  have hkdeg : deg k = 2 := by
    change deg k - 1 = 1 at hkone
    omega
  have hrest (j : Fin 15) (hj : j ∈ U) (hjk : j ≠ k) : deg j = 1 := by
    have hh := sum_erase_add (s := U) a hk
    rw [hx,hkone] at hh
    have hsum : (∑ i ∈ U.erase k, a i) = 0 := by omega
    have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (a i))).mp hsum j
      (mem_erase.mpr ⟨hjk,hj⟩)
    have hp : 0 < deg j := (card_majorityNeighbours_pos_iff H h j).mpr hj
    change deg j - 1 = 0 at hzero
    omega
  obtain ⟨i,j,hij,hpair⟩ := card_eq_two.mp hkdeg
  have hni : i ∈ majorityNeighbours H h k := by rw [hpair]; simp
  have hnj : j ∈ majorityNeighbours H h k := by rw [hpair]; simp
  have hki := majorityNeighbours_symm hni
  have hkj := majorityNeighbours_symm hnj
  have hact (l : Fin 15) (hl : k ∈ majorityNeighbours H h l) : l ∈ U :=
    (card_majorityNeighbours_pos_iff H h l).mp (card_pos.mpr ⟨k,hl⟩)
  have hisingle : majorityNeighbours H h i = {k} := by
    apply Eq.symm (eq_of_subset_of_card_le (singleton_subset_iff.mpr hki) _)
    change deg i ≤ ({k} : Finset (Fin 15)).card
    rw [hrest i (hact i hki) (mem_majorityNeighbours.mp hni).2.2.1, card_singleton]
  have hjsingle : majorityNeighbours H h j = {k} := by
    apply Eq.symm (eq_of_subset_of_card_le (singleton_subset_iff.mpr hkj) _)
    change deg j ≤ ({k} : Finset (Fin 15)).card
    rw [hrest j (hact j hkj) (mem_majorityNeighbours.mp hnj).2.2.1, card_singleton]
  let A := majorityDefect H h
  let k' : majorityRows h := ⟨k,(mem_majorityNeighbours.mp hni).1⟩
  let i' : majorityRows h := ⟨i,(mem_majorityNeighbours.mp hni).2.1⟩
  let j' : majorityRows h := ⟨j,(mem_majorityNeighbours.mp hnj).2.1⟩
  let i₀' : majorityRows h := ⟨i₀,(mem_erase.mp (mem_sdiff.mp hi₀).1).1⟩
  have hi0 : i' ≠ i₀' := by
    intro he
    have him := hact i hki
    have hv : i = i₀ := congrArg Subtype.val he
    exact (mem_sdiff.mp hi₀).2 (hv ▸ him)
  have hj0 : j' ≠ i₀' := by
    intro he
    have hjm := hact j hkj
    have hv : j = i₀ := congrArg Subtype.val he
    exact (mem_sdiff.mp hi₀).2 (hv ▸ hjm)
  have hij' : i' ≠ j' := fun he => hij (congrArg Subtype.val he)
  have hrow_zero (v : majorityRows h) (hv : majorityNeighbours H h v.val = {k})
      (l : majorityRows h) (hl : l ≠ k') : A v l = 0 := by
    change majorityDefect H h v l = 0
    by_cases he : v = l
    · subst l
      exact majorityDefect_diag H h v
    · rw [majorityDefect_off H h he]
      have hG : rowGram H v.val l.val = 0 := by
        by_contra hnz
        have hj := mem_majorityNeighbours.mpr
          ⟨v.property,l.property,Subtype.val_injective.ne (fun hv => he hv.symm),hnz⟩
        rw [hv] at hj
        exact hl (Subtype.ext (mem_singleton.mp hj))
      rw [hG,map_zero]
  have hjNZ : A j' k' ≠ 0 := by
    have hne : j' ≠ k' := fun he => (mem_majorityNeighbours.mp hnj).2.2.1 (congrArg Subtype.val he)
    change majorityDefect H h j' k' ≠ 0
    rw [majorityDefect_off H h hne]
    exact toComplex_ne_zero (mem_majorityNeighbours.mp hkj).2.2.2
  have hdep : A.row i' = (A i' k' / A j' k') • A.row j' := by
    funext l
    change A i' l = (A i' k' / A j' k') * A j' l
    by_cases hl : l = k'
    · subst l
      rw [div_mul_cancel₀ _ hjNZ]
    · rw [hrow_zero i' hisingle l hl, hrow_zero j' hjsingle l hl, mul_zero]
  let S : Finset (majorityRows h) := (univ.erase i₀').erase i'
  have hjS : j' ∈ S :=
    mem_erase.mpr ⟨hij'.symm,mem_erase.mpr ⟨hj0,mem_univ _⟩⟩
  have hspan (l : majorityRows h) : A.row l ∈ Submodule.span ℂ (A.row '' (S : Set (majorityRows h))) := by
    by_cases hl : l = i₀'
    · subst l
      rw [show A.row i₀' = 0 from majorityDefect_zero_row_of_isolate H h i₀' hi₀]
      exact Submodule.zero_mem _
    by_cases hl' : l = i'
    · subst l
      rw [hdep]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j',hjS,rfl⟩)
    · exact Submodule.subset_span ⟨l,mem_erase.mpr ⟨hl',mem_erase.mpr ⟨hl,mem_univ _⟩⟩,rfl⟩
  have hsize : S.card = 12 := by
    have hcard : Fintype.card (majorityRows h) = 14 := by
      unfold majorityRows
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    change ((univ.erase i₀').erase i').card = 12
    rw [card_erase_of_mem (mem_erase.mpr ⟨hi0,mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, hcard]
  have hb := rank_le_card_spanning_rows A S hspan
  have ha : 13 ≤ A.rank := majorityDefect_rank_ge_thirteen H h ht
  omega

private theorem majority_sum_over_neighbours (H : Exponents 15) (h : Fin 15) :
    (∑ i, ∑ j ∈ majorityNeighbours H h i, (rowGram H i j).norm) =
      2 * (energy H - rowEnergy H h) := by
  let s := (univ.erase h : Finset (Fin 15))
  let f := fun i j => (rowGram H i j).norm
  have hs (i : Fin 15) (hi : i ∈ s) :
      (∑ j ∈ majorityNeighbours H h i, f i j) = ∑ j ∈ s.filter (i ≠ ·), f i j := by
    have hij : i ≠ h := (mem_erase.mp hi).1
    apply sum_subset
    · intro j hj
      obtain ⟨_,hjn,hji,_⟩ := mem_majorityNeighbours.mp hj
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hjn,mem_univ _⟩,hji.symm⟩
    · intro j hj hnot
      obtain ⟨hj,hne⟩ := mem_filter.mp hj
      have hz : rowGram H i j = 0 := by
        by_contra hNZ
        exact hnot (mem_majorityNeighbours.mpr ⟨hij,(mem_erase.mp hj).1,hne.symm,hNZ⟩)
      simp [f,hz]
  have hall :
      (∑ i, ∑ j ∈ majorityNeighbours H h i, f i j) =
        ∑ i ∈ s, ∑ j ∈ majorityNeighbours H h i, f i j := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have he : i = h := by simpa [s] using hi
    simp [he,majorityNeighbours]
  rw [hall, sum_congr rfl hs, ← majority_energy_eq H h]
  simp only [majorityPairs, sum_filter]
  exact (sum_product s s (fun p => if p.1 ≠ p.2 then f p.1 p.2 else 0)).symm

private theorem minimal_norms_of_majority_matching (H : Exponents 15) {h : Fin 15} {c : Phase}
    (hs : SingleMinority H h c) (hq : energy H = 105)
    (hd : ∀ i, i ≠ h → (majorityNeighbours H h i).card = 1) :
    (∀ i, i ≠ h → (rowGram H i h).norm = 3) ∧
    (∀ i j, j ∈ majorityNeighbours H h i → (rowGram H i j).norm = 9) := by
  have hmin (i j : Fin 15) (hj : j ∈ majorityNeighbours H h i) : 9 ≤ (rowGram H i j).norm := by
    obtain ⟨hi,hj,_,hne⟩ := mem_majorityNeighbours.mp hj
    have hm := (gram_colour_arithmetic H (by decide) i j).2
    rw [if_pos ((hs.2 i hi).trans (hs.2 j hj).symm)] at hm
    have hp := lt_of_le_of_ne (norm_nonneg (rowGram H i j))
      (fun hn => hne (norm_eq_zero.mp hn.symm))
    omega
  let a (i : Fin 15) : ℤ := ∑ j ∈ majorityNeighbours H h i, ((rowGram H i j).norm - 9)
  have ha (i : Fin 15) : 0 ≤ a i := sum_nonneg fun j hj => sub_nonneg.mpr (hmin i j hj)
  have hdeg (i : Fin 15) : ((majorityNeighbours H h i).card : ℤ) = if i = h then 0 else 1 := by
    by_cases he : i = h
    · simp [majorityNeighbours,he]
    · simp [he,hd i he]
  have hsum : ∑ i, a i = 2 * (energy H - rowEnergy H h) - 126 := by
    simp only [a,sum_sub_distrib,sum_const,nsmul_eq_mul,majority_sum_over_neighbours]
    have h9 (i : Fin 15) : ((majorityNeighbours H h i).card : ℤ) * 9 = if i = h then 0 else 9 := by
      rw [hdeg]
      split <;> simp
    simp_rw [h9]
    rw [← sum_erase_add (s := univ) _ (mem_univ h)]
    have hi : (∑ i ∈ univ.erase h, (if i = h then (0 : ℤ) else 9)) = ∑ _i ∈ univ.erase h, (9 : ℤ) :=
      sum_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
    rw [hi]
    simp
  have h42 := single_minority_spoke_energy_lower H hs
  have hnon := sum_nonneg (s := univ) (fun i _ => ha i)
  have hsp : rowEnergy H h = 42 := by omega
  have hz : ∑ i, a i = 0 := by omega
  refine ⟨?_,?_⟩
  · intro i hi
    have hv (j : Fin 15) (hj : j ∈ univ.erase h) : 0 ≤ (rowGram H h j).norm - 3 := by
      apply sub_nonneg.mpr
      exact gram_different_colours H (by decide) h j (by
        rw [hs.2 _ (mem_erase.mp hj).1]
        exact hs.1)
    have hsum0 : ∑ j ∈ univ.erase h, ((rowGram H h j).norm - 3) = 0 := by
      rw [sum_sub_distrib]
      change rowEnergy H h - (∑ _j ∈ univ.erase h, (3 : ℤ)) = 0
      simp [hsp]
    have he := (sum_eq_zero_iff_of_nonneg hv).mp hsum0 i (mem_erase.mpr ⟨hi,mem_univ _⟩)
    rw [← rowGram_star_apply H h i, QuadraticAlgebra.norm_star]
    omega
  · intro i j hj
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp hz i (mem_univ _)
    have he := (sum_eq_zero_iff_of_nonneg (fun j hj => sub_nonneg.mpr (hmin i j hj))).mp hi j hj
    omega

private def majorityHubIndex (h : Fin 15) : Fin 1 ≃ {i : Fin 15 // ¬ i ≠ h} where
  toFun _ := ⟨h, by simp⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv j := Subtype.ext (not_ne_iff.mp j.property).symm

/-- At energy 105, an attaining one-minority Gram has seven majority pairs
with unit normalized labels and minimal spokes. -/
theorem attaining_mixed_105_matching (H : Exponents 15) {h : Fin 15} {c : Phase}
    (hs : SingleMinority H h c) (hq : energy H = 105) (ht : squaredDet H = bound) :
    ∃ (p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15) (e : Fin 7 → Eisenstein)
      (z : Fin 2 × Fin 7 → Eisenstein),
      p (.inr 0) = h ∧ (∀ i, (e i).norm = 1) ∧ (∀ i, (z i).norm = 3) ∧
        (rowGram H).submatrix p p = matchingHubGram e z := by
  classical
  let U := majorityActive H h
  let E := majorityEdges H h
  let deg (i : Fin 15) := (majorityNeighbours H h i).card
  have hEmpty := majorityIsolates_empty_of_attaining_105 H hs hq ht
  have hU : U.card = 14 := by simpa [hEmpty] using isolates_card_eq H h
  have hEg : E.card ≤ 7 := majorityEdges_card_le_of_budget (d := 7) H hs (by omega)
  have hfull (i : Fin 15) (hi : i ≠ h) : i ∈ U := by
    by_contra hn
    have hm : i ∈ majorityIsolates H h := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,hn⟩
    simp [hEmpty] at hm
  have hd (i : Fin 15) (hi : i ≠ h) : (majorityNeighbours H h i).card = 1 := by
    have he := excess_degree_sum H h
    change (∑ i ∈ U, (deg i - 1)) + U.card = 2 * E.card at he
    have hzero : (∑ i ∈ U, (deg i - 1)) = 0 := by omega
    have hn := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (deg i - 1))).mp hzero i (hfull i hi)
    have hp : 0 < deg i := (card_majorityNeighbours_pos_iff H h i).mpr (hfull i hi)
    change deg i = 1
    omega
  obtain ⟨hz,he⟩ := minimal_norms_of_majority_matching H hs hq hd
  have hneigh (i : majorityRows h) : ∃ j : majorityRows h, j ≠ i ∧ majorityNeighbours H h i.val = {j.val} := by
    obtain ⟨j,hj⟩ := card_eq_one.mp (hd i.val i.property)
    have hx := mem_majorityNeighbours.mp (hj ▸ mem_singleton_self j)
    exact ⟨⟨j,hx.2.1⟩,fun e => hx.2.2.1 (congrArg Subtype.val e),hj⟩
  choose m hm hmN using hneigh
  have hmem (i : majorityRows h) : (m i).val ∈ majorityNeighbours H h i.val := by
    rw [hmN]
    simp
  have hInv : Function.Involutive m := by
    intro i
    have hh := majorityNeighbours_symm (hmem i)
    rw [hmN] at hh
    exact (Subtype.ext (mem_singleton.mp hh)).symm
  have hc : Fintype.card (majorityRows h) = 14 := by
    change Fintype.card {i : Fin 15 // i ≠ h} = 14
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  obtain ⟨q,hq⟩ := realize_pairs m hInv hm hc
  let v : Fin 2 × Fin 7 ≃ majorityRows h := (Equiv.prodComm _ _).trans q
  let p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15 :=
    (v.sumCongr (majorityHubIndex h)).trans (Equiv.sumCompl (· ≠ h))
  let z : Fin 2 × Fin 7 → Eisenstein := fun a => rowGram H (v a).val h
  have hmV (i : Fin 2) (k : Fin 7) : m (v (i,k)) = v (1-i,k) := hq k i
  have hE (k : Fin 7) : ∃ e : Eisenstein, rowGram H (v (0,k)).val (v (1,k)).val = 3*e := by
    apply (gram_colour_arithmetic H (by decide) _ _).1
    rw [hs.2 _ (v (0,k)).property, hs.2 _ (v (1,k)).property]
  choose e he' using hE
  have hpair (k : Fin 7) : (v (1,k)).val ∈ majorityNeighbours H h (v (0,k)).val := by
    have hh := hmem (v (0,k))
    rw [hmV, show (1-(0:Fin 2))=1 by decide] at hh
    exact hh
  have hunit (k : Fin 7) : (e k).norm = 1 := by
    have h := he _ _ (hpair k)
    rw [he',map_mul, show (3 : Eisenstein).norm = 9 by decide] at h
    omega
  refine ⟨p,e,z,rfl,hunit,fun i => hz _ (v i).property,?_⟩
  have hzero (i j : Fin 2) (k l : Fin 7) (hkl : k ≠ l) :
      rowGram H (v (i,k)).val (v (j,l)).val = 0 := by
    by_contra hn
    have hv : (v (j,l)).val ∈ majorityNeighbours H h (v (i,k)).val := by
      refine mem_majorityNeighbours.mpr ⟨(v (i,k)).property,(v (j,l)).property,?_,hn⟩
      exact (Subtype.val_injective.comp v.injective).ne (fun e => hkl (congrArg Prod.snd e).symm)
    rw [hmN,hmV] at hv
    exact hkl (congrArg Prod.snd ((Subtype.val_injective.comp v.injective) (mem_singleton.mp hv)).symm)
  apply Matrix.ext
  rintro (⟨i,k⟩|i) (⟨j,l⟩|j)
  · rw [matchingHubGram_apply₁₁, Matrix.blockDiagonal_apply]
    change rowGram H (v (i,k)).val (v (j,l)).val = _
    by_cases hk : k = l
    · subst l
      simp only [if_true]
      fin_cases i <;> fin_cases j
      · exact rowGram_diag H _
      · exact he' k
      · change rowGram H (v (1,k)).val (v (0,k)).val = (3 : Eisenstein) * star (e k)
        rw [← rowGram_star_apply H (v (0,k)).val (v (1,k)).val, he', star_mul, star_ofNat]
        exact mul_comm _ _
      · exact rowGram_diag H _
    · exact (hzero i j k l hk).trans (if_neg hk).symm
  · rw [matchingHubGram_apply₁₂]
    rfl
  · rw [matchingHubGram_apply₂₁]
    exact (rowGram_star_apply H _ _).symm
  · rw [matchingHubGram_apply₂₂]
    exact rowGram_diag H _

end Det15
