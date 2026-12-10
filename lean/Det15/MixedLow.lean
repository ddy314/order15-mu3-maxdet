import Det15.HubEnergy
import Det15.PrincipalMinors

namespace Det15

open Finset
open scoped Matrix

/-- Fraction-free elimination of the rows joined to the rest only at index zero. -/
private theorem det_hub_blocks {r : Type*} [Fintype r] [DecidableEq r] {m : ℕ}
    (z : r → Eisenstein) (C : Matrix (Fin (m+1)) (Fin (m+1)) Eisenstein) :
    let B : Matrix r (Fin (m+1)) Eisenstein := fun i j => if j = 0 then z i else 0
    let M := Matrix.fromBlocks ((15 : Eisenstein) • (1 : Matrix r r Eisenstein)) B Bᴴ C
    15 * M.det = 15^(Fintype.card r) *
      (15 * C.det - algebraMap ℤ Eisenstein (∑ i, (z i).norm) *
        (C.submatrix Fin.succ Fin.succ).det) := by
  classical
  dsimp only
  let B : Matrix r (Fin (m+1)) Eisenstein := fun i j => if j = 0 then z i else 0
  let D : Matrix r r Eisenstein := (15 : Eisenstein) • 1
  let M := Matrix.fromBlocks D B Bᴴ C
  let h : r ⊕ Fin (m+1) := Sum.inr 0
  let c : r ⊕ Fin (m+1) → Eisenstein :=
    Sum.elim (fun i => -star (z i)) (fun j => if j = 0 then 15 else 0)
  let s : Eisenstein := algebraMap ℤ Eisenstein (∑ i, (z i).norm)
  let f (j : Fin (m+1)) := 15 * C 0 j + if j = 0 then -s else 0
  have hL (j : r) : (∑ i, c i • M i) (Sum.inl j) = 0 := by
    simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
      c, Sum.elim_inl, Sum.elim_inr, M, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁]
    have h₁ : (∑ i, -star (z i) * D i j) = -star (z j) * 15 := by
      rw [sum_eq_single j]
      · simp [D]
      · intro i _ hij
        simp [D, Matrix.one_apply_ne hij]
      · simp
    have h₂ : (∑ i, (if i = 0 then 15 else 0) * Bᴴ i j) = 15 * star (z j) := by
      rw [sum_eq_single 0]
      · rw [Matrix.conjTranspose_apply]
        simp [B]
      · intro i _ hi
        simp [hi]
      · simp
    rw [h₁, h₂]
    ring
  have hR (j : Fin (m+1)) : (∑ i, c i • M i) (Sum.inr j) = f j := by
    simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
      c, Sum.elim_inl, Sum.elim_inr, M, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
    rw [sum_eq_single (s := (univ : Finset (Fin (m+1)))) 0]
    · by_cases hj : j = 0
      · subst j
        simp only [B, if_pos rfl, f, neg_mul, sum_neg_distrib, s, map_sum,
          QuadraticAlgebra.algebraMap_norm_eq_mul_star]
        rw [add_comm]
        congr 2
        apply sum_congr rfl
        intro i _
        exact mul_comm _ _
      · simp [B, f, hj]
    · intro i _ hi
      simp [hi]
    · simp
  have hmat : M.updateRow h (∑ i, c i • M i) =
      Matrix.fromBlocks D B 0 (C.updateRow 0 f) := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · simp [h, M, Matrix.updateRow_apply]
    · simp [h, M, Matrix.updateRow_apply]
    · by_cases hi : i = 0
      · subst i
        rw [show h = Sum.inr 0 by rfl, Matrix.updateRow_self]
        exact hL j
      · rw [Matrix.updateRow_ne (show Sum.inr i ≠ h from Sum.inr_injective.ne hi)]
        change Bᴴ i j = 0
        rw [Matrix.conjTranspose_apply]
        simp [B, hi]
    · by_cases hi : i = 0
      · subst i
        rw [show h = Sum.inr 0 by rfl, Matrix.updateRow_self, Matrix.fromBlocks_apply₂₂, Matrix.updateRow_self]
        exact hR j
      · rw [Matrix.updateRow_ne (show Sum.inr i ≠ h from Sum.inr_injective.ne hi), Matrix.fromBlocks_apply₂₂,
          Matrix.updateRow_ne hi]
        rfl
  have hf : f = (15 : Eisenstein) • C 0 + (fun j => if j = 0 then -s else 0) := rfl
  have hdet : (C.updateRow 0 f).det =
      15 * C.det - s * (C.submatrix Fin.succ Fin.succ).det := by
    rw [hf, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have hl : (C.updateRow 0 (fun j => if j = 0 then -s else 0)).det =
        -(s * (C.submatrix Fin.succ Fin.succ).det) := by
      rw [Matrix.det_succ_row_zero, sum_eq_single 0]
      · have hsub : (C.updateRow 0 (fun j => if j = 0 then -s else 0)).submatrix Fin.succ Fin.succ =
            C.submatrix Fin.succ Fin.succ := by
          apply Matrix.ext
          intro i j
          rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero i)]
        simpa using congrArg (fun A => -(s * A.det)) hsub
      · intro j _ hj
        simp [Matrix.updateRow_apply, hj]
      · simp
    rw [hl, sub_eq_add_neg]
  have hm := congrArg Matrix.det hmat
  rw [Matrix.det_updateRow_sum, Matrix.det_fromBlocks_zero₂₁, hdet] at hm
  rw [show D.det = 15 ^ Fintype.card r by simp [D]] at hm
  exact hm

private theorem majority_support_at_most_one (H : Exponents 15) {h : Fin 15} {c : Phase}
    (hs : SingleMinority H h c) (hQ : energy H ≤ 51) :
    (∀ i j, i ≠ h → j ≠ h → i ≠ j → rowGram H i j = 0) ∨
    ∃ i j, i ≠ h ∧ j ≠ h ∧ i ≠ j ∧ (rowGram H i j).norm = 9 ∧ rowEnergy H h = 42 ∧
      (∀ x y, x ≠ h → y ≠ h → x ≠ y →
        (x,y) ≠ (i,j) → (x,y) ≠ (j,i) → rowGram H x y = 0) := by
  let g (p : Fin 15 × Fin 15) := rowGram H p.1 p.2
  let S := (majorityPairs h).filter fun p => g p ≠ 0
  have hsum : ∑ p ∈ S, (g p).norm = 2 * (energy H - rowEnergy H h) := by
    rw [← majority_energy_eq]
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    have hz : g p = 0 := by by_contra! hz; exact hn (mem_filter.mpr ⟨hp,hz⟩)
    simp [hz]
  have hmin (p) (hp : p ∈ S) : 9 ≤ (g p).norm := by
    obtain ⟨hmem, hn⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,_⟩ := mem_majorityPairs.mp hmem
    have hm := (gram_colour_arithmetic H (by decide) p.1 p.2).2
    simp only [hs.2 p.1 h₁, hs.2 p.2 h₂] at hm
    have hp : 0 < (g p).norm := lt_of_le_of_ne (norm_nonneg _) fun hz => hn (norm_eq_zero.mp hz.symm)
    change (g p).norm % 9 = 0 at hm
    omega
  have hlo := single_minority_spoke_energy_lower H hs
  have hk := sum_le_sum hmin
  rw [sum_const, nsmul_eq_mul, hsum] at hk
  have hc : S.card ≤ 2 := by omega
  by_cases he : S.Nonempty
  · obtain ⟨⟨i,j⟩,hp⟩ := he
    obtain ⟨hm,hne⟩ := mem_filter.mp hp
    obtain ⟨hi,hj,hij⟩ := mem_majorityPairs.mp hm
    have hp' : (j,i) ∈ S := mem_filter.mpr ⟨mem_majorityPairs.mpr ⟨hj,hi,hij.symm⟩, by
      change rowGram H j i ≠ 0
      rw [← rowGram_star_apply H i j, star_ne_zero]
      exact hne⟩
    have hTwo : ({(i,j),(j,i)} : Finset (Fin 15 × Fin 15)) ⊆ S := by
      intro p hmem
      rcases mem_insert.mp hmem with rfl | hmem
      · exact hp
      · obtain rfl := mem_singleton.mp hmem
        exact hp'
    have hDiff : (i,j) ≠ (j,i) := fun hz => hij (congrArg Prod.fst hz)
    have hnc : (i,j) ∉ ({(j,i)} : Finset (Fin 15 × Fin 15)) := fun hp => hDiff (mem_singleton.mp hp)
    have hEq : S = {(i,j),(j,i)} := (eq_of_subset_of_card_le hTwo (by
      rw [card_insert_of_notMem hnc]
      exact hc)).symm
    have hweight := hmin (i,j) hp
    have hsym : (g (j,i)).norm = (g (i,j)).norm := by
      change (rowGram H j i).norm = (rowGram H i j).norm
      rw [← rowGram_star_apply H i j, QuadraticAlgebra.norm_star]
    rw [hEq, sum_insert (show (i,j) ∉ ({(j,i)} : Finset (Fin 15 × Fin 15)) from fun hp => hDiff (mem_singleton.mp hp)), sum_singleton, hsym] at hsum
    refine Or.inr ⟨i,j,hi,hj,hij,?_,?_,?_⟩
    · change (g (i,j)).norm = 9
      omega
    · omega
    · intro x y hx hy hxy h1 h2
      by_contra! hn
      have hp : (x,y) ∈ S := mem_filter.mpr ⟨mem_majorityPairs.mpr ⟨hx,hy,hxy⟩,hn⟩
      simp [hEq, h1, h2] at hp
  · refine Or.inl fun i j hi hj hij => ?_
    by_contra! hn
    exact he ⟨(i,j), mem_filter.mpr ⟨mem_majorityPairs.mpr ⟨hi,hj,hij⟩,hn⟩⟩

private def hubLeaves {m : ℕ} (f : Fin (m+1) ↪ Fin 15) : Finset (Fin 15) :=
  (univ.map f)ᶜ

private theorem mem_hubLeaves {m : ℕ} {f : Fin (m+1) ↪ Fin 15} {i : Fin 15} :
    i ∈ hubLeaves f ↔ i ∉ Set.range f := by
  simp [hubLeaves, Set.mem_range]

/-- An even number of leaves gives an odd five-adic valuation when the
product of their total energy and the hub-deleted minor is a unit mod five. -/
private theorem hub_leaves_norm_obstruction {m : ℕ} (H : Exponents 15)
    (f : Fin (m+1) ↪ Fin 15) (k : ℕ) (hk : (hubLeaves f).card = 2*k+2)
    (hzero : ∀ i j, i ∈ hubLeaves f → j ≠ i → j ≠ f 0 → rowGram H i j = 0)
    (hunit : ((∑ i ∈ hubLeaves f, (rowGram H i (f 0)).norm) *
      ((rowGram H).submatrix (f ∘ Fin.succ) (f ∘ Fin.succ)).det.re) % 5 ≠ 0) :
    False := by
  classical
  let r := hubLeaves f
  let e' : Fin (m+1) ≃ {i : Fin 15 // i ∉ r} :=
    (Equiv.ofInjective f f.injective).trans (Equiv.subtypeEquivRight fun i => by
      have he : i ∈ r ↔ i ∉ Set.range f := mem_hubLeaves
      simpa only [not_not] using he.not.symm)
  let e : r ⊕ Fin (m+1) ≃ Fin 15 :=
    (Equiv.sumCongr (Equiv.refl r) e').trans (Equiv.sumCompl (· ∈ r))
  have hleft (i : r) : e (Sum.inl i) = i.val := rfl
  have hright (i : Fin (m+1)) : e (Sum.inr i) = f i := rfl
  let z : r → Eisenstein := fun i => rowGram H i.val (f 0)
  let C := (rowGram H).submatrix f f
  let B : Matrix r (Fin (m+1)) Eisenstein := fun i j => if j = 0 then z i else 0
  have hB (i : r) (j : Fin (m+1)) : rowGram H i.val (f j) = B i j := by
    by_cases hj : j = 0
    · subst j
      simp [B,z]
    · have hn : f j ≠ i.val := fun he => (mem_hubLeaves.mp i.2) ⟨j,he⟩
      simp [B, hj, hzero i.val (f j) i.2 hn (f.injective.ne hj)]
  have hM : (rowGram H).submatrix e e = Matrix.fromBlocks ((15 : Eisenstein) • 1) B Bᴴ C := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · rw [Matrix.submatrix_apply, hleft, hleft, Matrix.fromBlocks_apply₁₁]
      by_cases hij : i = j
      · subst j
        simp
      · have hj : j.val ≠ i.val := fun he => hij (Subtype.ext he.symm)
        have h0 : j.val ≠ f 0 := fun he => (mem_hubLeaves.mp j.2) ⟨0,he.symm⟩
        simp [hzero i.val j.val i.2 hj h0, Matrix.one_apply_ne hij]
    · simpa only [Matrix.submatrix_apply, hleft, hright, Matrix.fromBlocks_apply₁₂] using hB i j
    · rw [Matrix.submatrix_apply, hright, hleft, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
          ← hB, rowGram_star_apply]
    · rfl
  have hd := det_hub_blocks z C
  dsimp only at hd
  change 15 * (Matrix.fromBlocks ((15 : Eisenstein) • 1) B Bᴴ C).det = _ at hd
  rw [← hM, Matrix.det_submatrix_equiv_self, det_rowGram, Fintype.card_coe, hk] at hd
  have htail : C.submatrix Fin.succ Fin.succ = (rowGram H).submatrix (f ∘ Fin.succ) (f ∘ Fin.succ) := rfl
  have hsum : ∑ i : r, (z i).norm = ∑ i ∈ hubLeaves f, (rowGram H i (f 0)).norm :=
    Finset.sum_coe_sort (hubLeaves f) (fun i => (rowGram H i (f 0)).norm)
  let T : ℤ := (∑ i ∈ hubLeaves f, (rowGram H i (f 0)).norm) *
    ((rowGram H).submatrix (f ∘ Fin.succ) (f ∘ Fin.succ)).det.re
  let a : ℤ := 15 * C.det.re - T
  have hreal (t : ℤ) (v : Eisenstein) : (algebraMap ℤ Eisenstein t * v).re = t * v.re := by
    simp [QuadraticAlgebra.re_mul]
  have he := congrArg QuadraticAlgebra.re hd
  have h15 : (15 : Eisenstein) = algebraMap ℤ Eisenstein 15 := rfl
  rw [htail, hsum, h15, ← map_pow] at he
  have hre (t : ℤ) : (algebraMap ℤ Eisenstein t).re = t := rfl
  simp only [hreal, QuadraticAlgebra.re_sub, hre] at he
  change 15 * squaredDet H = 15^(2*k+2) * a at he
  rw [show 2*k+2 = (2*k+1)+1 by omega, pow_succ, mul_right_comm, mul_comm _ (15 : ℤ)] at he
  have hn : squaredDet H = 15^(2*k+1) * a := mul_left_cancel₀ (by decide : (15 : ℤ) ≠ 0) he
  have ha : a % 5 ≠ 0 := by
    change T % 5 ≠ 0 at hunit
    dsimp [a]
    omega
  have ha' : (3^(2*k+1) * a) % 5 ≠ 0 := by
    intro hz
    have hh := (ZMod.intCast_eq_intCast_iff' (3^(2*k+1) * a) 0 5).mpr hz
    push_cast at hh
    have ht := congrArg (fun z : ZMod 5 => (2 : ZMod 5)^(2*k+1) * z) hh
    change (2 : ZMod 5)^(2*k+1) * (3^(2*k+1) * (a : ZMod 5)) = _ at ht
    rw [← mul_assoc, ← mul_pow, show (2 : ZMod 5) * 3 = 1 by decide, one_pow, one_mul, mul_zero] at ht
    exact ha ((ZMod.intCast_eq_intCast_iff' a 0 5).mp ht)
  apply no_odd_five_norm (3^(2*k+1) * a) ha' k (matrix H).det
  rw [← squaredDet, hn, ← mul_assoc, ← mul_pow]
  rfl

private theorem gram_norm_symm (H : Exponents 15) (i j : Fin 15) :
    (rowGram H i j).norm = (rowGram H j i).norm := by
  rw [← rowGram_star_apply H i j, QuadraticAlgebra.norm_star]

private theorem all_spokes_minimal (H : Exponents 15) {h : Fin 15} {c : Phase}
    (hs : SingleMinority H h c) (he : rowEnergy H h = 42)
    (i : Fin 15) (hi : i ≠ h) : (rowGram H h i).norm = 3 := by
  let s := (univ.erase h : Finset (Fin 15))
  let w (i : Fin 15) := (rowGram H h i).norm - 3
  have hn (i) (hi : i ∈ s) : 0 ≤ w i := sub_nonneg.mpr
    (gram_different_colours H (by decide) h i (by simpa [hs.2 i (mem_erase.mp hi).1] using hs.1))
  have hz : (∑ i ∈ s, w i) = 0 := by
    rw [show (∑ i ∈ s, w i) = rowEnergy H h - ∑ _i ∈ s, (3 : ℤ) from sum_sub_distrib _ _]
    simp [he, s, card_erase_of_mem (mem_univ h)]
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hz i (mem_erase.mpr ⟨hi,mem_univ _⟩))

/-- The 42 and 51 shells are impossible by the inert-prime obstruction. -/
theorem energy_at_least_60 (H : Exponents 15) : 60 ≤ energy H := by
  by_contra! hlt
  have h42 := energy_at_least_42 H
  rcases energy_residues H with hm | hm
  · have := energy_mod_nine_zero_at_least_72 H hm
    omega
  have hQ : energy H ≤ 51 := by omega
  rcases small_energy_pure_or_single_minority H (by omega) with hp | ⟨h,c,hs⟩
  · obtain ⟨a,ha⟩ := pure_energy_dvd_nine H hp
    omega
  rcases majority_support_at_most_one H hs hQ with hnone | ⟨i,j,hi,hj,hij,hn,he,honly⟩
  · let f : Fin (0+1) ↪ Fin 15 := ⟨fun _ => h, fun a b _ => Fin.ext (by omega)⟩
    have hf : hubLeaves f = univ.erase h := by
      ext l
      rw [mem_hubLeaves, mem_erase]
      have hp : (∃ i : Fin (0+1), f i = l) ↔ l = h :=
        ⟨fun ⟨_,hi⟩ => hi.symm, fun hi => ⟨0,hi.symm⟩⟩
      simp only [Set.mem_range, hp, mem_univ, and_true]
    have hr : (hubLeaves f).card = 2*6+2 := by
      rw [hf, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin]
    apply hub_leaves_norm_obstruction H f 6 hr
    · intro a b ha hba hbh
      rw [hf] at ha
      exact hnone a b (mem_erase.mp ha).1 hbh hba.symm
    · have hsum : (∑ p ∈ majorityPairs h, (rowGram H p.1 p.2).norm) = 0 := by
        apply sum_eq_zero
        rintro ⟨a,b⟩ hp
        obtain ⟨ha,hb,hab⟩ := mem_majorityPairs.mp hp
        rw [hnone a b ha hb hab, QuadraticAlgebra.norm_zero]
      rw [majority_energy_eq] at hsum
      have hsp : (∑ a ∈ hubLeaves f, (rowGram H a (f 0)).norm) = energy H := by
        rw [hf]
        change (∑ a ∈ univ.erase h, (rowGram H a h).norm) = energy H
        simp_rw [gram_norm_symm H (j := h)]
        change rowEnergy H h = energy H
        omega
      rw [hsp, Matrix.det_fin_zero, QuadraticAlgebra.re_one, mul_one]
      omega
  · let f : Fin (2+1) ↪ Fin 15 := ⟨![h,i,j], by
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals first | rfl | exact (hi hab.symm).elim | exact (hi hab).elim |
        exact (hj hab.symm).elim | exact (hj hab).elim |
        exact (hij hab.symm).elim | exact (hij hab).elim⟩
    have hmem (l : Fin 15) : l ∈ hubLeaves f ↔ l ≠ h ∧ l ≠ i ∧ l ≠ j := by
      rw [mem_hubLeaves]
      constructor
      · intro hm
        exact ⟨fun e => hm ⟨0,e.symm⟩, fun e => hm ⟨1,e.symm⟩, fun e => hm ⟨2,e.symm⟩⟩
      · rintro ⟨hh,hi',hj'⟩ ⟨a,ha⟩
        fin_cases a
        · exact hh ha.symm
        · exact hi' ha.symm
        · exact hj' ha.symm
    have hr : (hubLeaves f).card = 2*5+2 := by
      simp [hubLeaves, card_compl]
    apply hub_leaves_norm_obstruction H f 5 hr
    · intro a b ha hba hbh
      obtain ⟨hah,hai,haj⟩ := (hmem a).mp ha
      exact honly a b hah hbh hba.symm
        (fun eq => hai (congrArg Prod.fst eq)) (fun eq => haj (congrArg Prod.fst eq))
    · have hsp : (∑ a ∈ hubLeaves f, (rowGram H a (f 0)).norm) = 36 := by
        have heq (a) (ha : a ∈ hubLeaves f) : (rowGram H a (f 0)).norm = 3 :=
          (gram_norm_symm H a h).trans (all_spokes_minimal H hs he a ((hmem a).mp ha).1)
        rw [sum_congr rfl heq, sum_const, nsmul_eq_mul, hr]
        norm_num
      have hsub : (rowGram H).submatrix (f ∘ Fin.succ) (f ∘ Fin.succ) =
          !![15, rowGram H i j; star (rowGram H i j), 15] := by
        apply Matrix.ext
        intro a b
        fin_cases a <;> fin_cases b
        · exact rowGram_diag H i
        · rfl
        · exact (rowGram_star_apply H i j).symm
        · exact rowGram_diag H j
      have hc : (!![15, rowGram H i j; star (rowGram H i j), 15] :
          Matrix (Fin 2) (Fin 2) Eisenstein).det =
          algebraMap ℤ Eisenstein (225 - (rowGram H i j).norm) := by
        rw [Matrix.det_fin_two_of, map_sub, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
        rfl
      rw [hsp, hsub, hc, hn]
      decide

end Det15
