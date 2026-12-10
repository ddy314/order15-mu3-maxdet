import Det15.ComponentAssembly
import Det15.ComponentQuotient
import Det15.HubEnergy
import Det15.SpectralSupport

namespace Det15

open Finset
open scoped Matrix

theorem adjoint_twice (H : Exponents 15) : adjointExponents (adjointExponents H) = H :=
  Matrix.ext fun _ _ => neg_neg _

theorem neighbour_symm {H : Exponents 15} {i j : Fin 15} :
    j ∈ neighbours H i → i ∈ neighbours H j := by
  intro h
  obtain ⟨hne,hz⟩ := mem_neighbours.mp h
  exact mem_neighbours.mpr ⟨hne.symm, by rwa [← rowGram_star_apply H i j, star_ne_zero]⟩

theorem source_active {H : Exponents 15} {i j : Fin 15} (h : j ∈ neighbours H i) :
    i ∈ activeRows H := mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨j,h⟩⟩

theorem not_active_iff {H : Exponents 15} {i : Fin 15} :
    i ∉ activeRows H ↔ neighbours H i = ∅ := by
  simp [activeRows]

theorem active_nonempty (H : Exponents 15) : (activeRows H).Nonempty := by
  obtain ⟨i,j,hij,hz⟩ := exists_row_edge H
  exact ⟨i, source_active (mem_neighbours.mpr ⟨hij,hz⟩)⟩

theorem sum_degrees_active_energy_bound (H : Exponents 15) (hp : PureRows H) :
    9 * ((∑ i ∈ activeRows H, (neighbours H i).card : ℕ) : ℤ) ≤ 2 * energy H := by
  push_cast
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ activeRows H, rowEnergy H i :=
      sum_le_sum fun i _ => rowEnergy_ge_degree H hp i
    _ ≤ ∑ i, rowEnergy H i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    _ = _ := (sum_rowEnergy_eq_twiceEnergy H).trans (twiceEnergy_eq_two_mul H)

private theorem sum_degrees_active_le_sixteen (H : Exponents 15) (hp : PureRows H)
    (hQ : energy H ≤ 72) : (∑ i ∈ activeRows H, (neighbours H i).card) ≤ 16 := by
  have he := sum_degrees_active_energy_bound H hp
  omega

theorem degree_ge_of_opposite_active_lt (H : Exponents 15)
    {v : ℕ} (hv : (activeRows (adjointExponents H)).card ≤ v)
    {d : ℕ} (hd : (d-1)*v < 15) (i : Fin 15) (hi : i ∈ activeRows H) :
    d ≤ (neighbours H i).card := by
  by_contra! h
  have he : (neighbours H i).card ≤ d-1 := by omega
  exact (not_lt_of_ge (degree_mul_opposite_active_ge_order H i hi))
    ((Nat.mul_le_mul he hv).trans_lt hd)

theorem active_times_degree_le {H : Exponents 15} {d : ℕ}
    (h : ∀ i ∈ activeRows H, d ≤ (neighbours H i).card) :
    (activeRows H).card * d ≤ ∑ i ∈ activeRows H, (neighbours H i).card := by
  simpa using sum_le_sum h

private theorem active_ge_of_degree {H : Exponents 15} {d : ℕ}
    (hd : ∀ i ∈ activeRows H, d ≤ (neighbours H i).card) : d+1 ≤ (activeRows H).card := by
  obtain ⟨i,hi⟩ := active_nonempty H
  have hs : neighbours H i ⊆ (activeRows H).erase i := by
    intro j hj
    exact mem_erase.mpr ⟨(mem_neighbours.mp hj).1, source_active (neighbour_symm hj)⟩
  have hc := (card_le_card hs)
  rw [card_erase_of_mem hi] at hc
  have := hd i hi
  have := card_pos.mpr (active_nonempty H)
  omega

private theorem both_active_eq_five_or_eight (H : Exponents 15)
    (hp : PureRows H) (hk : PureRows (adjointExponents H)) (hQ : energy H ≤ 72)
    (hiso : (activeRows H).card < 15 ∨ (activeRows (adjointExponents H)).card < 15) :
    ((activeRows H).card = 5 ∧ (activeRows (adjointExponents H)).card = 5) ∨
      ((activeRows H).card = 8 ∧ (activeRows (adjointExponents H)).card = 8) := by
  let K := adjointExponents H
  have hK : adjointExponents K = H := adjoint_twice H
  have hQK : energy K ≤ 72 := (energy_adjoint H).trans_le hQ
  have hsumH := sum_degrees_active_le_sixteen H hp hQ
  have hsumK := sum_degrees_active_le_sixteen K hk hQK
  have h8 (A : Exponents 15) (hsum : ∑ i ∈ activeRows A, (neighbours A i).card ≤ 16)
      (hopp : (activeRows (adjointExponents A)).card < 15) : (activeRows A).card ≤ 8 := by
    have h := active_times_degree_le (degree_ge_of_opposite_active_lt A
      (v := 14) (by omega) (d := 2) (by decide))
    omega
  have h₁ : (activeRows H).card ≤ 8 ∧ (activeRows K).card ≤ 8 := by
    rcases hiso with h | h
    · have h' := h8 K hsumK (by rwa [hK])
      exact ⟨h8 H hsumH (by change (activeRows K).card < 15; omega), h'⟩
    · have h' := h8 H hsumH h
      exact ⟨h', h8 K hsumK (by rw [hK]; omega)⟩
  have small (A : Exponents 15) (hsum : ∑ i ∈ activeRows A, (neighbours A i).card ≤ 16)
      (hopp : (activeRows (adjointExponents A)).card < 8) : (activeRows A).card ≤ 5 := by
    have h := active_times_degree_le (degree_ge_of_opposite_active_lt A
      (v := 7) (by omega) (d := 3) (by decide))
    omega
  have big (A : Exponents 15) (hsum : ∑ i ∈ activeRows A, (neighbours A i).card ≤ 16)
      (hcard : (activeRows A).card ≤ 5) (hopp : (activeRows (adjointExponents A)).card ≤ 5) :
      (activeRows (adjointExponents A)).card = 5 := by
    by_contra! hn
    have h := active_ge_of_degree (degree_ge_of_opposite_active_lt A
      (v := 4) (by omega) (d := 4) (by decide))
    have hh := active_times_degree_le (degree_ge_of_opposite_active_lt A
      (v := 4) (by omega) (d := 4) (by decide))
    omega
  rcases h₁ with ⟨ha,hb⟩
  by_cases h : (activeRows H).card < 8
  · have hK5 := small K hsumK (by rwa [hK])
    have hH5 := small H hsumH (by change (activeRows K).card < 8; omega)
    have hKe := big H hsumH hH5 hK5
    have hHe := big K hsumK hK5 (by rwa [hK])
    rw [hK] at hHe
    exact Or.inl ⟨hHe,hKe⟩
  · have hK8 : (activeRows K).card = 8 := by
      by_contra! hh
      have hH5 := small H hsumH (by change (activeRows K).card < 8; omega)
      omega
    exact Or.inr ⟨by omega,hK8⟩

/-- Orthogonal rows can agree projectively in at most five columns. -/
theorem gram_ne_zero_of_agreement (H : Exponents 15) (j k : Fin 15)
    (s : Finset (Fin 15)) (hcard : 6 ≤ s.card) (c : Phase)
    (hc : ∀ l ∈ s, H j l - H k l = c) : rowGram H j k ≠ 0 := by
  intro hz
  let z := ∑ l : Fin 15, root ((H j l - H k l) - c)
  have hmul : z = rowGram H j k * star (root c) := by
    simp only [z, rowGram_apply, sum_mul, root_sub]
  have hzero : z = 0 := by rw [hmul, hz, zero_mul]
  have htr (e : Phase) : QuadraticAlgebra.trace (root e) = if e = 0 then 2 else -1 := by
    fin_cases e <;> rfl
  have hl (i : Fin 15) (hi : i ∈ s) : (2 : ℤ) ≤
      QuadraticAlgebra.trace (root ((H j i - H k i)-c)) := by rw [hc i hi, sub_self, htr, if_pos rfl]
  have hr (i : Fin 15) (_ : i ∈ sᶜ) : (-1 : ℤ) ≤
      QuadraticAlgebra.trace (root ((H j i - H k i)-c)) := by rw [htr]; split <;> omega
  have hh := add_le_add (sum_le_sum hl) (sum_le_sum hr)
  rw [sum_add_sum_compl, ← map_sum] at hh
  have hs : s.card ≤ 15 := by simpa using card_le_univ (s := s)
  simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, Int.natCast_sub hs] at hh
  change _ ≤ QuadraticAlgebra.trace z at hh
  rw [hzero, map_zero] at hh
  omega

private theorem card_dvd_three_of_triangles (H : Exponents 15) (s : Finset (Fin 15))
    (hclosed : ∀ i ∈ s, neighbours H i ⊆ s)
    (hdeg : ∀ i ∈ s, (neighbours H i).card = 2)
    (htri : ∀ i ∈ s, ∀ j ∈ neighbours H i, ∀ k ∈ neighbours H i,
      j ≠ k → k ∈ neighbours H j) : 3 ∣ s.card := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨j,k,hjk,hpair⟩ := card_eq_two.mp (hdeg i hi)
    have hij : j ∈ neighbours H i := by simp [hpair]
    have hik : k ∈ neighbours H i := by simp [hpair]
    have hji := neighbour_symm hij
    have hki := neighbour_symm hik
    have hjk' := htri i hi j hij k hik hjk
    have hkj := neighbour_symm hjk'
    have hj := hclosed i hi hij
    have hk := hclosed i hi hik
    have hnj : j ≠ i := (mem_neighbours.mp hij).1
    have hnk : k ≠ i := (mem_neighbours.mp hik).1
    have hpj : neighbours H j = {i,k} := by
      symm
      refine eq_of_subset_of_card_le (fun a ha => ?_) (by simp [hdeg j hj, hnk.symm])
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hji
      · exact hjk'
    have hpk : neighbours H k = {i,j} := by
      symm
      refine eq_of_subset_of_card_le (fun a ha => ?_) (by simp [hdeg k hk, hnj.symm])
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hki
      · exact hkj
    let t : Finset (Fin 15) := {i,j,k}
    have ht : t ⊆ s := by
      intro a ha
      simp only [t, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hk
    have htc : t.card = 3 := by simp [t, card_insert_of_notMem, hnj.symm, hnk.symm, hjk]
    have htcN (x : Fin 15) (hx : x ∈ t) : neighbours H x ⊆ t := by
      simp only [t, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [t, hpair, hpj, hpk, insert_subset_iff]
    have hproper : s \ t ⊂ s := by
      exact Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun he =>
        (mem_sdiff.mp (show i ∈ s \ t by rw [he]; exact hi)).2 (by simp [t])⟩
    have hrem : ∀ x ∈ s \ t, neighbours H x ⊆ s \ t := by
      intro x hx y hy
      obtain ⟨hxs,hxt⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨hclosed x hxs hy, ?_⟩
      exact fun hyt => hxt (htcN y hyt (neighbour_symm hy))
    have hd := ih (s \ t) hproper hrem
      (fun x hx => hdeg x (mem_sdiff.mp hx).1)
      (fun x hx => htri x (mem_sdiff.mp hx).1)
    have hsum := card_sdiff_add_card_eq_card ht
    rw [htc] at hsum
    omega
  · rw [not_nonempty_iff_eq_empty.mp hs]
    decide

private theorem no_active_eight (H : Exponents 15)
    (hcard : (activeRows H).card = 8)
    (hopp : (activeRows (adjointExponents H)).card = 8)
    (hsum : ∑ i ∈ activeRows H, (neighbours H i).card ≤ 16) : False := by
  have hge := degree_ge_of_opposite_active_lt H (v := 8) hopp.le (d := 2) (by decide)
  have hdeg (i : Fin 15) (hi : i ∈ activeRows H) : (neighbours H i).card = 2 := by
    have h := hge i hi
    have hc := card_erase_of_mem hi
    have ho := sum_le_sum (s := (activeRows H).erase i)
      (f := fun _ => (2 : ℕ)) (g := fun j => (neighbours H j).card)
      (fun j hj => hge j (mem_erase.mp hj).2)
    rw [sum_const, nsmul_eq_mul, hc, hcard] at ho
    have ht := sum_erase_add (f := fun j => (neighbours H j).card) (activeRows H) hi
    omega
  let t := (activeRows (adjointExponents H))ᶜ
  have htc : t.card = 7 := by simp [t, card_compl, hopp]
  have htri (i : Fin 15) (hi : i ∈ activeRows H) (j : Fin 15) (hj : j ∈ neighbours H i)
      (k : Fin 15) (hk : k ∈ neighbours H i) (hjk : j ≠ k) : k ∈ neighbours H j := by
    have hpair : neighbours H i = {j,k} := by
      symm
      exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hj, singleton_subset_iff.mpr hk⟩)
        (by simp [hdeg i hi, hjk])
    obtain ⟨c,hc⟩ := column_isolate_agreement H i j k hpair hjk (card_pos.mp (by omega : 0 < t.card))
      (fun x hx => not_active_iff.mp (mem_compl.mp hx))
    exact mem_neighbours.mpr ⟨hjk.symm, gram_ne_zero_of_agreement H j k t (by omega) c hc⟩
  have h := card_dvd_three_of_triangles H (activeRows H)
    (fun _ _ _ hx => source_active (neighbour_symm hx)) hdeg htri
  rw [hcard] at h
  exact (by decide : ¬ 3 ∣ (8 : ℕ)) h

/-- Restricted to any closed row set, the frame of isolated columns occupies
the kernel of the Gram defect. -/
theorem isolated_column_frame_kernel_bound (H : Exponents 15) {n r : ℕ}
    (f : Fin n ↪ Fin 15) (g : Fin r ↪ Fin 15)
    (hf : ∀ i k, k ∉ Set.range f → rowGram H (f i) k = 0)
    (hg : ∀ j, neighbours (adjointExponents H) (g j) = ∅) :
    n*r ≤ 15*(n - (((rowGram H).map toComplex).submatrix f f - (15 : ℂ) • 1).rank) := by
  let Y : Matrix (Fin 15) (Fin r) ℂ := (complexMatrix H).submatrix id g
  let X := Y.submatrix f id
  let D := ((rowGram H).map toComplex).submatrix f f - (15 : ℂ) • 1
  have hY : Yᴴ * Y = (15 : ℂ) • 1 := by
    apply Matrix.ext
    intro j k
    have he : (Yᴴ * Y) j k = toComplex (columnGram H (g j) (g k)) := by
      change ((complexMatrix H)ᴴ * complexMatrix H) (g j) (g k) = _
      rw [← complexColumnGram]
      rfl
    rw [he]
    by_cases hj : j = k
    · subst k
      rw [columnGram_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact map_natCast toComplex 15
    · rw [column_isolate_zero H (g.injective.ne hj) (hg k),
          Matrix.smul_apply, Matrix.one_apply_ne hj, smul_zero, map_zero]
  have hflat (i j) : Complex.normSq (Y i j) = 1 := complex_root_normSq (H i (g j))
  have hframe := flat_frame_rank_bound Y (a := 15) (by norm_num) hY hflat f
  simp only [Fintype.card_fin] at hframe
  have hfr : n*r ≤ 15*X.rank := by exact_mod_cast hframe
  have h15 : toComplex (15 : Eisenstein) = (15 : ℂ) := map_natCast toComplex 15
  have hD (i k) : D i k =
      toComplex (((rowGram H).submatrix f f - (15 : Eisenstein) • 1) i k) := by
    by_cases hij : i = k
    · subst k
      simp [D, Matrix.sub_apply, h15]
    · simp [D, Matrix.sub_apply, Matrix.one_apply_ne hij]
  have hDX : D * X = 0 := by
    apply Matrix.ext
    intro i j
    have ht := congr_fun (gram_defect_kernel_of_opposite_isolate H f (g j) (hg j) hf) i
    have he := congrArg toComplex ht
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero] at he
    change ∑ k, D i k * toComplex (root (H (f k) (g j))) = 0
    simpa only [hD] using he
  have hsub : LinearMap.range X.mulVecLin ≤ LinearMap.ker D.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hDX]
    exact Matrix.mulVecLin_zero
  have hle := Submodule.finrank_mono hsub
  have hdim := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  change D.rank + _ = n at hdim
  have hrank : X.rank ≤ n - D.rank := by
    change X.rank ≤ _ at hle
    omega
  exact hfr.trans (Nat.mul_le_mul_left _ hrank)

private theorem defect_rank_ge_two_of_edge (H : Exponents 15) {n : ℕ} (f : Fin n ↪ Fin 15)
    (i j : Fin n) (hne : i ≠ j) (hz : rowGram H (f i) (f j) ≠ 0) :
    2 ≤ (((rowGram H).map toComplex).submatrix f f - (15 : ℂ) • 1).rank := by
  let D := ((rowGram H).map toComplex).submatrix f f - (15 : ℂ) • 1
  let g : Fin 2 → Fin n := ![i,j]
  have h15 : toComplex (15 : Eisenstein) = (15 : ℂ) := map_natCast toComplex 15
  have hD : D.submatrix g g =
      !![0, toComplex (rowGram H (f i) (f j)); toComplex (rowGram H (f j) (f i)), 0] := by
    apply Matrix.ext
    intro i' j'
    fin_cases i' <;> fin_cases j' <;>
      simp [D, g, Matrix.sub_apply, h15, Matrix.one_apply_ne hne, Matrix.one_apply_ne hne.symm]
  have hstar : rowGram H (f j) (f i) ≠ 0 := by
    rw [← rowGram_star_apply H (f i) (f j), star_ne_zero]
    exact hz
  have hdet : (D.submatrix g g).det ≠ 0 := by
    rw [hD, Matrix.det_fin_two_of, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero (toComplex_ne_zero hz) (toComplex_ne_zero hstar)
  have hr := Matrix.rank_submatrix_le D g g
  rwa [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hr

private theorem no_active_five (H : Exponents 15)
    (hcard : (activeRows H).card = 5)
    (hopp : (activeRows (adjointExponents H)).card = 5) : False := by
  let s := activeRows H
  let t := (activeRows (adjointExponents H))ᶜ
  have ht : t.card = 10 := by simp [t, card_compl, hopp]
  let e : Fin 5 ≃ s := (Fintype.equivFinOfCardEq (by simpa [s] using hcard)).symm
  let l : Fin 10 ≃ t := (Fintype.equivFinOfCardEq (by simpa using ht)).symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  let g := l.toEmbedding.trans (Function.Embedding.subtype (· ∈ t))
  have hsurj (i : Fin 15) (hi : i ∈ s) : ∃ j, f j = i :=
    ⟨e.symm ⟨i,hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
  have hf (i : Fin 5) (k : Fin 15) (hk : k ∉ Set.range f) : rowGram H (f i) k = 0 := by
    by_contra hn
    have hne : k ≠ f i := fun he => hk ⟨i,he.symm⟩
    exact hk (hsurj _ (source_active (neighbour_symm (mem_neighbours.mpr ⟨hne,hn⟩))))
  have hg (j : Fin 10) : neighbours (adjointExponents H) (g j) = ∅ :=
    not_active_iff.mp (mem_compl.mp (l j).2)
  have hb := isolated_column_frame_kernel_bound H f g hf hg
  obtain ⟨i,j,hij,hz⟩ := exists_row_edge H
  have hji : j ∈ neighbours H i := mem_neighbours.mpr ⟨hij,hz⟩
  obtain ⟨a,ha⟩ := hsurj i (source_active hji)
  obtain ⟨b,hb'⟩ := hsurj j (source_active (neighbour_symm hji))
  have hne : a ≠ b := by
    intro he
    exact hij (hb'.symm.trans ((congrArg f he).symm.trans ha))
  have hr := defect_rank_ge_two_of_edge H f a b hne (by rwa [ha,hb'])
  omega

/-- When both colourings are pure and either Gram has an isolate, the energy
is strictly greater than 72. -/
theorem pure_pure_energy_gt_72_of_isolate (H : Exponents 15)
    (hr : PureRows H) (hc : PureRows (adjointExponents H))
    (hiso : (activeRows H).card < 15 ∨ (activeRows (adjointExponents H)).card < 15) :
    72 < energy H := by
  by_contra! hQ
  rcases both_active_eq_five_or_eight H hr hc hQ hiso with h | h
  · exact no_active_five H h.1 h.2
  · exact no_active_eight H h.1 h.2 (sum_degrees_active_le_sixteen H hr hQ)

theorem weight_eq_energy_of_normalization (H : Exponents 15) (A : ComponentMatrix 15)
    (ha : Aᴴ = A) (hscale : rowGram H = (3 : Eisenstein) • A) :
    energy H = 9 * componentWeight A := by
  have hE : (∑ i, ∑ j ∈ univ.erase i, (rowGram H i j).norm) = 2 * energy H :=
    (sum_rowEnergy_eq_twiceEnergy H).trans (twiceEnergy_eq_two_mul H)
  have hscale' (i j : Fin 15) : rowGram H i j = 3 * A i j :=
    congr_fun (congr_fun hscale i) j
  simp_rw [hscale', map_mul, show (3 : Eisenstein).norm = 9 by decide,
    ← mul_sum, ordered_component_weight A ha] at hE
  omega

theorem minimal_weight_of_connected {n : ℕ} (A : ComponentMatrix n)
    (hs : ∀ i j, A j i = star (A i j)) (hc : (componentSupport A hs).Connected) :
    (n : ℤ) ≤ componentWeight A + 1 := by
  obtain ⟨p,hp⟩ := exists_connected_order _ hc
  have h := component_order_le_weight_add_one (A.submatrix p p) (fun j hj => by
    obtain ⟨i,hi,hij⟩ := hp j hj
    exact ⟨i,hi,hij.2⟩)
  rwa [componentWeight_perm A (Matrix.ext fun i j => (hs j i).symm)] at h

set_option maxRecDepth 8192 in
private theorem size_two_determinant_check :
    (componentCatalogueWithBudget 8 2).all
      (fun A => decide (componentWeight A = 1 → exactDet A = 24)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem size_three_determinant_check :
    (componentCatalogueWithBudget 8 3).all
      (fun A => decide (componentWeight A = 2 → exactDet A = 115)) = true := by
  decide +kernel

private theorem minimal_small_block_det (H : Exponents 15) (h : bound ≤ squaredDet H)
    (hQ : energy H = 72) (hp : PureRows H) {n : ℕ} (hn : n = 2 ∨ n = 3)
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n)
    (hd : ∀ i, A i i = 5) (hs : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hc : (componentSupport A hs).Connected) (hw : componentWeight A = (n : ℤ)-1) :
    A.det = if n = 2 then 24 else 115 := by
  obtain ⟨p,s,hs',hC⟩ := gram_component_in_budget_catalogue_inclusive H h (by omega) (by omega)
    8 (by omega) f A hd hs hscale (fun i j => hp (f i) (f j)) hc
  let C := switchComponent (A.submatrix p p) s
  have hw' : componentWeight C = (n : ℤ)-1 := by
    simpa only [C, switch_preserves_weight _ _ hs',
      componentWeight_perm A (Matrix.ext fun i j => (hs j i).symm)] using hw
  have hdet : C.det = A.det := by
    simp only [C, switch_preserves_det _ _ hs', Matrix.det_submatrix_equiv_self]
  rw [← hdet, ← exactDet_eq_det]
  rcases hn with rfl | rfl
  · exact (of_decide_eq_true (List.all_eq_true.mp size_two_determinant_check C hC)) hw'
  · exact (of_decide_eq_true (List.all_eq_true.mp size_three_determinant_check C hC)) hw'

private theorem component_sizes_at_weight_eight {k : ℕ} (sizes : Fin k → ℕ)
    (w : Fin k → ℤ) (hs : ∑ c, sizes c = 15) (hw : ∑ c, w c = 8)
    (hmin : ∀ c, 2 ≤ sizes c) (hwt : ∀ c, (sizes c : ℤ) ≤ w c+1) :
    k = 7 ∧ (∀ c, w c = (sizes c : ℤ)-1) ∧
      ∃ c : Fin k, sizes c = 3 ∧ ∀ d, d ≠ c → sizes d = 2 := by
  have hlow := sum_le_sum (s := (univ : Finset (Fin k))) (fun c _ => hmin c)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, hs] at hlow
  have hu := sum_le_sum (s := (univ : Finset (Fin k))) (fun c _ => hwt c)
  rw [sum_add_distrib, hw] at hu
  have hcast := congrArg (fun x : ℕ => (x : ℤ)) hs
  push_cast at hcast
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hu
  change (∑ i, (sizes i : ℤ)) ≤ 8 + (k : ℤ) at hu
  have hk : k = 7 := by omega
  refine ⟨hk, ?_, ?_⟩
  · have hN (c : Fin k) : 0 ≤ w c + 1 - (sizes c : ℤ) := by have := hwt c; omega
    have hsum : ∑ c, (w c + 1 - (sizes c : ℤ)) = 0 := by
      rw [sum_sub_distrib, sum_add_distrib, hw, hcast]
      simp [hk]
    intro c
    have hh := (sum_eq_zero_iff_of_nonneg (fun c _ => hN c)).mp hsum c (mem_univ _)
    omega
  · have he (c : Fin k) : sizes c ≤ 3 := by
      have htail := sum_le_sum (s := (univ : Finset (Fin k)).erase c) (fun d _ => hmin d)
      rw [sum_const, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at htail
      have hsum := sum_erase_add (s := univ) sizes (mem_univ c)
      omega
    have he' : ∃ c, sizes c = 3 := by
      by_contra! hnone
      have heq (c : Fin k) : sizes c = 2 := by have := hnone c; have := hmin c; have := he c; omega
      simp [heq, hk] at hs
    obtain ⟨c,hc⟩ := he'
    refine ⟨c,hc,fun d hd => ?_⟩
    have hdmem : d ∈ (univ : Finset (Fin k)).erase c := mem_erase.mpr ⟨hd,mem_univ _⟩
    have htail := sum_le_sum (s := ((univ : Finset (Fin k)).erase c).erase d) (fun i _ => hmin i)
    rw [sum_const, card_erase_of_mem hdmem, card_erase_of_mem (mem_univ c), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at htail
    have hsum₁ := sum_erase_add (s := univ) sizes (mem_univ c)
    have hsum₂ := sum_erase_add _ sizes hdmem
    have := hmin d
    omega

/-- An isolate-free pure Gram at energy 72 has weighted support consisting
of a unit path of order three and six unit pairs, forcing odd five-valuation. -/
theorem pure_energy_seventytwo_isolate_free_excluded (H : Exponents 15)
    (hp : PureRows H) (hq : energy H = 72) (h : bound ≤ squaredDet H)
    (hact : (activeRows H).card = 15) : False := by
  obtain ⟨A,hd,hs,hscale⟩ := same_colour_component_normalization H (Function.Embedding.refl _)
    (fun i j => hp i j)
  change rowGram H = (3 : Eisenstein) • A at hscale
  have ha : Aᴴ = A := Matrix.ext fun i j => (hs j i).symm
  have hq' := weight_eq_energy_of_normalization H A ha hscale
  have hwt : componentWeight A = 8 := by omega
  obtain ⟨k,sz,e,hsize,hzero,hconnected⟩ := exists_component_partition A hs
  let f (c : Fin k) : Fin (sz c) ↪ Fin 15 := ⟨fun i => e ⟨c,i⟩,
    fun i j he => by simpa using e.injective he⟩
  let B (c : Fin k) := A.submatrix (f c) (f c)
  have hstar (c : Fin k) (i j : Fin (sz c)) : B c j i = star (B c i j) :=
    hs (f c i) (f c j)
  have hconn (c : Fin k) : (componentSupport (B c) (hstar c)).Connected := hconnected c
  have hmin (c : Fin k) : 2 ≤ sz c := by
    have hn := (hconn c).nonempty
    obtain ⟨i⟩ := hn
    have huniv : activeRows H = univ := eq_univ_of_card _ (by simpa using hact)
    have hm : f c i ∈ activeRows H := by rw [huniv]; exact mem_univ _
    obtain ⟨j,hj⟩ := card_pos.mp (mem_filter.mp hm).2
    obtain ⟨hne,hz⟩ := mem_neighbours.mp hj
    obtain ⟨⟨d,j'⟩,rfl⟩ := e.surjective j
    have heq : c = d := by
      by_contra hcd
      apply hz
      rw [hscale]
      change 3 * A (e ⟨c,i⟩) (e ⟨d,j'⟩) = 0
      rw [hzero _ _ hcd, mul_zero]
    subst d
    have hij : j' ≠ i := fun he => hne (he ▸ rfl)
    have ho : 1 < Fintype.card (Fin (sz c)) := Fintype.one_lt_card_iff.mpr ⟨j',i,hij⟩
    rw [Fintype.card_fin] at ho
    omega
  have hsumW : ∑ c, componentWeight (B c) = 8 :=
    (weight_eq_sum_componentBlocks A hs e hzero).symm.trans hwt
  obtain ⟨hk,heq,c,hc,hrest⟩ := component_sizes_at_weight_eight sz
    (fun i => componentWeight (B i)) hsize hsumW hmin (fun i =>
      minimal_weight_of_connected (B i) (hstar i) (hconn i))
  have hBdet (i : Fin k) : (B i).det = if i = c then 115 else 24 := by
    have hi : sz i = 2 ∨ sz i = 3 := by
      by_cases he : i = c
      · exact Or.inr (he.symm ▸ hc)
      · exact Or.inl (hrest i he)
    have hscl : (rowGram H).submatrix (f i) (f i) = (3 : Eisenstein) • B i :=
      congrArg (fun M : ComponentMatrix 15 => M.submatrix (f i) (f i)) hscale
    rw [minimal_small_block_det H h hq hp hi (f i) (B i) (fun j => hd (f i j))
      (hstar i) hscl (hconn i) (heq i)]
    by_cases he : i = c
    · subst i
      simp [hc]
    · simp [hrest i he,he]
  have hdet : A.det = (115 : Eisenstein)*24^6 := by
    rw [← Matrix.det_submatrix_equiv_self e, component_blocks_eq A e hzero,
      det_blockDiagonal'_eq_prod]
    change (∏ i, (B i).det) = _
    rw [← prod_erase_mul _ _ (mem_univ c), hBdet, if_pos rfl]
    have hconst : (∏ d ∈ univ.erase c, (B d).det) = (24 : Eisenstein)^6 := by
      rw [prod_congr rfl (fun d hd => by rw [hBdet, if_neg (mem_erase.mp hd).1]),
        prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hk]
    rw [hconst, mul_comm]
  have hdetH := congrArg Matrix.det hscale
  rw [det_rowGram, Matrix.det_smul, Fintype.card_fin, hdet] at hdetH
  have hvalue : squaredDet H = 5^(2*0+1)*(3^15*23*24^6) := by
    have hr := congrArg QuadraticAlgebra.re hdetH
    exact hr.trans (by decide)
  exact no_odd_five_norm _ (by decide) 0 (matrix H).det hvalue

/-- The shell at energy 72 contains no matrix attaining or exceeding the witness. -/
theorem energy_seventytwo_excluded (H : Exponents 15) (hQ : energy H = 72) :
    squaredDet H < bound := by
  have hp (K : Exponents 15) (hk : energy K = energy H) : PureRows K := by
    rcases small_energy_pure_or_single_minority K (by omega) with h | ⟨i,c,hi⟩
    · exact h
    · have hn := single_minority_energy_residue K i c hi
      omega
  by_contra! h
  have hc : (activeRows H).card ≤ 15 := by simpa using card_le_univ (s := activeRows H)
  by_cases hi : (activeRows H).card < 15
  · have hb := pure_pure_energy_gt_72_of_isolate H (hp H rfl)
      (hp (adjointExponents H) (energy_adjoint H)) (Or.inl hi)
    omega
  · exact pure_energy_seventytwo_isolate_free_excluded H (hp H rfl) hQ h (by omega)

end Det15
