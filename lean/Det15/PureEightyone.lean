import Det15.PureAssembly
import Det15.PureSmallShells
import Det15.EqualityBoundary

namespace Det15

open Finset
open scoped Matrix

private theorem block_count_bounds {k : ℕ} (size : Fin k → ℕ) (w : Fin k → ℤ)
    (hsize : ∑ i, size i = 15) (hw : ∑ i, w i = 9)
    (hmin : ∀ i, 2 ≤ size i) (hcost : ∀ i, (size i : ℤ) ≤ w i + 1) :
    6 ≤ k ∧ k ≤ 7 := by
  have hlow := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hmin i)
  have hu := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hcost i)
  have hcast : ∑ i, (size i : ℤ) = 15 := by exact_mod_cast hsize
  rw [hsize, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
  rw [sum_add_distrib, hw, hcast, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hu
  change k * 2 ≤ 15 at hlow
  change (15 : ℤ) ≤ 9+(k : ℤ) at hu
  omega

private theorem six_block_costs (size : Fin 6 → ℕ) (w : Fin 6 → ℤ)
    (hsize : ∑ i, size i = 15) (hw : ∑ i, w i = 9)
    (hmin : ∀ i, 2 ≤ size i) (hcost : ∀ i, (size i : ℤ) ≤ w i+1) :
    (∀ i, size i ≤ 5) ∧ (∀ i, w i = (size i : ℤ)-1) := by
  constructor
  · intro i
    have htail := sum_le_sum (s := univ.erase i) (fun j _ => hmin j)
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul] at htail
    have hs := sum_erase_add (s := univ) size (mem_univ i)
    omega
  · have hcast : ∑ i, (size i : ℤ) = 15 := by exact_mod_cast hsize
    have hnonneg (i) : 0 ≤ w i + 1 - (size i : ℤ) := by have := hcost i; omega
    have hsum : ∑ i, (w i + 1 - (size i : ℤ)) = 0 := by
      rw [sum_sub_distrib, sum_add_distrib, hw, hcast]
      norm_num
    intro i
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hsum i (mem_univ i)
    omega

private theorem six_block_gram_excluded (H : Exponents 15) (hp : PureRows H)
    (ht : bound ≤ squaredDet H) (A : ComponentMatrix 15)
    (hd : ∀ i, A i i = 5) (hs : ∀ i j, A j i = star (A i j))
    (hscale : rowGram H = (3 : Eisenstein) • A)
    (size : Fin 6 → ℕ) (e : (Σ i, Fin (size i)) ≃ Fin 15)
    (hsize : ∑ i, size i = 15) (hmin : ∀ i, 2 ≤ size i)
    (hzero : ∀ i j, i.1 ≠ j.1 → A (e i) (e j) = 0)
    (hconn : ∀ c, (componentSupport
      (A.submatrix (fun i => e ⟨c,i⟩) (fun i => e ⟨c,i⟩))
      (fun i j => hs (e ⟨c,i⟩) (e ⟨c,j⟩))).Connected)
    (hw : componentWeight A = 9) : False := by
  let f (c : Fin 6) : Fin (size c) ↪ Fin 15 :=
    ⟨fun i => e ⟨c,i⟩, fun i j he => by simpa using e.injective he⟩
  let B (c : Fin 6) := A.submatrix (f c) (f c)
  let w (c : Fin 6) := componentWeight (B c)
  have hstar (c : Fin 6) (i j : Fin (size c)) : B c j i = star (B c i j) :=
    hs (f c i) (f c j)
  have hsumW : ∑ c, w c = 9 :=
    (weight_eq_sum_componentBlocks A hs e hzero).symm.trans hw
  obtain ⟨hupper,hminW⟩ := six_block_costs size w hsize hsumW hmin
    (fun i => minimal_weight_of_connected (B i) (hstar i) (hconn i))
  have hr (c : Fin 6) : ∃ r ∈ minimalWeightRecords, r.order = size c ∧
      (r.weight : ℤ) = w c ∧ (B c).det = algebraMap ℤ Eisenstein r.determinant := by
    have hscl : (rowGram H).submatrix (f c) (f c) = (3 : Eisenstein) • B c :=
      congrArg (fun M : ComponentMatrix 15 => M.submatrix (f c) (f c)) hscale
    exact min_weight_block_has_record H ht (hmin c) (hupper c) (f c) (B c)
      (fun i => hd (f c i)) (hstar c) hscl (fun i j => hp (f c i) (f c j)) (hconn c) (hminW c)
  choose r hr using hr
  have hsizeR : ∑ c, (r c).order = 15 := by
    calc
      _ = ∑ c, size c := sum_congr rfl (fun c _ => (hr c).2.1)
      _ = _ := hsize
  have hwR : ∑ c, (r c).weight = 9 := by
    have hcast : ∑ c, ((r c).weight : ℤ) = 9 :=
      (sum_congr rfl fun c _ => (hr c).2.2.1).trans hsumW
    exact_mod_cast hcast
  have hdet : A.det = algebraMap ℤ Eisenstein (∏ c, (r c).determinant) := by
    rw [← Matrix.det_submatrix_equiv_self e, component_blocks_eq A e hzero,
      det_blockDiagonal'_eq_prod]
    change (∏ c, (B c).det) = _
    simp_rw [fun c => (hr c).2.2.2, map_prod]
  have hdetH := congrArg Matrix.det hscale
  rw [det_rowGram, Matrix.det_smul, Fintype.card_fin, hdet] at hdetH
  have heq : squaredDet H = 3^15 * ∏ c, (r c).determinant := by
    have hc : (3 : Eisenstein) = algebraMap ℤ Eisenstein 3 := rfl
    rw [hc, ← map_pow, ← map_mul] at hdetH
    exact congrArg QuadraticAlgebra.re hdetH
  exact six_blocks_energy_eightyone_norm_obstruction (matrix H).det r
    (fun c => (hr c).1) hsizeR hwR heq

/-- An isolate-free pure Gram at energy 81 and of competitive determinant
has seven connected components. The six-component case gives an odd
valuation at one of the inert primes 2 or 5. -/
theorem pure_energy_eightyone_isolate_free_partition (H : Exponents 15)
    (hp : PureRows H) (hq : energy H = 81) (ht : bound ≤ squaredDet H)
    (hact : (activeRows H).card = 15) :
    ∃ (A : ComponentMatrix 15) (size : Fin 7 → ℕ) (e : (Σ i, Fin (size i)) ≃ Fin 15)
      (hs : ∀ i j, A j i = star (A i j)),
      rowGram H = (3 : Eisenstein) • A ∧ (∀ i, A i i = 5) ∧
      componentWeight A = 9 ∧ (∑ i, size i = 15) ∧ (∀ i, 2 ≤ size i) ∧
      (∀ i j, i.1 ≠ j.1 → A (e i) (e j) = 0) ∧
      (∀ c, (componentSupport
        (A.submatrix (fun i => e ⟨c,i⟩) (fun i => e ⟨c,i⟩))
        (fun i j => hs (e ⟨c,i⟩) (e ⟨c,j⟩))).Connected) := by
  obtain ⟨A,hd,hs,hscale⟩ := same_colour_component_normalization H (Function.Embedding.refl _)
    (fun i j => hp i j)
  change rowGram H = (3 : Eisenstein) • A at hscale
  have ha : Aᴴ = A := Matrix.ext fun i j => (hs j i).symm
  have hq' := weight_eq_energy_of_normalization H A ha hscale
  have hw : componentWeight A = 9 := by omega
  obtain ⟨k,size,e,hsize,hzero,hconn⟩ := exists_component_partition A hs
  let f (c : Fin k) : Fin (size c) ↪ Fin 15 :=
    ⟨fun i => e ⟨c,i⟩, fun i j he => by simpa using e.injective he⟩
  let B (c : Fin k) := A.submatrix (f c) (f c)
  have hstar (c : Fin k) (i j : Fin (size c)) : B c j i = star (B c i j) :=
    hs (f c i) (f c j)
  have hmin (c : Fin k) : 2 ≤ size c := by
    obtain ⟨i⟩ := (hconn c).nonempty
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
    have ho : 1 < Fintype.card (Fin (size c)) := Fintype.one_lt_card_iff.mpr ⟨j',i,hij⟩
    rw [Fintype.card_fin] at ho
    omega
  have hsumW : ∑ c, componentWeight (B c) = 9 :=
    (weight_eq_sum_componentBlocks A hs e hzero).symm.trans hw
  have hk := block_count_bounds size (fun c => componentWeight (B c))
    hsize hsumW hmin (fun i => minimal_weight_of_connected (B i) (hstar i) (hconn i))
  have hcases : k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl | rfl
  · exact (six_block_gram_excluded H hp ht A hd hs hscale size e hsize hmin hzero hconn hw).elim
  · exact ⟨A,size,e,hs,hscale,hd,hw,hsize,hmin,hzero,hconn⟩

private theorem seven_block_sizes (size : Fin 7 → ℕ)
    (hs : ∑ i, size i = 15) (hmin : ∀ i, 2 ≤ size i) :
    ∃ c, size c = 3 ∧ ∀ i, i ≠ c → size i = 2 := by
  have hsum : ∑ i, (size i-2) = 1 := by
    have he (i : Fin 7) : size i - 2 + 2 = size i := Nat.sub_add_cancel (hmin i)
    have he' : (∑ i, (size i - 2)) + ∑ _i : Fin 7, 2 = 15 := by
      rw [← sum_add_distrib, sum_congr rfl (fun i _ => he i), hs]
    norm_num at he'
    omega
  have hne : ∃ i, 0 < size i - 2 := by
    by_contra! h
    have hzero (i : Fin 7) : size i-2 = 0 := by have := h i; omega
    simp [hzero] at hsum
  obtain ⟨c,hc⟩ := hne
  have htail := sum_erase_add (s := univ) (fun i => size i-2) (mem_univ c)
  rw [hsum] at htail
  have hzero : (∑ i ∈ univ.erase c, (size i-2)) = 0 := by omega
  refine ⟨c,by omega,?_⟩
  intro i hi
  have hi' : i ∈ univ.erase c := mem_erase.mpr ⟨hi,mem_univ _⟩
  have hle := single_le_sum (f := fun i => size i - 2) (fun _ _ => Nat.zero_le _) hi'
  rw [hzero] at hle
  have := hmin i
  omega

private theorem small_weights_le (size : Fin 7 → ℕ) (w : Fin 7 → ℤ)
    (hs : ∑ i, size i = 15) (hw : ∑ i, w i = 9)
    (hcost : ∀ i, (size i : ℤ) ≤ w i+1) (i : Fin 7) : w i ≤ size i := by
  have hcast : ∑ j, (size j : ℤ) = 15 := by exact_mod_cast hs
  have hsum : ∑ j, (w j + 1 - (size j : ℤ)) = 1 := by
    rw [sum_sub_distrib, sum_add_distrib, hw, hcast]
    norm_num
  have hle := single_le_sum (f := fun j => w j + 1 - (size j : ℤ))
    (fun j _ => by have := hcost j; omega) (mem_univ i)
  rw [hsum] at hle
  omega

private theorem ComponentEquivalent.shift_eq {n : ℕ} {A B : ComponentMatrix n}
    (hAB : ComponentEquivalent A B) (s : Eisenstein) :
    ComponentEquivalent (A - s • 1) (B - s • 1) := by
  obtain ⟨p,u,hu,rfl⟩ := hAB
  refine ⟨p,u,hu,?_⟩
  have hsub : (A - s • 1).submatrix p p = A.submatrix p p - s • 1 := by
    rw [Matrix.submatrix_sub]
    change A.submatrix p p - s • ((1 : ComponentMatrix n).submatrix p p) = _
    rw [Matrix.submatrix_one_equiv]
  rw [hsub]
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      switchComponent]
    have hu' := sixthRoots_star_mul (hu i)
    calc
      _ = star (u i) * A.submatrix p p i i * u i - (star (u i) * u i) * s := by
        rw [hu', one_mul]
      _ = _ := by ring
  · simp [Matrix.sub_apply, Matrix.one_apply_ne h, switchComponent]

private theorem pair_weight_and_defect_check :
    (componentQuotientCatalogue 3 2).all
      (fun A => decide (componentWeight A ≤ 2 →
        componentWeight A = 1 ∧ exactDet (A - (5 : Eisenstein) • 1) ≠ 0)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem triple_defect_check :
    (componentQuotientCatalogue 3 3).all
      (fun A => decide (componentWeight A = 3 → exactDet (A - (5 : Eisenstein) • 1) ≠ 0)) = true := by
  decide +kernel

private theorem pair_check_of_order {n : ℕ} (hn : n = 2) (B : ComponentMatrix n)
    (hB : B ∈ componentQuotientCatalogue 3 n) (hw : componentWeight B ≤ 2) :
    componentWeight B = 1 ∧ exactDet (B - (5 : Eisenstein) • 1) ≠ 0 := by
  subst n
  exact of_decide_eq_true (List.all_eq_true.mp pair_weight_and_defect_check B hB) hw

private theorem triple_check_of_order {n : ℕ} (hn : n = 3) (B : ComponentMatrix n)
    (hB : B ∈ componentQuotientCatalogue 3 n) (hw : componentWeight B = 3) :
    exactDet (B - (5 : Eisenstein) • 1) ≠ 0 := by
  subst n
  exact of_decide_eq_true (List.all_eq_true.mp triple_defect_check B hB) hw

/-- At the pure isolate-free boundary, neither the three-vertex block
nor any of the six pairs has eigenvalue fifteen. -/
theorem pure_energy_eightyone_isolate_free_defect_ne_zero (H : Exponents 15)
    (hp : PureRows H) (hq : energy H = 81) (ht : bound ≤ squaredDet H)
    (hact : (activeRows H).card = 15) :
    (rowGram H - (15 : Eisenstein) • 1).det ≠ 0 := by
  obtain ⟨A,size,e,hs,hscale,hd,hw,hsize,hmin,hzero,hconn⟩ :=
    pure_energy_eightyone_isolate_free_partition H hp hq ht hact
  let f (c : Fin 7) : Fin (size c) ↪ Fin 15 :=
    ⟨fun i => e ⟨c,i⟩, fun i j he => by simpa using e.injective he⟩
  let B (c : Fin 7) := A.submatrix (f c) (f c)
  let w (c : Fin 7) := componentWeight (B c)
  have hstar (c : Fin 7) (i j : Fin (size c)) : B c j i = star (B c i j) :=
    hs (f c i) (f c j)
  have hsumW : ∑ c, w c = 9 :=
    (weight_eq_sum_componentBlocks A hs e hzero).symm.trans hw
  have hcost (c : Fin 7) : (size c : ℤ) ≤ w c + 1 :=
    minimal_weight_of_connected (B c) (hstar c) (hconn c)
  have hu := small_weights_le size w hsize hsumW hcost
  obtain ⟨c,hc,hrest⟩ := seven_block_sizes size hsize hmin
  have hcat (i : Fin 7) :
      ∃ (C : ComponentMatrix (size i)), C ∈ componentQuotientCatalogue 3 (size i) ∧
        ComponentEquivalent (B i) C := by
    have hsi : size i ≤ 3 := by
      by_cases he : i = c
      · rw [he, hc]
      · rw [hrest i he]; decide
    have hweight : w i ≤ 3 := (hu i).trans (by exact_mod_cast hsi)
    have hscl : (rowGram H).submatrix (f i) (f i) = (3 : Eisenstein) • B i :=
      congrArg (fun M : ComponentMatrix 15 => M.submatrix (f i) (f i)) hscale
    exact gram_component_in_local_quotient_catalogue H (Or.inr ⟨ht, by omega⟩)
      (by omega) 3 (f i) (B i) (fun j => hd (f i j)) (hstar i) hscl
      (fun j k => hp (f i j) (f i k)) (hconn i) hweight
  have hpair (i : Fin 7) (hi : i ≠ c) :
      w i = 1 ∧ (B i - (5 : Eisenstein) • 1).det ≠ 0 := by
    obtain ⟨C,hmem,hBC⟩ := hcat i
    have hweight := hBC.weight_eq (Matrix.ext fun j k => (hstar i k j).symm)
    have hun : w i ≤ 2 := (hu i).trans (by rw [hrest i hi]; norm_num)
    have hdBC := (hBC.shift_eq (5 : Eisenstein)).det_eq
    have hcheck := pair_check_of_order (hrest i hi) C hmem (hweight.trans_le hun)
    rw [hweight, exactDet_eq_det, hdBC] at hcheck
    exact hcheck
  have hcw : w c = 3 := by
    have ht := sum_erase_add (s := univ) w (mem_univ c)
    rw [hsumW] at ht
    have he : (∑ i ∈ univ.erase c, w i) = 6 := by
      rw [sum_congr rfl (fun i hi => (hpair i (mem_erase.mp hi).1).1)]
      norm_num [card_erase_of_mem (mem_univ c)]
    omega
  have htriple : (B c - (5 : Eisenstein) • 1).det ≠ 0 := by
    obtain ⟨C,hmem,hBC⟩ := hcat c
    have hweight := hBC.weight_eq (Matrix.ext fun j k => (hstar c k j).symm)
    have hdBC := (hBC.shift_eq (5 : Eisenstein)).det_eq
    have hcheck := triple_check_of_order hc C hmem (hweight.trans hcw)
    rwa [exactDet_eq_det, hdBC] at hcheck
  let D := A - (5 : Eisenstein) • 1
  have hzD : ∀ i j, i.1 ≠ j.1 → D (e i) (e j) = 0 := by
    intro i j hij
    have hne : e i ≠ e j := fun he => hij (congrArg Sigma.fst (e.injective he))
    simp [D, Matrix.sub_apply, hzero i j hij, Matrix.one_apply_ne hne]
  have hdD : D.det = ∏ i, (B i - (5 : Eisenstein) • 1).det := by
    rw [← Matrix.det_submatrix_equiv_self e, component_blocks_eq D e hzD,
      det_blockDiagonal'_eq_prod]
    refine prod_congr rfl (fun i _ => ?_)
    change (D.submatrix (f i) (f i)).det = _
    rw [show D = A - (5 : Eisenstein) • 1 from rfl, Matrix.submatrix_sub]
    change (B i - (5 : Eisenstein) • ((1 : ComponentMatrix 15).submatrix (f i) (f i))).det = _
    rw [Matrix.submatrix_one _ (f i).injective]
  have hprod : D.det ≠ 0 := by
    intro h
    have hn := congrArg QuadraticAlgebra.norm h
    rw [hdD, map_prod, QuadraticAlgebra.norm_zero] at hn
    have hnprod : ∀ i ∈ (univ : Finset (Fin 7)), (B i - (5 : Eisenstein) • 1).det.norm ≠ 0 := by
      intro i _ h
      have hz := norm_eq_zero.mp h
      by_cases hi : i = c
      · exact htriple (hi ▸ hz)
      · exact (hpair i hi).2 hz
    exact (prod_ne_zero_iff.mpr hnprod) hn
  rw [hscale, show (15 : Eisenstein) • (1 : ComponentMatrix 15) =
      (3 : Eisenstein) • ((5 : Eisenstein) • 1) by rw [smul_smul]; decide,
      ← smul_sub, Matrix.det_smul]
  change (3 : Eisenstein)^15 * D.det ≠ 0
  intro h
  have hn := congrArg QuadraticAlgebra.norm h
  rw [map_mul, QuadraticAlgebra.norm_zero, show ((3 : Eisenstein)^15).norm = 9^15 by decide] at hn
  rcases mul_eq_zero.mp hn with h | h
  · exact (by decide : (9 : ℤ)^15 ≠ 0) h
  · exact hprod (norm_eq_zero.mp h)

private theorem active_full_of_defect_ne_zero (H : Exponents 15)
    (h : (rowGram H - (15 : Eisenstein) • 1).det ≠ 0) :
    (activeRows H).card = 15 := by
  have he : activeRows H = univ := by
    refine eq_univ_of_forall ?_
    intro i
    by_contra hi
    apply h
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    by_cases hne : i = j
    · subst j
      simp [Matrix.sub_apply]
    · have hz : rowGram H i j = 0 := by
        by_contra hh
        have hj : j ∈ neighbours H i := mem_neighbours.mpr ⟨fun he => hne he.symm,hh⟩
        exact hi (mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨j,hj⟩⟩)
      simp [Matrix.sub_apply, Matrix.one_apply_ne hne, hz]
  simp [he]

/-- At the pure Q=81 determinant boundary, if the row support is isolate-free
then the column support is isolate-free as well. -/
theorem pure_energy_eightyone_column_isolate_free (H : Exponents 15)
    (hp : PureRows H) (hq : energy H = 81) (ht : bound ≤ squaredDet H)
    (hact : (activeRows H).card = 15) :
    (activeRows (adjointExponents H)).card = 15 := by
  have hn := pure_energy_eightyone_isolate_free_defect_ne_zero H hp hq ht hact
  apply active_full_of_defect_ne_zero
  rw [rowGram_adjointExponents]
  have he : (columnGram H - (15 : Eisenstein) • 1).det =
      (rowGram H - (15 : Eisenstein) • 1).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff,
      gram_defect_charpoly_eq]
  rwa [he]

end Det15
