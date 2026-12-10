import Det15.Results
import Mathlib.LinearAlgebra.Matrix.Gershgorin

namespace Det15

open Finset
open scoped Matrix ComplexOrder

open private gram_positive_of_competitive from Det15.GramComponents

set_option maxHeartbeats 1000000 in
/-- At the witness threshold, no colour fibre can have seven, eight, or nine
vertices. The crossing energy leaves no internal edge, whereas the determinant
bound for an orthogonal colour fibre requires one. -/
theorem competitive_no_middle_colour_fibre (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (c : Phase) (hlo : 7 ≤ (colourFibre H c).card) (hhi : (colourFibre H c).card ≤ 9) :
    False := by
  have hE := at_least_witness_energy_le H ht
  have hcut := energy_ge_cut_add_internal H (by decide) c
  dsimp only at hcut
  have he := card_pos.mpr (internal_edge_of_largeDet_colour_fibre H ht c (by omega) (by omega))
  have hE' : (1 : ℤ) ≤ (internalEdges H (colourFibre H c)).card := by exact_mod_cast he
  have hs : (colourFibre H c).card = 7 ∨ (colourFibre H c).card = 8 ∨
      (colourFibre H c).card = 9 := by omega
  rcases hs with hs | hs | hs <;> rw [hs] at hcut <;> norm_num only [Nat.cast_ofNat, Int.reduceMul, Int.reduceSub] at hcut <;> omega

/-- The dominant colour at the witness threshold has size at least ten.
This step is independent of the orthogonality capacity certificate. -/
theorem competitive_exists_large_colour_fibre (H : Exponents 15) (ht : bound ≤ squaredDet H) :
    ∃ c : Phase, 10 ≤ (colourFibre H c).card := by
  by_contra! h
  have hsmall (c : Phase) : (colourFibre H c).card ≤ 6 := by
    by_contra! hh
    exact competitive_no_middle_colour_fibre H ht c hh (by have := h c; omega)
  have hrow (i : Fin 15) : 27 ≤ rowEnergy H i := by
    let s := colourFibre H (rowColour H i)
    have hc : (sᶜ : Finset (Fin 15)).card = 15 - s.card := by simp [card_compl]
    have ht (j) (hj : j ∈ sᶜ) : (3 : ℤ) ≤ (rowGram H i j).norm := by
      apply gram_different_colours H (by decide)
      intro hh
      exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _, hh.symm⟩)
    have hT : sᶜ ⊆ (univ : Finset (Fin 15)).erase i := by
      intro j hj
      apply mem_erase.mpr
      refine ⟨?_, mem_univ _⟩
      intro hh
      subst j
      exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    have hsum := sum_le_sum_of_subset_of_nonneg
      (f := fun j => (rowGram H i j).norm) hT (fun _ _ _ => norm_nonneg _)
    have hmin := sum_le_sum ht
    rw [sum_const, nsmul_eq_mul, hc] at hmin
    have hcs : s.card ≤ 6 := hsmall _
    have he : (9 : ℤ) ≤ ((15 - s.card : ℕ) : ℤ) := by
      exact_mod_cast (show 9 ≤ 15 - s.card by omega)
    change _ ≤ rowEnergy H i at hsum
    linarith
  have hsum := sum_le_sum (s := (univ : Finset (Fin 15))) (fun i _ => hrow i)
  rw [sum_rowEnergy_eq_twiceEnergy, twiceEnergy_eq_two_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hE := at_least_witness_energy_le H ht
  omega

private theorem energy_ge_cut_add_weight {n : ℕ} (H : Exponents n) (hn : n % 3 = 0)
    (c : Phase) :
    let s := colourFibre H c
    3 * (s.card : ℤ) * ((n : ℤ) - s.card) + (∑ p ∈ internalEdges H s, (rowGram H p.1 p.2).norm) ≤ energy H := by
  dsimp only
  let s := colourFibre H c
  let pack (p : Fin n × Fin n) := if p.1 < p.2 then p else p.swap
  let crossing := (s ×ˢ sᶜ).image pack
  let E := internalEdges H s
  let allPairs : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2
  let w := fun p : Fin n × Fin n => (rowGram H p.1 p.2).norm
  have hcardCross : crossing.card = s.card * (sᶜ : Finset (Fin n)).card := by
    rw [card_image_of_injOn, card_product]
    intro a ha b hb he
    obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb
    change (if a.1 < a.2 then a else a.swap) = (if b.1 < b.2 then b else b.swap) at he
    split at he <;> split at he
    · exact he
    · have hab : a.1 = b.2 := congrArg Prod.fst he
      exact ((mem_compl.mp hb₂) (hab ▸ ha₁)).elim
    · have hab : a.2 = b.1 := congrArg Prod.fst he
      exact ((mem_compl.mp ha₂) (hab.symm ▸ hb₁)).elim
    · exact Prod.swap_injective he
  have hcsub : crossing ⊆ allPairs := by
    rintro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
    have hne : q.1 ≠ q.2 := fun he => (mem_compl.mp hq₂) (he ▸ hq₁)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [allPairs, pack, h]
    · simp [allPairs, pack, h, not_lt_of_gt h]
  have hesub : E ⊆ allPairs := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
  have hdis : Disjoint crossing E := disjoint_left.mpr fun p hp he => by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨_,hq₂⟩ := mem_product.mp hq
    obtain ⟨he₁,he₂⟩ := mem_product.mp (mem_filter.mp he).1
    by_cases h : q.1 < q.2
    · exact (mem_compl.mp hq₂) (by simpa [pack, h] using he₂)
    · exact (mem_compl.mp hq₂) (by simpa [pack, h] using he₁)
  have hcross (p) (hp : p ∈ crossing) : (3 : ℤ) ≤ w p := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
    have hne : rowColour H q.1 ≠ rowColour H q.2 := by
      intro he
      exact (mem_compl.mp hq₂) (mem_filter.mpr ⟨mem_univ _, he.symm.trans (mem_filter.mp hq₁).2⟩)
    by_cases h : q.1 < q.2
    · simpa [w, pack, h] using gram_different_colours H hn q.1 q.2 hne
    · simpa [w, pack, h] using gram_different_colours H hn q.2 q.1 hne.symm
  have hsum : ∑ p ∈ allPairs, w p = energy H := by
    simp only [allPairs, sum_filter, ← univ_product_univ, sum_product, energy, w]
  have hcomp : ((sᶜ : Finset (Fin n)).card : ℤ) = (n : ℤ) - s.card := by
    rw [card_compl, Fintype.card_fin, Int.natCast_sub (by simpa using card_le_univ (s := s))]
  have hsumle := add_le_add (sum_le_sum hcross) (le_refl (∑ p ∈ E, w p))
  rw [← sum_union hdis, sum_const, nsmul_eq_mul, hcardCross, Nat.cast_mul, hcomp] at hsumle
  have hx := sum_le_sum_of_subset_of_nonneg (f := w) (union_subset hcsub hesub)
      (fun _ _ _ => norm_nonneg _)
  rw [hsum] at hx
  linarith [hsumle.trans hx]

private theorem psd_of_real_diagonal_dominance {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (hA : A.IsHermitian)
    (hd : ∀ i, ∑ j ∈ univ.erase i, ‖A i j‖ ≤ (A i i).re) :
    A.PosSemidef := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have hn : A *ᵥ ⇑(hA.eigenvectorBasis i) = hA.eigenvalues i • ⇑(hA.eigenvectorBasis i) :=
    hA.mulVec_eigenvectorBasis i
  have hmu : Module.End.HasEigenvalue (Matrix.toLin' A) ((hA.eigenvalues i : ℝ) : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
      (x := ((hA.eigenvectorBasis i).ofLp : m → ℂ))
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · exact hn
    · intro hz
      exact hA.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 hz)
  obtain ⟨j,hj⟩ := eigenvalue_mem_ball hmu
  rw [mem_closedBall_iff_norm'] at hj
  have hreal : A j j = (((A j j).re : ℝ) : ℂ) := by
    have hh := congrArg Complex.im (hA.apply j j)
    simp only [Complex.star_def, Complex.conj_im] at hh
    exact Complex.ext (by simp) (by simp; linarith)
  rw [hreal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hj
  change (0 : ℝ) ≤ hA.eigenvalues i
  linarith [le_abs_self ((A j j).re - hA.eigenvalues i), hd j]

private theorem fibre_off_diagonal_bound {n : ℕ} (H : Exponents n) (hn : n % 3 = 0)
    (c : Phase) (i : colourFibre H c) :
    (∑ j ∈ (univ.erase i), ‖toComplex (rowGram H i.val j.val)‖) ≤
      (∑ p ∈ internalEdges H (colourFibre H c), ((rowGram H p.1 p.2).norm : ℝ)) / 3 := by
  let s := colourFibre H c
  let f (j : s) : Fin n × Fin n := if i.val < j.val then (i.val,j.val) else (j.val,i.val)
  let w (p : Fin n × Fin n) : ℝ := ((rowGram H p.1 p.2).norm : ℝ) / 3
  let t := (univ.erase i).filter (fun j : s => rowGram H i.val j.val ≠ 0)
  have hdiv : (∑ p ∈ internalEdges H s, w p) =
      (∑ p ∈ internalEdges H s, ((rowGram H p.1 p.2).norm : ℝ)) / 3 := (sum_div _ _ _).symm
  rw [← hdiv]
  have ht : (∑ j ∈ t, ‖toComplex (rowGram H i.val j.val)‖) =
      ∑ j ∈ univ.erase i, ‖toComplex (rowGram H i.val j.val)‖ := by
    apply sum_subset (filter_subset _ _)
    intro j hj hnot
    by_cases h : rowGram H i.val j.val = 0
    · simp [h]
    · exact (hnot (mem_filter.mpr ⟨hj,h⟩)).elim
  rw [← ht]
  have hmap (j : s) (hj : j ∈ t) : f j ∈ internalEdges H s := by
    obtain ⟨hj', hnz⟩ := mem_filter.mp hj
    have hne : i.val ≠ j.val := fun e => (mem_erase.mp hj').1 (Subtype.ext e.symm)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show f j = (i.val,j.val) by dsimp only [f]; rw [if_pos h]]
      exact mem_internalEdges.mpr ⟨i.2,j.2,h,hnz⟩
    · have hstar : rowGram H j.val i.val ≠ 0 := by
        rw [← rowGram_star_apply, star_ne_zero]
        exact hnz
      simpa only [f, if_neg (not_lt_of_gt h)] using
        (mem_internalEdges.mpr ⟨j.2,i.2,h,hstar⟩)
  have hi (j : s) : ‖toComplex (rowGram H i.val j.val)‖ ≤ w (f j) := by
    let v := rowGram H i.val j.val
    have hw : w (f j) = (v.norm : ℝ) / 3 := by
      by_cases h : i.val < j.val
      · dsimp only [w, f, v]; rw [if_pos h]
      · simp only [w, f, if_neg h, ← rowGram_star_apply H i.val j.val, QuadraticAlgebra.norm_star, v]
    rw [hw]
    by_cases hv : v = 0
    · change ‖toComplex v‖ ≤ _
      simp [hv]
    have hm := (gram_colour_arithmetic H hn i.val j.val).2
    have hi' := (mem_filter.mp i.2).2
    have hj' := (mem_filter.mp j.2).2
    rw [if_pos (hi'.trans hj'.symm)] at hm
    have hv9 : 9 ≤ v.norm := by
      change v.norm % 9 = 0 at hm
      have hh := norm_nonneg v
      have hnz := mt norm_eq_zero.mp hv
      omega
    have he := congrArg Complex.re (toComplex_norm v)
    simp only [Complex.intCast_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at he
    have hsq : ‖toComplex v‖^2 = (v.norm : ℝ) := (Complex.sq_norm _).trans he.symm
    have hv9' : (9 : ℝ) ≤ v.norm := by exact_mod_cast hv9
    change ‖toComplex v‖ ≤ _
    apply (sq_le_sq₀ (_root_.norm_nonneg _) (by linarith)).mp
    nlinarith [mul_nonneg (show 0 ≤ (v.norm : ℝ) by linarith)
      (show 0 ≤ (v.norm : ℝ) - 9 by linarith)]
  calc
    _ ≤ ∑ j ∈ t, w (f j) := sum_le_sum fun j _ => hi j
    _ = ∑ p ∈ t.image f, w p := by
      symm
      apply sum_image
      intro a _ b _ he
      dsimp [f] at he
      split at he <;> split at he
      · exact Subtype.ext (congrArg Prod.snd he)
      · have e₁ := congrArg Prod.fst he
        have e₂ := congrArg Prod.snd he
        exact Subtype.ext (e₂.trans e₁)
      · have e₁ := congrArg Prod.fst he
        have e₂ := congrArg Prod.snd he
        exact Subtype.ext (e₁.trans e₂)
      · exact Subtype.ext (congrArg Prod.fst he)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) (by
      intro p _ _
      exact div_nonneg (by exact_mod_cast norm_nonneg (rowGram H p.1 p.2)) (by norm_num))



set_option maxHeartbeats 1000000 in
/-- The ten-vertex colour fibre is excluded by a uniform spectral bound.
Its internal squared weights sum to at most 18, so every row of the
principal Gram lies within radius six of its diagonal. -/
theorem competitive_no_ten_colour_fibre (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (c : Phase) (hsize : (colourFibre H c).card = 10) : False := by
  classical
  let s := colourFibre H c
  let G := (rowGram H).map toComplex
  have hdetG : G.det = (squaredDet H : ℂ) := by
    change ((rowGram H).map toComplex).det = _
    have hm : ((rowGram H).map toComplex).det = toComplex (rowGram H).det :=
      (RingHom.map_det toComplex.toRingHom (rowGram H)).symm
    rw [hm, det_rowGram, AlgHom.commutes]
    rfl

  have hG : G.PosDef := gram_positive_of_competitive H ht
  let p : s ⊕ {i : Fin 15 // i ∉ s} ≃ Fin 15 := Equiv.sumCompl (· ∈ s)
  let A : Matrix s s ℂ := G.submatrix Subtype.val Subtype.val
  let X : Matrix s {i : Fin 15 // i ∉ s} ℂ := fun i j => G i j
  let C : Matrix {i : Fin 15 // i ∉ s} {i : Fin 15 // i ∉ s} ℂ := fun i j => G i j
  have herm (i j : Fin 15) : star (G i j) = G j i := by
    change star (toComplex (rowGram H i j)) = toComplex (rowGram H j i)
    rw [← toComplex_star, rowGram_star_apply]
  have h15 : toComplex (15 : Eisenstein) = (15 : ℂ) := map_natCast toComplex 15
  have hbG : G.submatrix p p = Matrix.fromBlocks A X Xᴴ C := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · rfl
    · rfl
    · exact (herm j i).symm
    · rfl
  have hblocks : (Matrix.fromBlocks A X Xᴴ C).PosDef := hbG ▸ hG.submatrix p.injective
  have hA : A.PosDef := hblocks.submatrix Sum.inl_injective
  have hC (j : {i : Fin 15 // i ∉ s}) : (C j j).re = 15 := by
    change (toComplex (rowGram H j.val j.val)).re = 15
    simp [h15]
  have hnorm (i : s) (j : {i : Fin 15 // i ∉ s}) : (3 : ℝ) ≤ Complex.normSq (X i j) := by
    have hic : rowColour H i.val = c := (mem_filter.mp i.property).2
    have hne : rowColour H i.val ≠ rowColour H j.val := by
      intro he
      exact j.property (mem_filter.mpr ⟨mem_univ _, he.symm.trans hic⟩)
    have hn := gram_different_colours H (by decide) i.val j.val hne
    change (3 : ℝ) ≤ Complex.normSq (toComplex (rowGram H i.val j.val))
    have hcast := congrArg Complex.re (toComplex_norm (rowGram H i.val j.val))
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hcast
    rw [← hcast]
    exact_mod_cast hn

  have hi (i : s) : A i i = 15 := by
    change toComplex (rowGram H i.val i.val) = 15
    rw [rowGram_diag]
    exact map_natCast toComplex 15
  have hw : (∑ p ∈ internalEdges H s, ((rowGram H p.1 p.2).norm : ℝ)) ≤ 18 := by
    have hcut := energy_ge_cut_add_weight H (by decide) c
    dsimp only at hcut
    rw [hsize] at hcut
    have hi := at_least_witness_energy_le H ht
    have hs : (∑ p ∈ internalEdges H s, (rowGram H p.1 p.2).norm) ≤ 18 := by
      dsimp only [s]
      omega
    exact_mod_cast hs
  have hup : ((21 : ℂ) • 1 - A).PosSemidef := by
    let D : Matrix s s ℂ := (21 : ℂ) • 1 - A
    have hD : D.IsHermitian := (Matrix.isHermitian_one.smul (by simp : IsSelfAdjoint (21 : ℂ))).sub
      hA.isHermitian
    apply psd_of_real_diagonal_dominance D hD
    intro i
    have hd : (D i i).re = 6 := by
      norm_num [D, Matrix.sub_apply, Matrix.smul_apply, hi]
    rw [hd]
    have he := fibre_off_diagonal_bound H (by decide) c i
    refine le_trans ?_ ((div_le_div_of_nonneg_right hw (by norm_num : (0 : ℝ) ≤ 3)).trans (by norm_num))
    refine (sum_congr rfl (fun j hj => ?_)).le.trans he
    have hne := (mem_erase.mp hj).1.symm
    change ‖((21 : ℂ) • (1 : Matrix s s ℂ) - A) i j‖ = ‖A i j‖
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne]
  have hquad (j : {i : Fin 15 // i ∉ s}) : (10 : ℝ) / 7 ≤ ((Xᴴ * A⁻¹ * X) j j).re := by
    apply le_trans _ (cross_quadratic_lower_of_upper X hA (by norm_num) hup j)
    have hs := sum_le_sum (s := (univ : Finset s)) (fun i _ => hnorm i j)
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hs
    change ((s.card : ℕ) : ℝ) * 3 ≤ _ at hs
    change s.card = 10 at hsize
    rw [hsize] at hs
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 21)).2
    norm_num at hs ⊢
    exact hs
  have hle := det_le_schur_diagonal hblocks hC hquad
  rw [← hbG, Matrix.det_submatrix_equiv_self, hdetG, Complex.intCast_re] at hle
  let e := Fintype.equivFin s
  have hdA : A.det.re ≤ (15 : ℝ)^10 := by
    have hh := det_le_diag_product (hA.submatrix e.symm.injective)
    rw [Matrix.det_submatrix_equiv_self] at hh
    refine hh.trans_eq ?_
    have hp (i : Fin (Fintype.card s)) : ((A.submatrix e.symm e.symm) i i).re = 15 :=
      congrArg Complex.re (hi (e.symm i))
    rw [prod_congr rfl (fun i _ => hp i), prod_const, card_univ, Fintype.card_fin,
      Fintype.card_coe, hsize]
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hsize] at hle
  have hfin := hle.trans (mul_le_mul_of_nonneg_right hdA
    (by norm_num : (0 : ℝ) ≤ (15 - 10/7)^5))
  have ht' : (bound : ℝ) ≤ squaredDet H := by exact_mod_cast ht
  norm_num [bound] at hfin ht'
  linarith

/-- The competitive largest colour fibre has at least eleven vertices. -/
theorem competitive_exists_colour_fibre_eleven (H : Exponents 15) (ht : bound ≤ squaredDet H) :
    ∃ c : Phase, 11 ≤ (colourFibre H c).card := by
  obtain ⟨c,hc⟩ := competitive_exists_large_colour_fibre H ht
  refine ⟨c, ?_⟩
  by_contra! hn
  exact competitive_no_ten_colour_fibre H ht c (by omega)

end Det15
