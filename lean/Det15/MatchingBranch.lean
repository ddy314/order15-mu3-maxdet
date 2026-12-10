import Det15.Results
import Det15.FanoFactorComplete

namespace Det15

open Finset
open scoped Matrix ComplexOrder

open private gram_positive_of_competitive from Det15.GramComponents
open private blockDiagonal_psd from Det15.OneSided

private def complexMatch (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![15, z; star z, 15]

private theorem complexMatch_map (e : Eisenstein) :
    (matchingPair e).map toComplex = complexMatch (3 * toComplex e) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matchingPair, complexMatch, toComplex_star,
      show toComplex (3 : Eisenstein) = 3 from map_natCast toComplex 3,
      show toComplex (15 : Eisenstein) = 15 from map_natCast toComplex 15]

private theorem complexMatch_det (z : ℂ) :
    (complexMatch z).det = ((225 - Complex.normSq z : ℝ) : ℂ) := by
  rw [complexMatch, Matrix.det_fin_two_of, Complex.star_def, Complex.mul_conj]
  push_cast
  ring

private theorem complexMatch_upper (z : ℂ) (d : ℝ) (hd : 0 < d)
    (h : Complex.normSq z ≤ d^2) :
    (((15 + d : ℝ) : ℂ) • 1 - complexMatch z).PosSemidef := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![(d : ℂ), -z; -star z, (d : ℂ)]
  have hU : (((15 + d : ℝ) : ℂ) • 1 - complexMatch z) = U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, complexMatch, Matrix.sub_apply, Matrix.smul_apply]
  rw [hU]
  let Q : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (fun _ => ((d^2 - Complex.normSq z : ℝ) : ℂ))
  have hQ : Q.PosSemidef := Matrix.PosSemidef.diagonal
    (fun _ => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr h, rfl⟩)
  have he : Uᴴ * U + Q = ((2*d : ℝ) : ℂ) • U := by
    ext i j
    have hz : z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := Complex.mul_conj z
    have hz' : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := (mul_comm _ _).trans hz
    fin_cases i <;> fin_cases j <;>
      simp [U, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
    · linear_combination hz
    · ring
    · ring
    · linear_combination hz'
  have hp := (Matrix.posSemidef_conjTranspose_mul_self U).add hQ
  rw [he] at hp
  have hs := hp.smul (show 0 ≤ (2*d)⁻¹ by positivity)
  rw [show ((2*d : ℝ) : ℂ) • U = (2*d : ℝ) • U from rfl, smul_smul,
    inv_mul_cancel₀ (by positivity : (2*d : ℝ) ≠ 0), one_smul] at hs
  exact hs

private theorem blockDiagonal_nonneg {ι m : Type} [DecidableEq ι] [Fintype ι]
    [Fintype m] [DecidableEq m] (A : ι → Matrix m m ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (Matrix.blockDiagonal A).PosSemidef := by
  have hp := (blockDiagonal_psd A hA).submatrix (Prod.toSigma ∘ Prod.swap)
  rwa [Matrix.blockDiagonal'_submatrix_eq_blockDiagonal] at hp

private theorem match_norm (z : Eisenstein) : Complex.normSq (toComplex z) = (z.norm : ℝ) := by
  have h := congrArg Complex.re (toComplex_norm z)
  simpa only [Complex.star_def, Complex.mul_conj, Complex.intCast_re, Complex.ofReal_re] using h.symm

private theorem match_entry_norm (e : Eisenstein) :
    Complex.normSq (3 * toComplex e) = 9 * (e.norm : ℝ) := by
  rw [map_mul, match_norm]
  norm_num [Complex.normSq]

private theorem match_pair_norm_lower (e : Eisenstein) (he : e ≠ 0) :
    1 ≤ e.norm := by
  have h0 := norm_nonneg e
  have hn := mt norm_eq_zero.mp he
  omega

private theorem match_pair_nonunit (e : Eisenstein) (he : e ≠ 0) (h : e.norm ≠ 1) :
    3 ≤ e.norm := by
  have h2 := no_odd_two_norm 1 (by decide) 0 e
  norm_num at h2
  have h1 := match_pair_norm_lower e he
  omega

/-- On the single-minority matching branch, meeting the determinant threshold
forces every edge and spoke to have its minimum norm. -/
theorem matching_gram_threshold (H : Exponents 15) (hdet : bound ≤ squaredDet H)
    (p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15)
    (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (he : ∀ i, e i ≠ 0) (hz : ∀ i, (z i).norm % 9 = 3)
    (hG : (rowGram H).submatrix p p = matchingHubGram e z) :
    squaredDet H = bound ∧ (∀ i, (e i).norm = 1) ∧ ∀ i, (z i).norm = 3 := by
  classical
  let A := Matrix.blockDiagonal fun i => complexMatch (3 * toComplex (e i))
  let B : Matrix (Fin 2 × Fin 7) (Fin 1) ℂ := fun i _ => toComplex (z i)
  let C : Matrix (Fin 1) (Fin 1) ℂ := (15 : ℂ) • 1
  let G := Matrix.fromBlocks A B Bᴴ C
  have hGb : ((rowGram H).map toComplex).submatrix p p = G := by
    rw [Matrix.submatrix_map, hG]
    have hc15 : toComplex (15 : Eisenstein) = 15 := map_natCast toComplex 15
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        rw [Matrix.map_apply, matchingHubGram_apply₁₁, show G (.inl i) (.inl j) = A i j from rfl]
        simp only [A, Matrix.blockDiagonal_apply]
        split
        · simpa [Matrix.map_apply] using
            congrFun (congrFun (complexMatch_map (e i.2)) i.1) j.1
        · simp
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => exact toComplex_star _
      | inr j =>
        have hj : j = i := Subsingleton.elim _ _
        subst j
        simp [G, C, matchingHubGram_apply₂₂, Matrix.smul_apply, hc15]
  have hGp : G.PosDef := hGb ▸ (gram_positive_of_competitive H hdet).submatrix p.injective
  have hA : A.PosDef := hGp.submatrix Sum.inl_injective
  have hGdet : G.det.re = (squaredDet H : ℝ) := by
    rw [← hGb, Matrix.det_submatrix_equiv_self,
      show ((rowGram H).map toComplex).det = toComplex (rowGram H).det from
        (RingHom.map_det toComplex.toRingHom (rowGram H)).symm,
      det_rowGram, AlgHom.commutes]
    exact Complex.intCast_re _
  have hpair (i : Fin 7) : (complexMatch (3 * toComplex (e i))).PosDef := by
    let f : Fin 2 → Fin 2 × Fin 7 := fun j => (j,i)
    have h := hA.submatrix (e := f) (fun _ _ h => congrArg Prod.fst h)
    have hsub : A.submatrix f f = complexMatch (3 * toComplex (e i)) := by
      ext a b
      change (Matrix.blockDiagonal (fun k => complexMatch (3 * toComplex (e k)))) (a,i) (b,i) = _
      exact Matrix.blockDiagonal_apply_eq _ _ _ _
    rwa [hsub] at h
  let d (i : Fin 7) : ℝ := 225 - 9 * ((e i).norm : ℝ)
  have hdi (i : Fin 7) : (complexMatch (3 * toComplex (e i))).det = (d i : ℂ) := by
    rw [complexMatch_det, match_entry_norm]
  have hd0 (i : Fin 7) : 0 < d i := by
    have hh := (hpair i).det_pos
    rw [hdi, Complex.lt_def] at hh
    simpa only [Complex.zero_re, Complex.ofReal_re] using hh.1
  have hd216 (i : Fin 7) : d i ≤ 216 := by
    have h : (1 : ℝ) ≤ (e i).norm := by exact_mod_cast match_pair_norm_lower _ (he i)
    dsimp [d]
    linarith
  have hAdet : A.det.re = ∏ i, d i := by
    simp only [A, Matrix.det_blockDiagonal, hdi, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hup (l : ℝ) (hl : 0 < l) (hh : ∀ i, 9 * ((e i).norm : ℝ) ≤ l^2) :
      ((((15+l : ℝ) : ℂ) • 1) - A).PosSemidef := by
    have hp := blockDiagonal_nonneg
      (fun i : Fin 7 => (((15+l : ℝ) : ℂ) • 1) - complexMatch (3 * toComplex (e i)))
      (fun i => complexMatch_upper _ _ hl (by rw [match_entry_norm]; exact hh i))
    change (Matrix.blockDiagonal ((((15+l : ℝ) : ℂ) • (1 : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ)) -
      (fun i => complexMatch (3 * toComplex (e i))))).PosSemidef at hp
    simpa only [Matrix.blockDiagonal_sub, Matrix.blockDiagonal_smul, Matrix.blockDiagonal_one, A] using hp
  let spokeSum : ℝ := ∑ i, ((z i).norm : ℝ)
  have hspoke (i : Fin 2 × Fin 7) : (3 : ℝ) ≤ (z i).norm := by
    have hn := norm_nonneg (z i)
    exact_mod_cast (show (3 : ℤ) ≤ (z i).norm by have hm := hz i; omega)
  have hsum : 42 ≤ spokeSum := by
    have hh := sum_le_sum (s := (univ : Finset (Fin 2 × Fin 7))) (fun i _ => hspoke i)
    norm_num at hh ⊢
    exact hh
  have hschur (l : ℝ) (hl : 0 < l) (hh : ∀ i, 9 * ((e i).norm : ℝ) ≤ l^2)
      (t : ℝ) (ht : t ≤ spokeSum / (15 + l)) :
      (squaredDet H : ℝ) ≤ (∏ i, d i) * (15 - t) := by
    have hq (j : Fin 1) : t ≤ ((Bᴴ * A⁻¹ * B) j j).re := by
      apply ht.trans
      have hb := cross_quadratic_lower_of_upper B hA (by positivity : 0 < 15+l) (hup l hl hh) j
      simpa only [B, match_norm, spokeSum] using hb
    have hg := det_le_schur_diagonal hGp (show ∀ j : Fin 1, (C j j).re = 15 by simp [C]) hq
    change G.det.re ≤ _ at hg
    simpa only [hGdet, hAdet, Fintype.card_fin, pow_one] using hg
  have hdetR : (bound : ℝ) ≤ (squaredDet H : ℝ) := by exact_mod_cast hdet
  have hunit : ∀ i, (e i).norm = 1 := by
    by_contra! hn
    obtain ⟨i,hi⟩ := hn
    have h3 : (3 : ℝ) ≤ (e i).norm := by exact_mod_cast match_pair_nonunit _ (he i) hi
    have h198 : d i ≤ 198 := by dsimp [d]; linarith
    have hprod : (∏ j, d j) ≤ (198 : ℝ) * 216^6 := by
      have hle (j : Fin 7) : d j ≤ if j = i then (198 : ℝ) else 216 := by
        split
        · next hj => simpa [hj] using h198
        · exact hd216 j
      have hh := prod_le_prod (s := (univ : Finset (Fin 7)))
        (fun j _ => (hd0 j).le) (fun j _ => hle j)
      refine hh.trans_eq ?_
      rw [← prod_erase_mul _ _ (mem_univ i),
        prod_congr rfl (g := fun _ => (216 : ℝ)) (fun j hj => if_neg (mem_erase.mp hj).1),
        if_pos rfl, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        mul_comm]
    have hg := hschur 15 (by norm_num)
      (fun j => by have h := hd0 j; dsimp [d] at h; nlinarith) (42 / 30) (by linarith)
    have hn := hg.trans (mul_le_mul_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 15 - 42/30))
    norm_num [bound] at hdetR hn
    linarith
  have had : (∏ j, d j) = (216 : ℝ)^7 := by
    have h : ∀ j, d j = 216 := by intro j; norm_num [d, hunit]
    simp [h]
  have hmin : ∀ i, (z i).norm = 3 := by
    by_contra! hb
    obtain ⟨i,hi⟩ := hb
    have h12 : (12 : ℝ) ≤ (z i).norm := by
      have hn := norm_nonneg (z i)
      have hm := hz i
      exact_mod_cast (show (12 : ℤ) ≤ (z i).norm by omega)
    have h51 : 51 ≤ spokeSum := by
      have hle (j : Fin 2 × Fin 7) :
          (if j = i then (12 : ℝ) else 3) ≤ ((z j).norm : ℝ) := by
        split
        · next hj => simpa [hj] using h12
        · exact hspoke j
      have hh := sum_le_sum (s := (univ : Finset (Fin 2 × Fin 7))) (fun j _ => hle j)
      have hsum' : (∑ j : Fin 2 × Fin 7, if j = i then (12 : ℝ) else 3) = 51 := by
        rw [← sum_erase_add _ _ (mem_univ i),
          sum_congr rfl (g := fun _ => (3 : ℝ)) (fun j hj => if_neg (mem_erase.mp hj).1),
          if_pos rfl, sum_const, card_erase_of_mem (mem_univ i), card_univ]
        norm_num
      rwa [hsum'] at hh
    have hg := hschur 3 (by norm_num) (by intro j; simp [hunit]; norm_num) (51 / 18) (by linarith)
    rw [had] at hg
    norm_num [bound] at hdetR hg
    linarith
  exact ⟨le_antisymm (squaredDet_le_of_matchingHub H p e z hunit hmin hG).1 hdet, hunit, hmin⟩

/-- The minimal matching Gram has the energy used by the Fano factor replay. -/
theorem energy_eq_105_of_matching_gram (H : Exponents 15)
    (p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15)
    (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (he : ∀ i, (e i).norm = 1) (hz : ∀ i, (z i).norm = 3)
    (hG : (rowGram H).submatrix p p = matchingHubGram e z) : energy H = 105 := by
  let G := matchingHubGram e z
  have hq := twiceEnergy_eq_two_mul H
  unfold twiceEnergy at hq
  have hs : (∑ i, ∑ j, (rowGram H i j).norm) = ∑ i, ∑ j, (G i j).norm := by
    rw [← p.sum_comp (fun i => ∑ j, (rowGram H i j).norm)]
    apply sum_congr rfl
    intro i _
    rw [← p.sum_comp (fun j => (rowGram H (p i) j).norm)]
    exact sum_congr rfl (fun j _ =>
      congrArg QuadraticAlgebra.norm (congrFun (congrFun hG i) j))
  have h15 : (15 : Eisenstein).norm = 225 := by decide
  have h3 : (3 : Eisenstein).norm = 9 := by decide
  have hm (a : Fin 2) (i : Fin 7) :
      ∑ j : Fin 2 × Fin 7, (G (.inl (a,i)) (.inl j)).norm = 234 := by
    rw [Fintype.sum_prod_type]
    have hterm (b : Fin 2) :
        (∑ j : Fin 7, (G (.inl (a,i)) (.inl (b,j))).norm) = (matchingPair (e i) a b).norm := by
      simp only [G, matchingHubGram_apply₁₁, Matrix.blockDiagonal_apply', apply_ite,
        QuadraticAlgebra.norm_zero]
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    simp only [hterm, Fin.sum_univ_two]
    fin_cases a <;>
      simp [matchingPair, Matrix.of_apply, h15, h3, he, map_mul, QuadraticAlgebra.norm_star]
  have hr (i : Fin 2 × Fin 7) : (∑ j, (G (.inl i) j).norm) = 237 := by
    obtain ⟨a,i⟩ := i
    rw [Fintype.sum_sum_type, hm]
    simp [G, matchingHubGram_apply₁₂, hz]
  have hh (i : Fin 1) : (∑ j, (G (.inr i) j).norm) = 267 := by
    rw [Fintype.sum_sum_type]
    simp [G, matchingHubGram_apply₂₁, matchingHubGram_apply₂₂, QuadraticAlgebra.norm_star, hz, h15]
  rw [hs, Fintype.sum_sum_type] at hq
  simp only [hr, hh, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at hq
  omega

/-- Complete the matching branch of both the global determinant bound and the
equality classification once the majority support is known to be seven pairs. -/
theorem matching_branch_complete (H : Exponents 15) (hdet : bound ≤ squaredDet H)
    (p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15)
    (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (he : ∀ i, e i ≠ 0) (hz : ∀ i, (z i).norm % 9 = 3)
    (hG : (rowGram H).submatrix p p = matchingHubGram e z) :
    squaredDet H = bound ∧ ∃ r : Fin 9 × Bool, MonomialEquivalent H (attainingMatrices r) := by
  obtain ⟨ht,he',hz'⟩ := matching_gram_threshold H hdet p e z he hz hG
  exact ⟨ht, attaining_105_complete H (energy_eq_105_of_matching_gram H p e z he' hz' hG) ht⟩

/-- The one-minority branch with seven majority edges and no other internal
edges meets the competitive threshold only in the classified equality case. -/
theorem single_minority_matching_complete (H : Exponents 15) (hdet : bound ≤ squaredDet H)
    (p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15) (c : Phase)
    (hc : SingleMinority H (p (.inr 0)) c)
    (hpair : ∀ k : Fin 7, rowGram H (p (.inl (0,k))) (p (.inl (1,k))) ≠ 0)
    (hoff : ∀ i j : Fin 2 × Fin 7, i.2 ≠ j.2 →
      rowGram H (p (.inl i)) (p (.inl j)) = 0) :
    squaredDet H = bound ∧ energy H = 105 ∧ ∃ r : Fin 9 × Bool, MonomialEquivalent H (attainingMatrices r) := by
  have hcolour (a : Fin 2 × Fin 7) : rowColour H (p (.inl a)) = c :=
    hc.2 _ (p.injective.ne Sum.inl_ne_inr)
  have hedge (k : Fin 7) : ∃ e : Eisenstein,
      rowGram H (p (.inl (0,k))) (p (.inl (1,k))) = 3 * e :=
    (gram_colour_arithmetic H (by decide) _ _).1
      ((hcolour (0,k)).trans (hcolour (1,k)).symm)
  choose e he using hedge
  let z (i : Fin 2 × Fin 7) := rowGram H (p (.inl i)) (p (.inr 0))
  have he' (k : Fin 7) : e k ≠ 0 := by
    intro hz
    exact hpair k (by rw [he, hz, mul_zero])
  have hz (i : Fin 2 × Fin 7) : (z i).norm % 9 = 3 := by
    have hr := (gram_colour_arithmetic H (by decide) (p (.inl i)) (p (.inr 0))).2
    simpa only [z, hcolour i, if_neg hc.1.symm] using hr
  have hGram : (rowGram H).submatrix p p = matchingHubGram e z := by
    apply Matrix.ext
    rintro (⟨i,k⟩ | i) (⟨j,l⟩ | j)
    · rw [matchingHubGram_apply₁₁, Matrix.blockDiagonal_apply]
      change rowGram H (p (.inl (i,k))) (p (.inl (j,l))) = _
      by_cases hkl : k = l
      · subst l
        rw [if_pos rfl]
        fin_cases i <;> fin_cases j
        · exact rowGram_diag H _
        · exact he k
        · change rowGram H (p (.inl (1,k))) (p (.inl (0,k))) = 3 * star (e k)
          rw [← rowGram_star_apply, he, star_mul, star_ofNat, mul_comm]
        · exact rowGram_diag H _
      · rw [if_neg hkl]
        exact hoff _ _ hkl
    · rw [matchingHubGram_apply₁₂, Subsingleton.elim j (0 : Fin 1)]
      rfl
    · rw [matchingHubGram_apply₂₁, Subsingleton.elim i (0 : Fin 1)]
      exact (rowGram_star_apply H _ _).symm
    · rw [matchingHubGram_apply₂₂, Subsingleton.elim j i]
      exact rowGram_diag H _


  obtain ⟨ht,heU,hzU⟩ := matching_gram_threshold H hdet p e z he' hz hGram
  have hq := energy_eq_105_of_matching_gram H p e z heU hzU hGram
  exact ⟨ht, hq, attaining_105_complete H hq ht⟩

/-- Taking the adjoint exchanges the two Grams and preserves the determinant threshold. -/
theorem squaredDet_adjointExponents {n : ℕ} (H : Exponents n) :
    squaredDet (adjointExponents H) = squaredDet H := by
  have h := congrArg Matrix.det (rowGram_adjointExponents H)
  rw [det_rowGram, columnGram, Matrix.det_mul, mul_comm, ← Matrix.det_mul,
    ← rowGram, det_rowGram] at h
  exact congrArg QuadraticAlgebra.re h

/-- The verified classification follows if every matrix at the inclusive
threshold has a seven-pair single-minority Gram on at least one side. -/
theorem global_order_fifteen_of_matching_coverage
    (cover : ∀ H : Exponents 15, bound ≤ squaredDet H →
      ∃ (b : Bool) (p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15) (c : Phase),
        let K := if b then adjointExponents H else H
        SingleMinority K (p (.inr 0)) c ∧
        (∀ k : Fin 7, rowGram K (p (.inl (0,k))) (p (.inl (1,k))) ≠ 0) ∧
        (∀ i j : Fin 2 × Fin 7, i.2 ≠ j.2 →
          rowGram K (p (.inl i)) (p (.inl j)) = 0)) :
    (∀ H : Exponents 15, squaredDet H ≤ bound) ∧
    (∀ A : Matrix (Fin 15) (Fin 15) ℂ, (∀ i j, A i j ^ 3 = 1) →
      ‖A.det‖ ≤ 120932352 * Real.sqrt 19) ∧
    (∀ H : Exponents 15, squaredDet H = bound →
      ∃ r : Fin 9 × Bool, MonomialEquivalent H (attainingMatrices r)) := by
  have hstrong (H : Exponents 15) (ht : bound ≤ squaredDet H) :
      squaredDet H = bound ∧ ∃ r : Fin 9 × Bool, MonomialEquivalent H (attainingMatrices r) := by
    obtain ⟨b,p,c,hc,hpair,hoff⟩ := cover H ht
    cases b
    · obtain ⟨hd,_,hr⟩ := single_minority_matching_complete H ht p c hc hpair hoff
      exact ⟨hd,hr⟩
    · let K := adjointExponents H
      have htK : bound ≤ squaredDet K := by simpa only [K, squaredDet_adjointExponents] using ht
      obtain ⟨hd,hq,_⟩ := single_minority_matching_complete K htK p c hc hpair hoff
      rw [show energy K = energy H from energy_adjoint H] at hq
      have hdet : squaredDet H = bound := (squaredDet_adjointExponents H).symm.trans hd
      exact ⟨hdet, attaining_105_complete H hq hdet⟩
  have hUpper (H : Exponents 15) : squaredDet H ≤ bound := by
    by_cases ht : bound ≤ squaredDet H
    · exact (hstrong H ht).1.le
    · omega
  exact ⟨hUpper, complex_upper_bound_iff.mpr hUpper,
    fun H ht => (hstrong H ht.ge).2⟩

end Det15
