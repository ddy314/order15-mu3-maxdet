import Det15.ThirteenSupport
import Det15.ThirteenMinors
import Det15.OrderFifteenReduction

namespace Det15

open Finset
open scoped Matrix ComplexOrder

open private gram_positive_of_competitive from Det15.GramComponents
open private complexGramNorm from Det15.ThirteenMinors

private theorem ratio_prod_bound_with_exception {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → Nat) (R : ι → ℝ) (j : ι) (l : Nat) (hjl : l ≤ g j)
    (hR : ∀ i, 0 ≤ R i) (hu : ∀ i, R i ≤ (24/25 : ℝ)^(g i)) (r : ℝ)
    (hj : R j ≤ r * (24/25 : ℝ)^(g j-l)) :
    (∏ i, R i) ≤ r * (24/25 : ℝ)^((∑ i, g i)-l) := by
  have hprod := prod_le_prod (s := univ.erase j) (fun i _ => hR i) (fun i _ => hu i)
  rw [prod_pow_eq_pow_sum] at hprod
  have hnonneg : 0 ≤ r * (24/25 : ℝ)^(g j - l) := (hR j).trans hj
  have hh := mul_le_mul hj hprod (prod_nonneg fun i _ => hR i) hnonneg
  rw [← mul_prod_erase _ _ (mem_univ j)]
  refine hh.trans_eq ?_
  rw [mul_assoc, ← pow_add]
  congr 2
  have hs := sum_erase_add (s := univ) g (mem_univ j)
  omega

private theorem fibrePartition_card {H : Exponents 15} {c : Phase} {k : Nat}
    {size : Fin k → Nat} (e : (Σ i, Fin (size i)) ≃ (colourFibre H c : Finset (Fin 15))) :
    (∑ i, size i) = (colourFibre H c).card := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e

private theorem fibreRadius_of_unit_cliques (H : Exponents 15) (c : Phase)
    (size : Fin 9 → Nat) (e : (Σ i, Fin (size i)) ≃ (colourFibre H c : Finset (Fin 15)))
    (hs : ∀ i, 0 < size i ∧ size i ≤ 2)
    (hoff : ∀ a b : Σ i, Fin (size i), a.1 ≠ b.1 → rowGram H (e a).val (e b).val = 0)
    (hunit : ∀ (i : Fin 9) (a b : Fin (size i)), a ≠ b →
      (rowGram H (e ⟨i,a⟩).val (e ⟨i,b⟩).val).norm = 9)
    (i : Fin 9) (a : Fin (size i)) :
    colourRadius H c (e ⟨i,a⟩) = 3*((size i : ℝ)-1) := by
  classical
  let s := colourFibre H c
  let F (v : s) : ℝ :=
    if v ≠ e ⟨i,a⟩ then ‖toComplex (rowGram H (e ⟨i,a⟩).val v.val)‖ else 0
  have he : colourRadius H c (e ⟨i,a⟩) = ∑ v, F v := by
    rw [colourRadius, show univ.erase (e ⟨i,a⟩) = univ.filter (· ≠ e ⟨i,a⟩) by ext; simp,
      sum_filter]
  rw [he, ← e.sum_comp F, Fintype.sum_sigma, sum_eq_single i]
  · have hsum : ∑ b : Fin (size i), F (e ⟨i,b⟩) = ∑ b ∈ univ.erase a, (3 : ℝ) := by
      rw [show univ.erase a = univ.filter (· ≠ a) by ext; simp, sum_filter]
      apply sum_congr rfl
      intro b _
      by_cases h : b = a
      · subst b
        simp [F]
      · have hne : e ⟨i,b⟩ ≠ e ⟨i,a⟩ := fun hz => h (eq_of_heq (Sigma.mk.inj_iff.mp (e.injective hz)).2)
        rw [if_pos h, show F (e ⟨i,b⟩) = ‖toComplex (rowGram H (e ⟨i,a⟩).val (e ⟨i,b⟩).val)‖ from if_pos hne]
        apply (sq_eq_sq₀ (_root_.norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)).mp
        rw [Complex.sq_norm, complexGramNorm, hunit i a b (Ne.symm h)]
        norm_num
    rw [hsum, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
      Nat.cast_sub (hs i).1]
    push_cast
    ring
  · intro j _ hj
    apply sum_eq_zero
    intro b _
    simp [F, hoff ⟨i,a⟩ ⟨j,b⟩ hj.symm]
  · simp

set_option maxHeartbeats 2000000 in
/-- Capacity nine rules out order thirteen at the inclusive determinant
threshold. Only small principal minors and connected support are used. -/
theorem competitive_no_thirteen_fibre_of_capacity_nine (H : Exponents 15)
    (ht : bound ≤ squaredDet H) (c : Phase) (hc : (colourFibre H c).card = 13)
    (hcap : ∀ t : Finset (Fin 15),
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram H i j = 0) → t.card ≤ 9) : False := by
  classical
  obtain ⟨k,size,e,hk,hpos,hoff,hcomplete⟩ := competitive_thirteen_complete_components H ht c hc hcap
  subst k
  let s := colourFibre H c
  let G := (rowGram H).map toComplex
  let A : Matrix s s ℂ := G.submatrix Subtype.val Subtype.val
  let D (i : Fin 9) : Matrix (Fin (size i)) (Fin (size i)) ℂ :=
    A.submatrix (fun j => e ⟨i,j⟩) (fun j => e ⟨i,j⟩)
  have hG : G.PosDef := gram_positive_of_competitive H ht
  have hA : A.PosDef := hG.submatrix Subtype.val_injective
  have hD (i : Fin 9) : (D i).PosDef :=
    hA.submatrix (fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2)
  have hdiag (i : Fin 9) (j : Fin (size i)) : D i j j = 15 := by
    change toComplex (rowGram H (e ⟨i,j⟩).val (e ⟨i,j⟩).val) = 15
    rw [rowGram_diag, map_natCast]
    rfl
  have hs : (∑ i, size i) = 13 := (fibrePartition_card e).trans hc
  let g (i : Fin 9) := size i - 1
  have hg : (∑ i, g i) = 4 := by
    have he (i : Fin 9) : g i + 1 = size i := Nat.sub_add_cancel (hpos i)
    have he' := sum_congr (rfl : (univ : Finset (Fin 9)) = univ) (fun i _ => he i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hs] at he'
    omega
  have hM : A.submatrix e e = Matrix.blockDiagonal' D := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases eq_or_ne i j with rfl | hne
    · rw [Matrix.blockDiagonal'_apply_eq]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne]
      change toComplex (rowGram H (e ⟨i,a⟩).val (e ⟨j,b⟩).val) = 0
      rw [hoff _ _ hne, map_zero]
  let R (i : Fin 9) := (D i).det.re / (15 : ℝ)^(size i)
  have hR_nonneg (i : Fin 9) : 0 ≤ R i :=
    div_nonneg (Complex.nonneg_iff.mp (hD i).posSemidef.det_nonneg).1 (by positivity)
  have hratio : colourPrincipalDet H c / (15 : ℝ)^13 = ∏ i, R i := by
    have hdet := congrArg Matrix.det hM
    rw [Matrix.det_submatrix_equiv_self, det_blockDiagonal'_eq_prod] at hdet
    have hreal (i : Fin 9) : (D i).det = (((D i).det.re : ℝ) : ℂ) := by
      exact Complex.ext rfl ((Complex.nonneg_iff.mp (hD i).posSemidef.det_nonneg).2.symm)
    have hp : (∏ i, (D i).det) = Complex.ofReal (∏ i, (D i).det.re) := by
      rw [Complex.ofReal_prod]
      exact prod_congr rfl (fun i _ => hreal i)
    rw [hp] at hdet
    have he := congrArg Complex.re hdet
    change colourPrincipalDet H c = _ at he
    rw [Complex.ofReal_re] at he
    simp only [R, prod_div_distrib, prod_pow_eq_pow_sum, hs, he]
  have hlo : (225874544689152 : ℝ) / 268507080078125 ≤ ∏ i, R i :=
    hratio ▸ competitive_colour_thirteen_principal_ratio H ht c hc
  have hnorm (i : Fin 9) (a b : Fin (size i)) (hne : a ≠ b) :
      Complex.normSq (D i a b) = 9 ∨ Complex.normSq (D i a b) = 27 := by
    change Complex.normSq (toComplex (rowGram H (e ⟨i,a⟩).val (e ⟨i,b⟩).val)) = 9 ∨ _
    have he : e ⟨i,a⟩ ≠ e ⟨i,b⟩ := fun h => hne (eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2)
    have hf := competitive_thirteen_edge_norm H ht c hc _ _ he (hcomplete i a b hne)
    change _ ∨ Complex.normSq (toComplex (rowGram H (e ⟨i,a⟩).val (e ⟨i,b⟩).val)) = 27
    rw [complexGramNorm]
    rcases hf with hp | hp <;> simp [hp]
  have hnine (i : Fin 9) (a b : Fin (size i)) (hne : a ≠ b) :
      9 ≤ Complex.normSq (D i a b) := by
    rcases hnorm i a b hne with h | h
    · exact h.ge
    · rw [h]
      norm_num
  have hu (i : Fin 9) : R i ≤ (24/25 : ℝ)^(g i) := by
    let z : Fin (size i) := ⟨0,hpos i⟩
    have hh := det_le_of_weighted_predecessors (D i) (hD i) (fun j => by rw [hdiag]; norm_num)
      (univ.erase z) (by
        intro j hj
        have hh := (mem_erase.mp hj).1
        have hl : z < j := by
          apply lt_of_le_of_ne (show z ≤ j from Nat.zero_le _) hh.symm
        exact ⟨z,hl,hnine i z j hl.ne⟩)
    rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin] at hh
    change (D i).det.re / (15:ℝ)^(size i) ≤ _
    exact (div_le_iff₀ (by positivity)).mpr (hh.trans_eq (mul_comm _ _))
  have hsmall (i : Fin 9) : size i ≤ 2 := by
    by_contra! hbig
    have h₃ : 3 ≤ size i := by omega
    let P := (D i).submatrix (Fin.castLE h₃) (Fin.castLE h₃)
    have hP : P.det.re ≤ 3024 := by
      apply triangle_le_of_modulus ((hD i).isHermitian.submatrix _)
      · exact fun j => hdiag i (Fin.castLE h₃ j)
      · intro a b hab
        have hh := hnorm i (Fin.castLE h₃ a) (Fin.castLE h₃ b) (Fin.castLE_injective _ |>.ne hab.ne)
        change 3 ≤ ‖D i (Fin.castLE h₃ a) (Fin.castLE h₃ b)‖ ∧
          ‖D i (Fin.castLE h₃ a) (Fin.castLE h₃ b)‖ ≤ 6
        have he := Complex.sq_norm (D i (Fin.castLE h₃ a) (Fin.castLE h₃ b))
        rcases hh with h | h <;> rw [h] at he <;> constructor <;>
          nlinarith [_root_.norm_nonneg (D i (Fin.castLE h₃ a) (Fin.castLE h₃ b))]
    let I := univ.map (Fin.castLEEmb h₃)
    let W := univ \ I
    have hW : W.card = size i - 3 := by
      rw [show W = univ \ I by rfl, card_sdiff_of_subset (subset_univ _),
        show I = univ.map (Fin.castLEEmb h₃) by rfl, card_map, card_univ, card_univ,
        Fintype.card_fin, Fintype.card_fin]
    have hm (j : Fin (size i)) (hj : j ∈ W) : 3 ≤ j.val := by
      by_contra! h
      exact (mem_sdiff.mp hj).2 (mem_map.mpr ⟨⟨_,h⟩,mem_univ _,Fin.ext rfl⟩)
    have hb := det_le_prefix_of_weighted_predecessors (D i) (hD i)
      (fun j => by rw [hdiag]; norm_num) h₃ W hm (by
        intro j hj
        let z : Fin (size i) := ⟨0,hpos i⟩
        have hl : z < j := Nat.lt_of_lt_of_le (by decide : 0 < 3) (hm j hj)
        exact ⟨z,hl,hnine i z j hl.ne⟩)
    rw [hW] at hb
    have hb' := hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity))
    have hi : R i ≤ (112/125 : ℝ) * (24/25 : ℝ)^(g i-2) := by
      change (D i).det.re / (15:ℝ)^(size i) ≤ _
      apply (div_le_iff₀ (by positivity)).mpr
      refine hb'.trans_eq ?_
      have he : size i-3 = g i-2 := by dsimp [g]; omega
      rw [he, show size i = (size i-3)+3 by omega, pow_add, ← he]
      ring
    have hd := ratio_prod_bound_with_exception g R i 2 (by dsimp [g]; omega)
      hR_nonneg hu (112/125) hi
    rw [hg] at hd
    norm_num at hd hlo
    linarith
  have hunit (i : Fin 9) (a b : Fin (size i)) (hab : a ≠ b) :
      (rowGram H (e ⟨i,a⟩).val (e ⟨i,b⟩).val).norm = 9 := by
    have hi₂ : size i = 2 := by
      have hcard := Fintype.one_lt_card_iff_nontrivial.mpr ⟨a,b,hab⟩
      rw [Fintype.card_fin] at hcard
      have hh := hsmall i
      omega
    rcases hnorm i a b hab with h₁ | h₃
    · change Complex.normSq (toComplex (rowGram H (e ⟨i,a⟩).val (e ⟨i,b⟩).val)) = 9 at h₁
      rw [complexGramNorm] at h₁
      exact_mod_cast h₁
    · let p : Fin 2 ≃ Fin (size i) := finCongr hi₂.symm
      have htwo (x : Fin (size i)) : x = a ∨ x = b := by
        let q := p.symm
        have hneq : q a ≠ q b := q.injective.ne hab
        have hcard : ∀ (x y z : Fin 2), x ≠ y → z = x ∨ z = y := by decide
        exact (hcard _ _ (q x) hneq).imp (fun h => q.injective h) (fun h => q.injective h)
      have hp : Function.Injective (fun j : Fin 2 => (![a,b] : Fin 2 → Fin (size i)) j) := by
        intro x y hz
        fin_cases x <;> fin_cases y
        · rfl
        · exact (hab hz).elim
        · exact (hab.symm hz).elim
        · rfl
      let q : Fin 2 ≃ Fin (size i) := Equiv.ofBijective (![(a : Fin (size i)),b])
        ⟨hp, fun x => (htwo x).elim (fun h => ⟨0,h.symm⟩) (fun h => ⟨1,h.symm⟩)⟩
      have hdet : (D i).det.re = 198 := by
        rw [← Matrix.det_submatrix_equiv_self q, Matrix.det_fin_two]
        change (D i a a * D i b b - D i a b * D i b a).re = _
        rw [hdiag, hdiag, ← (hD i).isHermitian.apply b a, Complex.star_def, Complex.mul_conj,
          Complex.sub_re, Complex.ofReal_re, h₃]
        norm_num
      have hi : R i ≤ (22/25 : ℝ) * (24/25 : ℝ)^(g i-1) := by
        simp [R, hdet, g, hi₂]
        norm_num
      have hd := ratio_prod_bound_with_exception g R i 1 (by simp [g,hi₂])
        hR_nonneg hu (22/25) hi
      rw [hg] at hd
      norm_num at hd hlo
      linarith
  have htotal : (∏ i, R i) ≤ (24/25 : ℝ)^4 := by
    have h := prod_le_prod (s := (univ : Finset (Fin 9))) (fun i _ => hR_nonneg i) (fun i _ => hu i)
    rwa [prod_pow_eq_pow_sum, hg] at h
  have hrad : (7/3 : ℝ) ≤ ∑ i : s, 3 / (15 + colourRadius H c i) := by
    rw [← e.sum_comp (fun i => 3 / (15 + colourRadius H c i)), Fintype.sum_sigma]
    simp_rw [fibreRadius_of_unit_cliques H c size e (fun i => ⟨hpos i, hsmall i⟩) hoff hunit,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp (i : Fin 9) : (size i : ℝ) * (3 / (15 + 3*((size i : ℝ)-1))) =
        (2 : ℝ)/15 * size i + 1/15 := by
      have hh : size i = 1 ∨ size i = 2 := by have := hpos i; have := hsmall i; omega
      rcases hh with h | h <;> norm_num [h]
    simp_rw [hp, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_cast
    rw [hs]
    norm_num
  have hf := competitive_colour_principal_bound_of_radii H ht c (7/3) hrad
  rw [hc] at hf
  have hm : colourPrincipalDet H c ≤ (15 : ℝ)^13 * (24/25)^4 := by
    rw [mul_comm]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 15^13)).mp
    rwa [hratio]
  have hh := hf.trans (mul_le_mul_of_nonneg_right hm
    (by norm_num : 0 ≤ ((15 : ℝ) - 7/3)^(15-13)))
  have ht' : (bound : ℝ) ≤ squaredDet H := by exact_mod_cast ht
  norm_num [bound] at hh ht'
  linarith

/-- With capacity nine, both sides of a competitive Gram are pure or both
have one minority vertex. -/
theorem competitive_colour_types_of_capacity_nine (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (hcap : ∀ K : Exponents 15, ∀ t : Finset (Fin 15),
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram K i j = 0) → t.card ≤ 9) :
    (PureRows H ∧ PureRows (adjointExponents H)) ∨
      ((∃ h c, SingleMinority H h c) ∧ (∃ h c, SingleMinority (adjointExponents H) h c)) := by
  apply competitive_pure_or_single_minority_both H ht
  · intro c hc
    exact competitive_no_thirteen_fibre_of_capacity_nine H ht c hc (hcap H)
  · intro c hc
    have hadj : bound ≤ squaredDet (adjointExponents H) := by rwa [squaredDet_adjointExponents]
    exact competitive_no_thirteen_fibre_of_capacity_nine _ hadj c hc (hcap _)

end Det15
