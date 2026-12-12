import Det15.OneSided
import Det15.ColourPrincipalCut

namespace Det15

open Finset
open scoped Matrix ComplexOrder

open private gram_positive_of_competitive from Det15.GramComponents

/-- A diagonal entry of a positive principal block can alone supply a lower
bound on a cross quadratic form. -/
theorem single_cross_lower {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℂ} (hA : A.PosDef)
    (B : Matrix n m ℂ) (i : n) (j : m) :
    Complex.normSq (B i j) / (A i i).re ≤ ((Bᴴ * A⁻¹ * B) j j).re := by
  classical
  let Q := Bᴴ * A⁻¹ * B
  let M := Matrix.fromBlocks A B Bᴴ Q
  have hM : M.PosSemidef := by
    let _ := hA.isUnit.invertible
    apply (Matrix.PosDef.fromBlocks₁₁ B Q hA).mpr
    simpa [Q] using (Matrix.PosSemidef.zero : (0 : Matrix m m ℂ).PosSemidef)
  let f : Fin 2 → n ⊕ m := ![.inl i, .inr j]
  have hsub := (hM.submatrix f).det_nonneg
  have hdet := (Complex.nonneg_iff.mp hsub).1
  have him : (A i i).im = 0 := (Complex.nonneg_iff.mp hA.diag_pos.le).2.symm
  rw [Matrix.det_fin_two] at hdet
  change 0 ≤ (A i i * Q j j - B i j * star (B i j)).re at hdet
  rw [Complex.sub_re, Complex.mul_re, him, zero_mul, sub_zero, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re] at hdet
  have hi : 0 < (A i i).re := (Complex.pos_iff.mp hA.diag_pos).1
  apply (div_le_iff₀ hi).mpr
  linarith

private theorem last_vertex_schur {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ}
    (hA : A.PosDef) (diag : ∀ i, (A i i).re = 15) (i : Fin n)
    (h : 9 ≤ Complex.normSq (A i.castSucc (Fin.last n))) :
    A.det.re ≤ (dropLast A).det.re * ((15 : ℝ) * (24/25)) := by
  let p : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  let D := dropLast A
  let X : Matrix (Fin n) (Fin 1) ℂ := fun i _ => A i.castSucc (Fin.last n)
  let C : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => A (Fin.last n) (Fin.last n)
  have hD : D.PosDef := hA.submatrix (Fin.castSucc_injective n)
  have hblock : A.submatrix p p = Matrix.fromBlocks D X Xᴴ C := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact (hA.isHermitian.apply (Fin.last n) j.castSucc).symm
    · have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i j
      rfl
  have hp : (Matrix.fromBlocks D X Xᴴ C).PosDef :=
    hblock ▸ hA.submatrix p.injective
  have hc (j : Fin 1) : (C j j).re = 15 := diag _
  have hcross (j : Fin 1) : (3 : ℝ)/5 ≤ ((Xᴴ * D⁻¹ * X) j j).re := by
    have hq := single_cross_lower hD X i j
    have hd : (D i i).re = 15 := diag _
    rw [hd] at hq
    exact (show (3 : ℝ)/5 ≤ Complex.normSq (X i j) / 15 by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 15)).mpr
      change 3 / 5 * 15 ≤ Complex.normSq (A i.castSucc (Fin.last n))
      linarith).trans hq
  have he := det_le_schur_diagonal hp hc hcross
  rw [← hblock, Matrix.det_submatrix_equiv_self, Fintype.card_fin, pow_one] at he
  convert he using 1
  ring

/-- Relative to a leading principal block, each later vertex with a
preceding entry of squared modulus at least nine gives a factor (24/25). -/
theorem det_le_prefix_of_weighted_predecessors {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosDef) (diag : ∀ i, (A i i).re = 15) (hm : m ≤ n) (S : Finset (Fin n))
    (hSm : ∀ j ∈ S, m ≤ j.val)
    (hS : ∀ j ∈ S, ∃ i, i < j ∧ 9 ≤ Complex.normSq (A i j)) :
    A.det.re ≤ (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det.re *
      (15 : ℝ)^(n-m) * (24/25)^S.card := by
  induction n generalizing m with
  | zero =>
    have he : m = 0 := by omega
    subst m
    have he : S = ∅ := Subsingleton.elim _ _
    simp [he]
  | succ n ih =>
    by_cases he : m = n+1
    · subst m
      have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun j hj =>
        (not_le_of_gt j.isLt) (hSm j hj))
      simp [he]
    let s := S.preimage (Fin.castSuccEmb : Fin n ↪ Fin (n+1)) Fin.castSuccEmb.injective.injOn
    have hs (i : Fin n) : i ∈ s ↔ i.castSucc ∈ S := by simp [s]
    have hD : (dropLast A).PosDef := hA.submatrix (Fin.castSucc_injective n)
    have hm' : m ≤ n := by omega
    have hbound := ih (dropLast A) hD (fun i => diag _) hm' s
      (fun i hi => hSm i.castSucc ((hs i).mp hi)) (by
      intro j hj
      obtain ⟨i, hij, hi⟩ := hS j.castSucc ((hs j).mp hj)
      have hlt : i.val < n := lt_trans (show i.val < j.val from hij) j.isLt
      exact ⟨⟨i.val, hlt⟩, hij, hi⟩)
    have he : s.map Fin.castSuccEmb = S.erase (Fin.last n) := by
      ext x
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [Fin.castSucc_ne_last]
      · rw [mem_map, mem_erase]
        constructor
        · rintro ⟨j, hj, hij⟩
          have hj' : j = i := Fin.castSucc_injective n hij
          exact ⟨Fin.castSucc_ne_last _, (hs i).mp (hj' ▸ hj)⟩
        · intro hi
          exact ⟨i, (hs i).mpr hi.2, rfl⟩
    have hcard : s.card = (S.erase (Fin.last n)).card := by rw [← he, card_map]
    have hsub : (dropLast A).submatrix (Fin.castLE hm') (Fin.castLE hm') =
        A.submatrix (Fin.castLE hm) (Fin.castLE hm) := rfl
    rw [hsub] at hbound
    by_cases hx : Fin.last n ∈ S
    · obtain ⟨i,hj,hi⟩ := hS _ hx
      have hlt : i.val < n := hj
      have hh := last_vertex_schur hA diag ⟨i.val, hlt⟩ hi
      have hpos : 0 ≤ (15 : ℝ) * (24/25) := by norm_num
      have hsuc : S.card = s.card + 1 := by
        have hpos := card_pos.mpr ⟨_, hx⟩
        rw [hcard, card_erase_of_mem hx]
        omega
      rw [hsuc, show n+1-m = (n-m)+1 by omega, pow_succ (15 : ℝ), pow_succ (24/25 : ℝ)]
      exact (hh.trans (mul_le_mul_of_nonneg_right hbound hpos)).trans_eq (by ring)
    · rw [erase_eq_of_notMem hx] at hcard
      have hh := det_le_dropLast_mul hA
      rw [diag] at hh
      rw [← hcard, show n+1-m = (n-m)+1 by omega, pow_succ (15 : ℝ)]
      exact (hh.trans (mul_le_mul_of_nonneg_right hbound (by norm_num))).trans_eq (by ring)

/-- Every vertex with a preceding entry of squared modulus at least nine
contributes a factor of at most (24/25) to the normalized determinant. -/
theorem det_le_of_weighted_predecessors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosDef) (diag : ∀ i, (A i i).re = 15) (S : Finset (Fin n))
    (hS : ∀ j ∈ S, ∃ i, i < j ∧ 9 ≤ Complex.normSq (A i j)) :
    A.det.re ≤ (15 : ℝ)^n * (24/25)^S.card := by
  simpa using det_le_prefix_of_weighted_predecessors A hA diag (Nat.zero_le n)
    S (fun i _ => Nat.zero_le i.val) hS

/-- A lower bound for a normalized colour determinant excludes too many
vertices with an earlier same-colour neighbour. -/
theorem competitive_colour_forbids_predecessors_of_ratio {n m : Nat} (H : Exponents 15)
    (ht : bound ≤ squaredDet H) (c : Phase)
    (hratio : (24/25 : ℝ)^m < colourPrincipalDet H c / (15:ℝ)^n)
    (e : Fin n ≃ (colourFibre H c : Finset (Fin 15))) (S : Finset (Fin n)) (hcard : m ≤ S.card)
    (hS : ∀ j ∈ S, ∃ i, i < j ∧ rowGram H (e i).val (e j).val ≠ 0) : False := by
  let G := (rowGram H).map toComplex
  let A := G.submatrix (fun i => (e i).val) (fun i => (e i).val)
  have hG : G.PosDef := gram_positive_of_competitive H ht
  have hA : A.PosDef := hG.submatrix (Subtype.val_injective.comp e.injective)
  have hdiag (i : Fin n) : (A i i).re = 15 := by
    change (toComplex (rowGram H (e i).val (e i).val)).re = 15
    rw [rowGram_diag, map_natCast]
    norm_num
  have hS' (j : Fin n) (hj : j ∈ S) : ∃ i, i < j ∧ 9 ≤ Complex.normSq (A i j) := by
    obtain ⟨i,hij,hi⟩ := hS j hj
    have hcolour := (mem_filter.mp (e i).property).2.trans (mem_filter.mp (e j).property).2.symm
    have hm := (gram_colour_arithmetic H (by decide) (e i).val (e j).val).2
    rw [if_pos hcolour] at hm
    let v := rowGram H (e i).val (e j).val
    have hnonneg : 0 ≤ v.norm := norm_nonneg v
    have hne : v.norm ≠ 0 := mt norm_eq_zero.mp hi
    change v.norm % 9 = 0 at hm
    have h9 : 9 ≤ v.norm := by omega
    refine ⟨i, hij, ?_⟩
    change (9 : ℝ) ≤ Complex.normSq (toComplex v)
    have hh := congrArg Complex.re (toComplex_norm v)
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.intCast_re] at hh
    rw [← hh]
    exact_mod_cast h9
  have hd := det_le_of_weighted_predecessors A hA hdiag S hS'
  have hp : (24/25 : ℝ)^S.card ≤ (24/25 : ℝ)^m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hh := hd.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have he : A.det.re = colourPrincipalDet H c := by
    change ((((rowGram H).map toComplex).submatrix Subtype.val Subtype.val).submatrix e e).det.re = _
    rw [Matrix.det_submatrix_equiv_self]
    rfl
  apply (not_le_of_gt hratio)
  rw [div_le_iff₀ (by positivity)]
  exact he ▸ hh.trans_eq (mul_comm _ _)

/-- Any ordering of a thirteen-row colour block with five vertices linked to
earlier vertices rules out the determinant threshold. -/
theorem competitive_colour_thirteen_forbids_five_predecessors (H : Exponents 15)
    (ht : bound ≤ squaredDet H) (c : Phase) (hc : (colourFibre H c).card = 13)
    (e : Fin 13 ≃ (colourFibre H c : Finset (Fin 15))) (S : Finset (Fin 13)) (hcard : 5 ≤ S.card)
    (hS : ∀ j ∈ S, ∃ i, i < j ∧ rowGram H (e i).val (e j).val ≠ 0) : False := by
  apply competitive_colour_forbids_predecessors_of_ratio H ht c _ e S hcard hS
  exact (by norm_num : (24/25 : ℝ)^5 < 225874544689152 / 268507080078125).trans_le
    (competitive_colour_thirteen_principal_ratio H ht c hc)

/-- Any ordering of a fourteen-row colour block with eight vertices linked to
earlier vertices rules out the determinant threshold. -/
theorem competitive_colour_fourteen_forbids_eight_predecessors (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (c : Phase) (hc : (colourFibre H c).card = 14)
    (e : Fin 14 ≃ (colourFibre H c : Finset (Fin 15))) (S : Finset (Fin 14)) (hcard : 8 ≤ S.card)
    (hS : ∀ j ∈ S, ∃ i, i < j ∧ rowGram H (e i).val (e j).val ≠ 0) : False := by
  apply competitive_colour_forbids_predecessors_of_ratio H ht c _ e S hcard hS
  exact (by norm_num : (24/25 : ℝ)^8 < 1045715484672 / 1434326171875).trans_le
    (competitive_colour_fourteen_principal_ratio H ht c hc)

end Det15
