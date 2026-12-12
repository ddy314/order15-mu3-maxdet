import Det15.PredecessorBound

namespace Det15

open Finset
open scoped Matrix ComplexOrder

open private gram_positive_of_competitive from Det15.GramComponents

private theorem complexGramNorm (z : Eisenstein) : Complex.normSq (toComplex z) = (z.norm : ℝ) := by
  have h := congrArg Complex.re (toComplex_norm z)
  simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.intCast_re] using h.symm

/-- The order-thirteen principal determinant cutoff retains only weights one
and three in the normalized nonzero same-colour entries. -/
theorem competitive_thirteen_edge_norm (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (c : Phase) (hc : (colourFibre H c).card = 13)
    (i j : colourFibre H c) (hij : i ≠ j) (hn : rowGram H i.val j.val ≠ 0) :
    (rowGram H i.val j.val).norm = 9 ∨ (rowGram H i.val j.val).norm = 27 := by
  classical
  let S := colourFibre H c
  let G := (rowGram H).map toComplex
  let A : Matrix S S ℂ := G.submatrix Subtype.val Subtype.val
  have hG : G.PosDef := gram_positive_of_competitive H ht
  have hA : A.PosDef := hG.submatrix Subtype.val_injective
  let e := Fintype.equivFin S
  let f : Fin 2 → S := ![i,j]
  have hf : Function.Injective f := by
    intro u v h
    fin_cases u <;> fin_cases v
    · rfl
    · exact (hij (show i = j from h)).elim
    · exact (hij.symm (show j = i from h)).elim
    · rfl
  have hd (i : S) : A i i = 15 := by
    change toComplex (rowGram H i.val i.val) = 15
    rw [rowGram_diag, map_natCast]
    rfl
  have hs (w : Fin (Fintype.card S)) : ((A.submatrix e.symm e.symm) w w).re = 15 := by
    change (A (e.symm w) (e.symm w)).re = 15
    rw [hd]
    norm_num
  have hb := det_le_principal_of_const_diag (hA.submatrix e.symm.injective) (by norm_num) hs
    (e.injective.comp hf)
  rw [Matrix.det_submatrix_equiv_self, Matrix.submatrix_submatrix,
    show (⇑e.symm ∘ (⇑e ∘ f)) = f by funext k; simp,
    show Fintype.card S = 13 from (Fintype.card_coe _).trans hc] at hb
  have hfdet : (A.submatrix f f).det.re = 225 - Complex.normSq (A i j) := by
    rw [Matrix.det_fin_two]
    change (A i i * A j j - A i j * A j i).re = _
    rw [hd, hd, ← hA.isHermitian.apply j i, Complex.star_def, Complex.mul_conj,
      Complex.sub_re, Complex.ofReal_re]
    norm_num
  rw [hfdet] at hb
  change colourPrincipalDet H c ≤ _ at hb
  have hratio := competitive_colour_thirteen_principal_ratio H ht c hc
  have hnorm : Complex.normSq (A i j) < 36 := by
    norm_num at hb hratio
    linarith
  change Complex.normSq (toComplex (rowGram H i.val j.val)) < 36 at hnorm
  rw [complexGramNorm] at hnorm
  have h36 : (rowGram H i.val j.val).norm < 36 := by exact_mod_cast hnorm
  have hci : rowColour H i.val = c := (mem_filter.mp i.2).2
  have hcj : rowColour H j.val = c := (mem_filter.mp j.2).2
  have hm := (gram_colour_arithmetic H (by decide) i.val j.val).2
  rw [if_pos (hci.trans hcj.symm)] at hm
  obtain ⟨z,hz,he⟩ := gram_label_mem H i.val j.val (hci.trans hcj.symm) hn
  have hh : (rowGram H i.val j.val).norm = 9 * z.norm := by
    rw [he, map_mul, show (3 : Eisenstein).norm = 9 by decide]
  have hnz : z.norm ∈ ({1,3,4,7,9,13,16,25} : Finset ℤ) := by
    rw [← componentLabels_norms]
    exact List.mem_toFinset.mpr (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))
  simp only [mem_insert, mem_singleton] at hnz
  omega

/-- Hadamard's determinant bound for a triangle with three nonzero edges
can be sharpened to (3024) when the edge moduli lie in ([3,6]). -/
theorem triangle_le_of_modulus {A : Matrix (Fin 3) (Fin 3) ℂ}
    (h : A.IsHermitian) (hd : ∀ i, A i i = 15)
    (hmag : ∀ i j, i < j → 3 ≤ ‖A i j‖ ∧ ‖A i j‖ ≤ 6) : A.det.re ≤ 3024 := by
  let x := A 0 1
  let y := A 0 2
  let z := A 1 2
  have h10 : A 1 0 = star x := (h.apply 1 0).symm
  have h20 : A 2 0 = star y := (h.apply 2 0).symm
  have h21 : A 2 1 = star z := (h.apply 2 1).symm
  have he : A.det = 3375 - 15 * (x * star x + y * star y + z * star z) +
      (x*z*star y + star (x*z*star y)) := by
    rw [Matrix.det_fin_three]
    simp only [hd, h10, h20, h21, star_mul, star_star]
    change _ = 3375 - 15 * (x * star x + y * star y + z * star z) +
      (x*z*star y + y * (star z * star x))
    ring
  have hr : A.det.re = 3375 - 15 * (‖x‖^2 + ‖y‖^2 + ‖z‖^2) + 2 * (x*z*star y).re := by
    norm_num [he, Complex.star_def, Complex.mul_conj, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.conj_re, Complex.sq_norm]
    ring
  have hab := hmag 0 1 (by decide)
  have hac := hmag 0 2 (by decide)
  have hbc := hmag 1 2 (by decide)
  change 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 6 at hab
  change 3 ≤ ‖y‖ ∧ ‖y‖ ≤ 6 at hac
  change 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 6 at hbc
  have hterm : (x*z*star y).re ≤ ‖x‖*‖y‖*‖z‖ := by
    have hh := (le_abs_self _).trans (Complex.abs_re_le_norm (x*z*star y))
    rw [norm_mul, norm_mul, norm_star] at hh
    simpa only [mul_right_comm] using hh
  have hxyz : ‖x‖*‖y‖*‖z‖ ≤ 27 + 36*(‖x‖-3) + 18*(‖y‖-3) + 9*(‖z‖-3) := by
    have h₁ : (‖x‖-3) * (‖y‖*‖z‖) ≤ (‖x‖-3)*36 :=
      mul_le_mul_of_nonneg_left
        (by exact (mul_le_mul hac.2 hbc.2 (by positivity) (by norm_num)).trans_eq (by norm_num))
        (sub_nonneg.mpr hab.1)
    have h₂ : 3*(‖y‖-3)*‖z‖ ≤ 3*(‖y‖-3)*6 :=
      mul_le_mul_of_nonneg_left hbc.2 (mul_nonneg (by norm_num) (sub_nonneg.mpr hac.1))
    linarith
  rw [hr]
  nlinarith [sq_nonneg (‖x‖-3), sq_nonneg (‖y‖-3), sq_nonneg (‖z‖-3),
    hab.1, hac.1, hbc.1]

end Det15
