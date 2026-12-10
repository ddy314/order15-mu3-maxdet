import Det15.Classification

namespace Det15

theorem MonomialEquivalent.trans {n : ℕ} {A B C : Exponents n}
    (hAB : MonomialEquivalent A B) (hBC : MonomialEquivalent B C) :
    MonomialEquivalent A C := by
  obtain ⟨p,q,r,c,h₁⟩ := hAB
  obtain ⟨p',q',r',c',h₂⟩ := hBC
  refine ⟨p'.trans p,q'.trans q,fun i => r (p' i) + r' i,fun j => c (q' j) + c' j,?_⟩
  intro i j
  rw [h₂, h₁]
  simp only [Equiv.trans_apply]
  abel

theorem MonomialEquivalent.conjugate {n : ℕ} {A B : Exponents n}
    (h : MonomialEquivalent A B) :
    MonomialEquivalent (conjugateExponents A) (conjugateExponents B) := by
  obtain ⟨p,q,r,c,hh⟩ := h
  refine ⟨p,q,-r,-c,?_⟩
  intro i j
  change -B i j = -A (p i) (q j) + -r i + -c j
  rw [hh]
  abel

@[simp]
theorem conjugateExponents_conjugate {n : ℕ} (H : Exponents n) :
    conjugateExponents (conjugateExponents H) = H :=
  Matrix.ext fun _ _ => neg_neg _

theorem rowGram_conjugateExponents {n : ℕ} (H : Exponents n) :
    rowGram (conjugateExponents H) = (rowGram H).map star := by
  apply Matrix.ext
  intro i j
  rw [rowGram_apply, Matrix.map_apply, rowGram_apply, star_sum]
  apply Finset.sum_congr rfl
  intro k _
  change root (-H i k - -H j k) = star (root (H i k - H j k))
  rw [star_root]
  congr 1
  abel

end Det15
