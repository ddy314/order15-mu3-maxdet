import Det15.MatchingBranch

namespace Det15

/-- Independent row and column permutations and multiplication by third roots
in the complex model. -/
def ComplexMonomialEquivalent {n : Nat} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (p q : Equiv.Perm (Fin n)) (a b : Fin n → ℂ),
    (∀ i, a i ^ 3 = 1) ∧ (∀ j, b j ^ 3 = 1) ∧
      ∀ i j, B i j = A (p i) (q j) * a i * b j

private theorem complexRoot_injective :
    Function.Injective (fun x : Phase => toComplex (root x)) := by
  have hinj : Function.Injective toComplex := by
    intro x y h
    by_contra hn
    exact (toComplex_ne_zero (sub_ne_zero.mpr hn)) (by rw [map_sub, h, sub_self])
  have hroot : Function.Injective root := by
    intro x y h
    fin_cases x <;> fin_cases y <;> trivial
  exact hinj.comp hroot

/-- The exponent and complex notions of third-root monomial equivalence agree. -/
theorem complex_monomial_iff {n : Nat} (H K : Exponents n) :
    ComplexMonomialEquivalent (complexMatrix H) (complexMatrix K) ↔ MonomialEquivalent H K := by
  constructor
  · rintro ⟨p,q,a,b,ha,hb,h⟩
    choose r hr using fun i => exists_phase (ha i)
    choose c hc using fun j => exists_phase (hb j)
    refine ⟨p,q,r,c,?_⟩
    intro i j
    apply complexRoot_injective
    change complexMatrix K i j = toComplex (root (H (p i) (q j) + r i + c j))
    rw [h, root_mul, root_mul, map_mul, map_mul, hr, hc]
    rfl
  · rintro ⟨p,q,r,c,h⟩
    refine ⟨p,q,fun i => toComplex (root (r i)), fun j => toComplex (root (c j)),
      fun i => complexRoot_cube _, fun j => complexRoot_cube _, ?_⟩
    intro i j
    change toComplex (root (K i j)) =
      toComplex (root (H (p i) (q j))) * toComplex (root (r i)) * toComplex (root (c j))
    rw [h, root_mul, root_mul, map_mul, map_mul]

/-- Exhaustiveness of the eighteen classes is equivalent in the two models. -/
theorem complex_attaining_classification_iff :
    (∀ A : Matrix (Fin 15) (Fin 15) ℂ, (∀ i j, A i j ^ 3 = 1) →
      ‖A.det‖ = 120932352 * Real.sqrt 19 →
      ∃ r : Fin 9 × Bool, ComplexMonomialEquivalent A (complexMatrix (attainingMatrices r))) ↔
    (∀ H : Exponents 15, squaredDet H = bound →
      ∃ r : Fin 9 × Bool, MonomialEquivalent H (attainingMatrices r)) := by
  constructor
  · intro h H hdet
    obtain ⟨r, hr⟩ := h (complexMatrix H) (fun i j => complexRoot_cube (H i j))
      ((complex_attaining_iff H).mpr hdet)
    exact ⟨r, (complex_monomial_iff H _).mp hr⟩
  · intro h A hA hdet
    obtain ⟨H,rfl⟩ := complex_roots_represented A hA
    obtain ⟨r, hr⟩ := h H ((complex_attaining_iff H).mp hdet)
    exact ⟨r, (complex_monomial_iff H _).mpr hr⟩

/-- Distinct representatives give distinct third-root monomial classes in the
complex model. -/
theorem complex_attainingMatrices_inequivalent {r s : Fin 9 × Bool}
    (h : ComplexMonomialEquivalent (complexMatrix (attainingMatrices r))
      (complexMatrix (attainingMatrices s))) : r = s :=
  attainingMatrices_inequivalent ((complex_monomial_iff _ _).mp h)

end Det15
