import Det15.MatchingHub
import Det15.MonomialActions
import Det15.HubEnergy
import Det15.EqualityCompletion

namespace Det15

open Finset
open scoped Matrix

private def spoke (b : Bool) : Eisenstein :=
  if b then ⟨2,1⟩ else ⟨1,-1⟩


private theorem norm_three_spoke (z : Eisenstein) (h : z.norm = 3) (b : Bool)
    (hc : (z.im : Phase) = if b then 1 else 2) :
    ∃ t : Phase, root t * z = spoke b := by
  rcases z with ⟨x,y⟩
  have hn : x^2 - x*y + y^2 = 3 := by
    simp only [QuadraticAlgebra.norm_def] at h
    linarith only [h]
  have hx : x^2 ≤ 4 := by nlinarith [sq_nonneg (x-2*y)]
  have hy : y^2 ≤ 4 := by nlinarith [sq_nonneg (2*x-y)]
  have hbox (a : ℤ) (ha : a^2 ≤ 4) : -2 ≤ a ∧ a ≤ 2 := by
    constructor <;> by_contra! h
    · have hh : 0 ≤ (a+3)*(a-3) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith
    · have hh : 0 ≤ (a+3)*(a-3) := mul_nonneg (by omega) (by omega)
      nlinarith
  obtain ⟨hx₁,hx₂⟩ := hbox x hx
  obtain ⟨hy₁,hy₂⟩ := hbox y hy
  interval_cases x <;> interval_cases y <;> try (norm_num at hn)
  all_goals
    cases b
    all_goals
      first
      | exact by decide +kernel
      | exact (show False by revert hc; decide +kernel).elim

private def matchingIndex : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15 :=
  ((Equiv.prodComm (Fin 2) (Fin 7)).trans finProdFinEquiv).sumCongr (Equiv.refl _) |>.trans finSumFinEquiv

private theorem matchingIndex_hub (j : Fin 1) : matchingIndex (.inr j) = 14 := by
  fin_cases j
  rfl

private theorem matchingIndex_leaf_ne (i : Fin 2 × Fin 7) : matchingIndex (.inl i) ≠ 14 := by
  rw [← matchingIndex_hub 0]
  exact matchingIndex.injective.ne (by simp)

private theorem standard_matching_eq (b : Bool) :
    (if b then friendshipGram.map star else friendshipGram).submatrix matchingIndex matchingIndex =
      matchingHubGram (fun _ => 1) (fun _ => spoke b) := by
  cases b
  all_goals
    apply Matrix.ext
    rintro (⟨i,k⟩|i) (⟨j,l⟩|j)
    all_goals first
      | fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel
      | fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel
      | fin_cases i <;> fin_cases j <;> fin_cases l <;> decide +kernel
      | fin_cases i <;> fin_cases j <;> decide +kernel

theorem rowGram_row_monomial {n : ℕ} (H : Exponents n)
    (p : Equiv.Perm (Fin n)) (t : Fin n → Phase) (i j : Fin n) :
    rowGram (fun i j => H (p i) j + t i) i j =
      root (t i) * rowGram H (p i) (p j) * star (root (t j)) := by
  let K : Exponents n := fun i j => H (p i) j + t i
  change rowGram K i j = _
  rw [rowGram_apply K, rowGram_apply H, mul_sum, sum_mul]
  apply sum_congr rfl
  intro k _
  change root (H (p i) k + t i - (H (p j) k + t j)) = _
  rw [show H (p i) k + t i - (H (p j) k + t j) =
    t i + (H (p i) k - H (p j) k) + (-t j) by abel, root_mul, root_mul, star_root]

private theorem root_unit (t : Phase) : root t * star (root t) = 1 := by
  rw [star_root, ← root_mul, add_neg_cancel, root_zero]

private theorem spoke_cancel {v w : Eisenstein} (b : Bool)
    (h : v * spoke b = w * spoke b) : v = w := by
  apply QuadraticAlgebra.ext
  · have h' := congrArg (fun x => (x * star (spoke b)).re) h
    simp only [mul_assoc] at h'
    have hn : spoke b * star (spoke b) = 3 := by cases b <;> decide
    rw [hn] at h'
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
      mul_zero, add_zero] at h'
    omega
  · have h' := congrArg (fun x => (x * star (spoke b)).im) h
    simp only [mul_assoc] at h'
    have hn : spoke b * star (spoke b) = 3 := by cases b <;> decide
    rw [hn] at h'
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
      mul_zero, add_zero] at h'
    omega

private theorem phase_choice (x y : Phase) : x ≠ y → x-y = if x-y = 1 then 1 else 2 := by
  fin_cases x <;> fin_cases y <;> intro hn <;> first | rfl | exact (hn rfl).elim

/-- In the matching case, equality of the determinant bound fixes all Gram
labels up to third-root row monomials and a choice of conjugate orientation. -/
theorem matching_attaining_monomial_friendship (H : Exponents 15)
    (p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15)
    (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (he : ∀ i, (e i).norm = 1) (hz : ∀ i, (z i).norm = 3)
    (hG : (rowGram H).submatrix p p = matchingHubGram e z)
    (hc : ∃ c, SingleMinority H (p (.inr 0)) c) (hdet : squaredDet H = bound) :
    ∃ (K : Exponents 15) (b : Bool), MonomialEquivalent H K ∧ rowGram K = if b then friendshipGram.map star else friendshipGram := by
  classical
  obtain ⟨c,hc⟩ := hc
  have halign := (squaredDet_le_of_matchingHub H p e z he hz hG).2.mp hdet
  have hsp (i : Fin 2 × Fin 7) : rowGram H (p (.inl i)) (p (.inr 0)) = z i :=
    congr_fun (congr_fun hG (.inl i)) (.inr 0)
  have hmod (i : Fin 2 × Fin 7) : ((z i).im : Phase) = c - rowColour H (p (.inr 0)) := by
    rw [← hsp, gram_imMod_eq_colour, hc.2 _ (p.injective.ne (by simp))]
  let b : Bool := decide (c - rowColour H (p (.inr 0)) = 1)
  have hphase : c - rowColour H (p (.inr 0)) = if b then 1 else 2 := by
    simpa only [b, decide_eq_true_eq] using phase_choice c _ hc.1.symm
  choose t ht using fun i => norm_three_spoke (z i) (hz i) b ((hmod i).trans hphase)
  have hphaseMatch (k : Fin 7) :
      root (t (0,k)) * e k * star (root (t (1,k))) = 1 := by
    apply spoke_cancel b
    calc
      _ = root (t (0,k)) * (e k * z (1,k)) := by
        rw [← ht (1,k)]
        calc
          _ = (root (t (0,k)) * e k) *
              ((root (t (1,k)) * star (root (t (1,k)))) * z (1,k)) := by ring
          _ = _ := by rw [root_unit, one_mul, mul_assoc]
      _ = spoke b := by rw [← halign k, ht]
      _ = _ := (one_mul _).symm
  let a := matchingIndex.symm.trans p
  let u : ((Fin 2 × Fin 7) ⊕ Fin 1) → Phase := Sum.elim t (fun _ => 0)
  let K : Exponents 15 := fun i j => H (a i) j + u (matchingIndex.symm i)
  refine ⟨K,b,⟨a,Equiv.refl _,u ∘ matchingIndex.symm,0, by intro i j; simp [K]⟩, ?_⟩
  have hinj : Function.Injective (fun M : Matrix (Fin 15) (Fin 15) Eisenstein =>
      M.submatrix matchingIndex matchingIndex) := by
    intro A B hAB
    apply Matrix.ext
    intro i j
    obtain ⟨i,rfl⟩ := matchingIndex.surjective i
    obtain ⟨j,rfl⟩ := matchingIndex.surjective j
    exact congr_fun (congr_fun hAB i) j
  apply hinj
  change (rowGram K).submatrix matchingIndex matchingIndex =
    (if b then friendshipGram.map star else friendshipGram).submatrix matchingIndex matchingIndex
  rw [standard_matching_eq]
  have hnew (i j : (Fin 2 × Fin 7) ⊕ Fin 1) :
      rowGram K (matchingIndex i) (matchingIndex j) =
        root (u i) * matchingHubGram e z i j * star (root (u j)) := by
    have h := rowGram_row_monomial H a (u ∘ matchingIndex.symm) (matchingIndex i) (matchingIndex j)
    have hp : ∀ i, a (matchingIndex i) = p i := fun i => by simp [a]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, hp] at h
    rw [show rowGram H (p i) (p j) = matchingHubGram e z i j from congr_fun (congr_fun hG i) j] at h
    exact h
  apply Matrix.ext
  rintro (⟨i,k⟩|i) (⟨j,l⟩|j)
  · rw [Matrix.submatrix_apply, hnew]
    rw [matchingHubGram_apply₁₁, matchingHubGram_apply₁₁]
    by_cases hk : k = l
    · subst l
      fin_cases i <;> fin_cases j
      · simp only [u, Sum.elim_inl, Matrix.blockDiagonal_apply, if_true]
        change root (t (0,k)) * 15 * star (root (t (0,k))) = 15
        rw [mul_comm _ (15 : Eisenstein), mul_assoc, root_unit, mul_one]
      · simp only [u, Sum.elim_inl, Matrix.blockDiagonal_apply, if_true]
        change root (t (0,k)) * (3 * e k) * star (root (t (1,k))) = 3 * 1
        simpa only [mul_left_comm, mul_assoc] using congrArg (fun w : Eisenstein => 3*w) (hphaseMatch k)
      · have ht' := congrArg star (hphaseMatch k)
        rw [star_mul, star_mul, star_star, star_one] at ht'
        simp only [u, Sum.elim_inl, Matrix.blockDiagonal_apply, if_true]
        change root (t (1,k)) * (3 * star (e k)) * star (root (t (0,k))) = 3 * star (1 : Eisenstein)
        rw [star_one]
        calc
          _ = 3 * (root (t (1,k)) * (star (e k) * star (root (t (0,k))))) := by ring
          _ = _ := by rw [ht', mul_one]
      · simp only [u, Sum.elim_inl, Matrix.blockDiagonal_apply, if_true]
        change root (t (1,k)) * 15 * star (root (t (1,k))) = 15
        rw [mul_comm _ (15 : Eisenstein), mul_assoc, root_unit, mul_one]
    · simp [Matrix.blockDiagonal_apply, hk]
  · rw [Matrix.submatrix_apply, hnew, matchingHubGram_apply₁₂, matchingHubGram_apply₁₂]
    simpa [u] using ht (i,k)
  · rw [Matrix.submatrix_apply, hnew, matchingHubGram_apply₂₁, matchingHubGram_apply₂₁]
    have heq := congrArg star (ht (j,l))
    simpa [u, mul_comm] using heq
  · rw [Matrix.submatrix_apply, hnew, matchingHubGram_apply₂₂, matchingHubGram_apply₂₂]
    simp [u]

/-- Either matching Gram orientation reduces to a canonical paired factor,
with conjugation recorded in the output. -/
theorem matching_attaining_monomial_paired (H : Exponents 15)
    (p : ((Fin 2 × Fin 7) ⊕ Fin 1) ≃ Fin 15)
    (e : Fin 7 → Eisenstein) (z : Fin 2 × Fin 7 → Eisenstein)
    (he : ∀ i, (e i).norm = 1) (hz : ∀ i, (z i).norm = 3)
    (hG : (rowGram H).submatrix p p = matchingHubGram e z)
    (hc : ∃ c, SingleMinority H (p (.inr 0)) c) (hdet : squaredDet H = bound) :
    ∃ (K : Exponents 15) (b : Bool),
      FriendshipPairedFactor K ∧ MonomialEquivalent H (if b then conjugateExponents K else K) := by
  obtain ⟨A,b,hHA,hA⟩ := matching_attaining_monomial_friendship H p e z he hz hG hc hdet
  cases b
  · obtain ⟨K,hAK,hK⟩ := friendship_factor_paired (by simpa using hA)
    exact ⟨K,false,hK,hHA.trans hAK⟩
  · have hc : rowGram (conjugateExponents A) = friendshipGram := by
      rw [rowGram_conjugateExponents, hA]
      exact Matrix.ext fun i j => star_star _
    obtain ⟨K,hAK,hK⟩ := friendship_factor_paired hc
    exact ⟨K,true,hK,hHA.trans (by simpa only [if_true, conjugateExponents_conjugate] using hAK.conjugate)⟩

end Det15
