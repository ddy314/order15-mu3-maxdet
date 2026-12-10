import Det15.TriangleObstruction
import Mathlib.Tactic.NoncommRing

namespace Det15

open Finset
open scoped Matrix

open private triangleDefect_pair_left triangleDefect_pair_right
  triangleDefect_triangle_left triangleDefect_triangle_right from Det15.TriangleObstruction

private abbrev PairIndex := Bool × Fin 3

private theorem root_injective_local : Function.Injective root := by
  have h : ∀ a b : Phase, root a = root b → a = b := by decide +kernel
  exact fun a b => h a b

private theorem polarity_groups_balanced (s : PairIndex → Bool)
    (h : (∑ i, root (polarity (s i))) = -3) (b : Bool) :
    (univ.filter (fun i => s i = b)).card = 3 := by
  have hcheck : ∀ s : PairIndex → Bool, (∑ i, root (polarity (s i))) = -3 →
      ∀ b, (univ.filter (fun i => s i = b)).card = 3 := by decide +kernel
  exact hcheck s h b

private theorem column_profile_balance
    (H : TrianglePairIndex → TrianglePairIndex → Phase)
    (central : Phase) (phase : PairIndex → Phase) (sign : PairIndex → Bool)
    (hcentral : ∀ i j : Fin 3, H (.inl i) (.inl j) = central)
    (hprofile : ∀ (i : PairIndex) (a : Fin 2) (j : Fin 3),
      H (.inl j) (pairVertex i.1 i.2 a) = phase i - polarity (sign i) * (j.val : Phase))
    (hgram : indexedInner H (.inl 0) (.inl 1) = -3) :
    ∀ b, (univ.filter (fun i => sign i = b)).card = 3 := by
  have hunit : root central * star (root central) = 1 := by
    rw [← root_sub, sub_self, root_zero]
  have h3 : (∑ j : Fin 3, root (H (.inl 0) (.inl j)) * star (root (H (.inl 1) (.inl j)))) = 3 := by
    simp only [hcentral, hunit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  unfold indexedInner at hgram
  rw [Fintype.sum_sum_type, h3] at hgram
  have he : (∑ q : Bool × Fin 3 × Fin 2,
      root (H (.inl 0) (.inr q)) * star (root (H (.inl 1) (.inr q)))) =
      2 * ∑ i : PairIndex, root (polarity (sign i)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro g _
    apply sum_congr rfl
    intro i _
    change (root (H (.inl 0) (pairVertex g i 0)) * star (root (H (.inl 1) (pairVertex g i 0))) +
      root (H (.inl 0) (pairVertex g i 1)) * star (root (H (.inl 1) (pairVertex g i 1)))) =
      2 * root (polarity (sign (g,i)))
    rw [hprofile (g,i), hprofile (g,i), hprofile (g,i), hprofile (g,i)]
    simp only [← root_sub, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero,
      show (1 : Fin 3).val = 1 from rfl, Nat.cast_one, mul_one, sub_sub_cancel, two_mul]
  rw [he] at hgram
  have hs : (∑ i : PairIndex, root (polarity (sign i))) = -3 := by
    have h := congrArg toComplex hgram
    simp only [map_add, map_mul, map_neg, show toComplex (2 : Eisenstein) = 2 from map_natCast toComplex 2,
      show toComplex (3 : Eisenstein) = 3 from map_natCast toComplex 3] at h
    by_contra he
    apply toComplex_ne_zero (sub_ne_zero.mpr he)
    rw [map_sub, map_neg, show toComplex (3 : Eisenstein) = 3 from map_natCast toComplex 3]
    linear_combination (1/2 : ℂ) * h
  exact polarity_groups_balanced sign hs

private noncomputable def firstBySign (s : PairIndex → Bool)
    (h : ∀ b, (univ.filter (fun i => s i = b)).card = 3) (b : Bool) :
    Fin 3 ≃ {i : PairIndex // s i = b} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_subtype, h])

private noncomputable def groupPairs (s : PairIndex → Bool)
    (h : ∀ b, (univ.filter (fun i => s i = b)).card = 3) : PairIndex ≃ PairIndex :=
  ((Equiv.sigmaEquivProd Bool (Fin 3)).symm.trans
    (Equiv.sigmaCongrRight (firstBySign s h))).trans (Equiv.sigmaFiberEquiv s)

private theorem groupPairs_sign (s : PairIndex → Bool)
    (h : ∀ b, (univ.filter (fun i => s i = b)).card = 3) (g : Bool) (i : Fin 3) :
    s (groupPairs s h (g,i)) = g :=
  (firstBySign s h g i).2

private def pairRelabel (p : PairIndex ≃ PairIndex) : TrianglePairIndex ≃ TrianglePairIndex :=
  let a := Equiv.prodAssoc Bool (Fin 3) (Fin 2)
  (Equiv.refl (Fin 3)).sumCongr (a.symm.trans ((p.prodCongr (Equiv.refl _)).trans a))

private theorem pairRelabel_triangle (p : PairIndex ≃ PairIndex) (j : Fin 3) :
    pairRelabel p (.inl j) = .inl j := rfl

private theorem pairRelabel_pair (p : PairIndex ≃ PairIndex) (g : Bool) (i : Fin 3) (a : Fin 2) :
    pairRelabel p (pairVertex g i a) = pairVertex (p (g,i)).1 (p (g,i)).2 a := rfl

private theorem canonical_defect_intertwines (X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein)
    (hR' : X * Xᴴ = (15 : Eisenstein) • 1 + (3 : Eisenstein) • triangleDefect)
    (hC' : Xᴴ * X = (15 : Eisenstein) • 1 + (3 : Eisenstein) • triangleDefect) :
    triangleDefect * X = X * triangleDefect := by
  let D : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := (15 : Eisenstein) • 1 +
    (3 : Eisenstein) • triangleDefect
  change X * Xᴴ = D at hR'
  change Xᴴ * X = D at hC'
  have hh : D * X = X * D := calc
    D * X = (X * Xᴴ) * X := congrArg (· * X) hR'.symm
    _ = X * (Xᴴ * X) := Matrix.mul_assoc _ _ _
    _ = X * D := congrArg (X * ·) hC'
  simp only [D, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, add_right_inj] at hh
  apply Matrix.ext
  intro i j
  have he := congrFun (congrFun hh i) j
  change (3 : Eisenstein) * (triangleDefect * X) i j = 3 * (X * triangleDefect) i j at he
  have hc := congrArg toComplex he
  simp only [map_mul, show toComplex (3 : Eisenstein) = 3 from map_natCast toComplex 3] at hc
  by_contra hn
  exact toComplex_ne_zero (sub_ne_zero.mpr hn)
    (by rw [map_sub, mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) hc, sub_self])

/-- Both Grams cannot have the canonical triangle and matching defects.
This theorem assumes the phases of the defect entries are already normalized
to the negative unit on the triangles and the positive unit on the pairs. -/
theorem no_canonical_triangle_matching_defects
    (H : TrianglePairIndex → TrianglePairIndex → Phase)
    (hR : let X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := fun i j => root (H i j)
      X * Xᴴ = (15 : Eisenstein) • 1 + (3 : Eisenstein) • triangleDefect)
    (hC : let X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := fun i j => root (H i j)
      Xᴴ * X = (15 : Eisenstein) • 1 + (3 : Eisenstein) • triangleDefect) : False := by
  classical
  let X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := fun i j => root (H i j)
  let D : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := (15 : Eisenstein) • 1 +
    (3 : Eisenstein) • triangleDefect
  have hR' : X * Xᴴ = D := hR
  have hC' : Xᴴ * X = D := hC
  have hcomm := canonical_defect_intertwines X hR' hC'
  have hinner (i j : TrianglePairIndex) : indexedInner H i j = D i j := by
    have he := congrFun (congrFun hR' i) j
    change (X * Xᴴ) i j = D i j at he
    rw [Matrix.mul_apply] at he
    exact he
  have htri (i j : Fin 3) : indexedInner H (.inl i) (.inl j) = if i = j then 15 else -3 := by
    rw [hinner]
    by_cases h : i = j <;> simp [D, triangleDefect, Matrix.add_apply, Matrix.smul_apply, h]
  obtain ⟨central,hcentral⟩ := triangle_central_block_constant H hcomm htri
  obtain ⟨hswap,hrows,hcols⟩ := triangle_matching_intertwiner X hcomm
  have hprofiles (side : Bool) (u : PairIndex) : ∃ (s : Phase) (g : Bool), ∀ j : Fin 3,
      (if side then H (pairVertex u.1 u.2 0) (.inl j) else H (.inl j) (pairVertex u.1 u.2 0)) =
        s - polarity g * (j.val : Phase) := by
    apply triangle_fourier_profile_of_sum_zero
    cases side
    · exact hcols u.1 u.2 0
    · exact hrows u.1 u.2 0
  choose shift sign hprofile using hprofiles
  have hrowprofile (u : PairIndex) (a : Fin 2) (j : Fin 3) :
      H (pairVertex u.1 u.2 a) (.inl j) = shift true u - polarity (sign true u) * (j.val : Phase) := by
    have hp := hprofile true u j
    cases a using Fin.cases with
    | zero => exact hp
    | succ a =>
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      have hh := congrFun (congrFun hcomm (pairVertex u.1 u.2 0)) (Sum.inl j)
      rw [triangleDefect_pair_left, triangleDefect_triangle_right, hrows, sub_zero] at hh
      have he : H (pairVertex u.1 u.2 1) (.inl j) =
          H (pairVertex u.1 u.2 0) (.inl j) := root_injective_local (by simpa only [sub_zero] using hh)
      exact he.trans hp
  have hcolprofile (u : PairIndex) (a : Fin 2) (j : Fin 3) :
      H (.inl j) (pairVertex u.1 u.2 a) = shift false u - polarity (sign false u) * (j.val : Phase) := by
    have hp := hprofile false u j
    cases a using Fin.cases with
    | zero => exact hp
    | succ a =>
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      have hh := congrFun (congrFun hcomm (Sum.inl j)) (pairVertex u.1 u.2 0)
      rw [triangleDefect_triangle_left, triangleDefect_pair_right, hcols, sub_zero] at hh
      exact (root_injective_local hh.symm).trans hp
  have hcolbal := column_profile_balance H central (shift false) (sign false)
    hcentral hcolprofile (by simpa using htri 0 1)
  let HT (i j : TrianglePairIndex) := H j i
  have hTinner : indexedInner HT (.inl 0) (.inl 1) = -3 := by
    have hh := congrFun (congrFun hC' (Sum.inl (1 : Fin 3))) (Sum.inl (0 : Fin 3))
    unfold indexedInner
    calc
      _ = (Xᴴ * X) (.inl (1 : Fin 3)) (.inl (0 : Fin 3)) := by
        rw [Matrix.mul_apply]
        exact sum_congr rfl (fun k _ => mul_comm _ _)
      _ = -3 := by
        rw [hh]
        have hne : (Sum.inl 1 : TrianglePairIndex) ≠ .inl 0 := by decide
        simp [D, triangleDefect, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne]
  have hrowbal := column_profile_balance HT central (shift true) (sign true)
    (fun i j => hcentral j i) hrowprofile hTinner
  let p := groupPairs (sign true) hrowbal
  let q := groupPairs (sign false) hcolbal
  let K (i j : TrianglePairIndex) := H (pairRelabel p i) (pairRelabel q j)
  have hin (i j : TrianglePairIndex) : indexedInner K i j =
      indexedInner H (pairRelabel p i) (pairRelabel p j) := by
    unfold indexedInner
    exact (pairRelabel q).sum_comp
      (fun k => root (H (pairRelabel p i) k) * star (root (H (pairRelabel p j) k)))
  have hin' (i j : TrianglePairIndex) : indexedInner K i j = D (pairRelabel p i) (pairRelabel p j) :=
    (hin i j).trans (hinner _ _)
  apply no_normalized_triangle_matching_gram K (fun g i => shift true (p (g,i)))
    (fun g i => shift false (q (g,i))) central
  · exact hcentral
  · intro g i a j
    simp only [K, pairRelabel_pair, pairRelabel_triangle]
    rw [hrowprofile (p (g,i)), groupPairs_sign (sign true) hrowbal]
  · intro g i a j
    simp only [K, pairRelabel_pair, pairRelabel_triangle]
    rw [hcolprofile (q (g,i)), groupPairs_sign (sign false) hcolbal]
  · intro g i h j
    simp only [K, pairRelabel_pair]
    have h₀ := hswap (p (g,i)).1 (p (g,i)).2 0 (q (h,j)).1 (q (h,j)).2 0
    have h₁ := hswap (p (g,i)).1 (p (g,i)).2 0 (q (h,j)).1 (q (h,j)).2 1
    exact ⟨root_injective_local h₀, root_injective_local h₁⟩
  · intro g i
    rw [hin', pairRelabel_pair, pairRelabel_pair]
    simp [D, triangleDefect, pairVertex, Matrix.add_apply, Matrix.smul_apply,
      show (1 - (0 : Fin 2)) = 1 by decide]
  · intro g i a j
    rw [hin', pairRelabel_pair]
    change D (pairVertex (p (g,i)).1 (p (g,i)).2 a) (.inl j) = 0
    simp [D, triangleDefect, pairVertex, Matrix.add_apply, Matrix.smul_apply]
  · intro i j a b
    rw [hin', pairRelabel_pair, pairRelabel_pair]
    have hne : p (true,i) ≠ p (false,j) := p.injective.ne (by simp)
    have hne' : (p (true,i)).1 ≠ (p (false,j)).1 ∨ (p (true,i)).2 ≠ (p (false,j)).2 := by
      by_contra! he
      exact hne (Prod.ext he.1 he.2)
    rcases hne' with hn | hn <;>
      simp [D, triangleDefect, pairVertex, Matrix.add_apply, Matrix.smul_apply, hn]


/-- The two sign choices of a cube-root unit. -/
def phaseSign (s : Bool) : Eisenstein := if s then -1 else 1

private theorem phaseSign_sq (b : Bool) : phaseSign b * phaseSign b = 1 := by
  cases b <;> simp [phaseSign]

private theorem phaseSign_star (b : Bool) : star (phaseSign b) = phaseSign b := by
  cases b <;> simp [phaseSign]

private theorem phaseSign_cancel (r s t : Bool) (a b : Phase)
    (h : phaseSign r * phaseSign t * root a = phaseSign s * phaseSign t * root b) : r = s := by
  have hc : ∀ (r s t : Bool) (a b : Phase),
      phaseSign r * phaseSign t * root a = phaseSign s * phaseSign t * root b → r = s := by
    decide +kernel
  exact hc r s t a b h

private theorem signed_triangle_sum_bound (v : Fin 3 → Phase) (s : Fin 3 → Bool) :
    (∑ j, phaseSign (s j) * root (v j)).norm ≤ 9 ∧
      ((∑ j, phaseSign (s j) * root (v j)).norm = 9 →
        ∀ i, phaseSign (s i) * root (v i) = phaseSign (s 0) * root (v 0)) := by
  revert v s
  decide +kernel

private theorem signed_central_constant
    (H : TrianglePairIndex → TrianglePairIndex → Phase)
    (r c : TrianglePairIndex → Bool)
    (X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein)
    (hX : ∀ i j, X i j = phaseSign (r i) * phaseSign (c j) * root (H i j))
    (hcomm : triangleDefect * X = X * triangleDefect)
    (hGram : ∀ i j : Fin 3, (X * Xᴴ) (.inl i) (.inl j) = if i = j then 15 else -3) :
    ∀ i j : Fin 3, X (.inl i) (.inl j) = X (.inl 0) (.inl 0) := by
  let S (j : TrianglePairIndex) := ∑ i : Fin 3, X (.inl i) j
  have hS := (triangle_matching_intertwiner X hcomm).2.2
  have hnorm : (∑ j : Fin 3, (S (.inl j)).norm) = 27 := by
    have hprod : (∑ j, S j * star (S j)) = (27 : Eisenstein) := by
      calc
        _ = ∑ j : TrianglePairIndex, ∑ i : Fin 3, ∑ k : Fin 3,
            X (.inl i) j * star (X (.inl k) j) := by
          apply sum_congr rfl
          intro j _
          dsimp only [S]
          rw [star_sum, sum_mul_sum]
        _ = ∑ i : Fin 3, ∑ k : Fin 3, (X * Xᴴ) (.inl i) (.inl k) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [sum_comm]
          exact sum_congr rfl (fun i _ => sum_comm)
        _ = 27 := by
          simp only [hGram, Fin.sum_univ_three]
          decide +kernel
    have hN : (∑ j, (S j).norm) = 27 := by
      simp_rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← map_sum] at hprod
      exact congrArg QuadraticAlgebra.re hprod
    rw [Fintype.sum_sum_type] at hN
    have hzero (j : Bool × Fin 3 × Fin 2) : S (.inr j) = 0 := hS j.1 j.2.1 j.2.2
    simp only [hzero, QuadraticAlgebra.norm_zero, sum_const_zero, add_zero] at hN
    exact hN
  have hb (j : Fin 3) :
      (S (.inl j)).norm ≤ 9 ∧ ((S (.inl j)).norm = 9 → ∀ i, X (.inl i) (.inl j) = X (.inl 0) (.inl j)) := by
    let v (i : Fin 3) := H (.inl i) (.inl j)
    let s (i : Fin 3) := xor (r (.inl i)) (c (.inl j))
    have he (i : Fin 3) : X (.inl i) (.inl j) = phaseSign (s i) * root (v i) := by
      rw [hX]
      have ht : ∀ a b, phaseSign a * phaseSign b = phaseSign (xor a b) := by decide
      rw [ht]
    simp only [S, he]
    exact signed_triangle_sum_bound v s
  have hcol (i j : Fin 3) : X (.inl i) (.inl j) = X (.inl 0) (.inl j) := by
    apply (hb j).2
    rw [Fin.sum_univ_three] at hnorm
    have h0 := (hb 0).1
    have h1 := (hb 1).1
    have h2 := (hb 2).1
    have h0' : (S (.inl 0)).norm = 9 := by omega
    have h1' : (S (.inl 1)).norm = 9 := by omega
    have h2' : (S (.inl 2)).norm = 9 := by omega
    fin_cases j
    · exact h0'
    · exact h1'
    · exact h2'
  have hrow_sum (j : Fin 3) : S (.inl j) = ∑ k : Fin 3, X (.inl 0) (.inl k) := by
    have hh := congrFun (congrFun hcomm (Sum.inl (0 : Fin 3))) (Sum.inl j)
    rw [triangleDefect_triangle_left, triangleDefect_triangle_right, sub_right_inj] at hh
    exact hh
  have hs3 (j : Fin 3) : S (.inl j) = 3 * X (.inl 0) (.inl j) := by
    simp only [S, hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  intro i j
  refine (hcol i j).trans ?_
  have hsum := (hrow_sum j).trans (hrow_sum 0).symm
  rw [hs3, hs3] at hsum
  have he := congrArg toComplex hsum
  simp only [map_mul, show toComplex (3 : Eisenstein) = 3 from map_natCast toComplex 3] at he
  by_contra hn
  exact toComplex_ne_zero (sub_ne_zero.mpr hn)
    (by rw [map_sub, mul_left_cancel₀ (show (3 : ℂ) ≠ 0 by norm_num) he, sub_self])

/-- The canonical obstruction also applies after independent row and column
sign changes. The Gram forces the signs to be constant within each component. -/
theorem no_signed_canonical_triangle_matching_defects
    (H : TrianglePairIndex → TrianglePairIndex → Phase) (r c : TrianglePairIndex → Bool)
    (X : Matrix TrianglePairIndex TrianglePairIndex Eisenstein)
    (hX : ∀ i j, X i j = phaseSign (r i) * phaseSign (c j) * root (H i j))
    (hR : X * Xᴴ = (15 : Eisenstein) • 1 + (3 : Eisenstein) • triangleDefect)
    (hC : Xᴴ * X = (15 : Eisenstein) • 1 + (3 : Eisenstein) • triangleDefect) : False := by
  let D : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := (15 : Eisenstein) • 1 +
    (3 : Eisenstein) • triangleDefect
  let M : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := fun i j => root (H i j)
  have hcomm := canonical_defect_intertwines X hR hC
  obtain ⟨_,hrows,hcols⟩ := triangle_matching_intertwiner X hcomm
  have hGram (i j : Fin 3) : (X * Xᴴ) (.inl i) (.inl j) = if i = j then 15 else -3 := by
    rw [hR]
    by_cases h : i = j <;> simp [triangleDefect, Matrix.add_apply, Matrix.smul_apply, h]
  have hcentral := signed_central_constant H r c X hX hcomm hGram
  have hrc (i : Fin 3) : r (.inl i) = r (.inl 0) := by
    have hh := hcentral i 0
    rw [hX, hX] at hh
    exact phaseSign_cancel _ _ _ _ _ hh
  have hcc (j : Fin 3) : c (.inl j) = c (.inl 0) := by
    have hh := hcentral 0 j
    rw [hX, hX, mul_comm (phaseSign (r _)) (phaseSign (c _)),
      mul_comm (phaseSign (r _)) (phaseSign (c _))] at hh
    exact phaseSign_cancel _ _ _ _ _ hh
  have hrp (g : Bool) (i : Fin 3) : r (pairVertex g i 1) = r (pairVertex g i 0) := by
    have hh := congrFun (congrFun hcomm (pairVertex g i 0)) (Sum.inl (0 : Fin 3))
    rw [triangleDefect_pair_left, triangleDefect_triangle_right, hrows] at hh
    simp only [sub_zero] at hh
    rw [hX, hX] at hh
    exact phaseSign_cancel _ _ _ _ _ hh
  have hcp (g : Bool) (i : Fin 3) : c (pairVertex g i 1) = c (pairVertex g i 0) := by
    have hh := congrFun (congrFun hcomm (Sum.inl (0 : Fin 3))) (pairVertex g i 0)
    rw [triangleDefect_triangle_left, triangleDefect_pair_right, hcols] at hh
    simp only [sub_zero] at hh
    rw [hX, hX,
      mul_comm (phaseSign (r _)) (phaseSign (c _)),
      mul_comm (phaseSign (r _)) (phaseSign (c _))] at hh
    exact phaseSign_cancel _ _ _ _ _ hh.symm
  have hstarSign (s : TrianglePairIndex → Bool)
      (ht : ∀ i : Fin 3, s (.inl i) = s (.inl 0))
      (hp : ∀ g i, s (pairVertex g i 1) = s (pairVertex g i 0)) (i j : TrianglePairIndex) :
      (phaseSign (s i) * phaseSign (s j)) * D i j = D i j := by
    by_cases hz : D i j = 0
    · rw [hz, mul_zero]
    have he : s i = s j := by
      cases i with
      | inl i =>
        cases j with
        | inl j => rw [ht i, ht j]
        | inr j => exact (hz (by simp [D, triangleDefect, Matrix.add_apply, Matrix.smul_apply])).elim
      | inr i =>
        cases j with
        | inl j => exact (hz (by simp [D, triangleDefect, Matrix.add_apply, Matrix.smul_apply])).elim
        | inr j =>
          obtain ⟨g,k,a⟩ := i
          obtain ⟨h,l,b⟩ := j
          by_cases he : (g,k) = (h,l)
          · obtain ⟨hg,hk⟩ := Prod.mk.inj he
            subst h
            subst l
            change s (pairVertex g k a) = s (pairVertex g k b)
            fin_cases a <;> fin_cases b <;> simp [hp]
          · exfalso
            apply hz
            have hne : (g,k,a) ≠ (h,l,b) :=
              fun h => he (congrArg (fun q : Bool × Fin 3 × Fin 2 => (q.1,q.2.1)) h)
            have hswap : (g,k,1-a) ≠ (h,l,b) :=
              fun h => he (congrArg (fun q : Bool × Fin 3 × Fin 2 => (q.1,q.2.1)) h)
            simp [D, triangleDefect, Matrix.add_apply, Matrix.smul_apply, hne, hswap]
    rw [he, phaseSign_sq, one_mul]
  have hm (i j : TrianglePairIndex) : M i j = phaseSign (r i) * phaseSign (c j) * X i j := by
    rw [hX]
    change root (H i j) =
      phaseSign (r i) * phaseSign (c j) * (phaseSign (r i) * phaseSign (c j) * root (H i j))
    calc
      _ = (phaseSign (r i) * phaseSign (r i)) * (phaseSign (c j) * phaseSign (c j)) *
          root (H i j) := by rw [phaseSign_sq, phaseSign_sq, one_mul, one_mul]
      _ = _ := by ring
  apply no_canonical_triangle_matching_defects H
  · apply Matrix.ext
    intro i j
    change (M * Mᴴ) i j = D i j
    have hh : (M * Mᴴ) i j = (phaseSign (r i) * phaseSign (r j)) * (X * Xᴴ) i j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [hm i k, hm j k, star_mul, star_mul, phaseSign_star, phaseSign_star]
      calc
        _ = (phaseSign (r i) * phaseSign (r j)) * (X i k * star (X j k)) *
            (phaseSign (c k) * phaseSign (c k)) := by ring
        _ = _ := by rw [phaseSign_sq, mul_one]
    rw [hh, hR]
    exact hstarSign r hrc hrp i j
  · apply Matrix.ext
    intro i j
    change (Mᴴ * M) i j = D i j
    have hh : (Mᴴ * M) i j = (phaseSign (c i) * phaseSign (c j)) * (Xᴴ * X) i j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [hm k i, hm k j, star_mul, star_mul, phaseSign_star, phaseSign_star]
      calc
        _ = (phaseSign (c i) * phaseSign (c j)) * (star (X k i) * X k j) *
            (phaseSign (r k) * phaseSign (r k)) := by ring
        _ = _ := by rw [phaseSign_sq, mul_one]
    rw [hh, hC]
    exact hstarSign c hcc hcp i j


/-- A signed cube root, used as a unit for diagonal gauge changes. -/
structure EisensteinPhaseUnit where
  negative : Bool
  exponent : Phase

private def EisensteinPhaseUnit.value (u : EisensteinPhaseUnit) : Eisenstein :=
  phaseSign u.negative * root u.exponent

private theorem EisensteinPhaseUnit.star_mul (u : EisensteinPhaseUnit) :
    star u.value * u.value = 1 := by
  have hr : star (root u.exponent) * root u.exponent = 1 := by
    rw [star_root, ← root_mul, neg_add_cancel, root_zero]
  rw [EisensteinPhaseUnit.value, star_mul', phaseSign_star]
  calc
    _ = (phaseSign u.negative * phaseSign u.negative) * (star (root u.exponent) * root u.exponent) := by ring
    _ = _ := by rw [phaseSign_sq, hr, mul_one]

private theorem norm_one_phaseUnit (z : Eisenstein) (hz : z.norm = 1) :
    ∃ u : EisensteinPhaseUnit, u.value = z := by
  have hn := hz
  simp only [QuadraticAlgebra.norm_def] at hn
  have hr : 3*z.re^2 ≤ 4 := by nlinarith [sq_nonneg (2*z.im-z.re)]
  have hi : 3*z.im^2 ≤ 4 := by nlinarith [sq_nonneg (2*z.re-z.im)]
  have hsmall (v : ℤ) (hv : 3*v^2 ≤ 4) : -1 ≤ v ∧ v ≤ 1 := by
    constructor <;> by_contra! ha
    · have hv' : v ≤ -2 := by omega
      nlinarith [sq_nonneg (v+2)]
    · have hv' : 2 ≤ v := by omega
      nlinarith [sq_nonneg (v-2)]
  obtain ⟨hr₁,hr₂⟩ := hsmall z.re hr
  obtain ⟨hi₁,hi₂⟩ := hsmall z.im hi
  let a : Fin 3 := ⟨(z.re+1).toNat, by omega⟩
  let b : Fin 3 := ⟨(z.im+1).toNat, by omega⟩
  have hcases : ∀ a b : Fin 3, let w : Eisenstein := ⟨(a.val : ℤ)-1,(b.val : ℤ)-1⟩
      w.norm = 1 → ∃ (s : Bool) (e : Phase), phaseSign s * root e = w := by
    decide +kernel
  have he : (⟨(a.val : ℤ)-1,(b.val : ℤ)-1⟩ : Eisenstein) = z := by
    apply QuadraticAlgebra.ext <;> dsimp [a,b] <;> omega
  obtain ⟨s,e,h⟩ := hcases a b (he.symm ▸ hz)
  exact ⟨⟨s,e⟩, h.trans he⟩

/-- A zero-diagonal Hermitian triangle with the three indicated oriented edges. -/
def weightedTriangle (x y z : Eisenstein) : Matrix (Fin 3) (Fin 3) Eisenstein :=
  !![0, x, y; star x, 0, z; star y, star z, 0]

/-- The general triangle and six-pair defect, before a change of phases. -/
def weightedTriangleDefect (x y z : Eisenstein) (e : Bool → Fin 3 → Eisenstein) :
    Matrix TrianglePairIndex TrianglePairIndex Eisenstein
  | .inl i, .inl j => weightedTriangle x y z i j
  | .inr (g,i,a), .inr (h,j,b) =>
      if (g,i,1-a) = (h,j,b) then (if a = 0 then e g i else star (e g i)) else 0
  | _, _ => 0

private theorem triangle_unit_gauge (x y z : Eisenstein)
    (hx : x.norm = 1) (hy : y.norm = 1) (hz : z.norm = 1)
    (hd : (weightedTriangle x y z).det = -2) :
    ∃ u : Fin 3 → EisensteinPhaseUnit, ∀ i j,
      (u i).value * weightedTriangle x y z i j * star (u j).value =
        (if i = j then 1 else 0) - 1 := by
  obtain ⟨⟨a₀,a₁⟩,ha⟩ := norm_one_phaseUnit x hx
  obtain ⟨⟨b₀,b₁⟩,hb⟩ := norm_one_phaseUnit y hy
  obtain ⟨⟨c₀,c₁⟩,hc⟩ := norm_one_phaseUnit z hz
  have hh : ∀ (a₀ b₀ c₀ : Bool) (a₁ b₁ c₁ : Phase),
      let x := phaseSign a₀ * root a₁
      let y := phaseSign b₀ * root b₁
      let z := phaseSign c₀ * root c₁
      let u : Fin 3 → Eisenstein := ![1, -x, -y]
      (weightedTriangle x y z).det = -2 → ∀ i j,
      u i * weightedTriangle x y z i j * star (u j) = (if i = j then 1 else 0) - 1 := by
    simp only [weightedTriangle, Matrix.det_fin_three]
    decide +kernel
  let u : Fin 3 → EisensteinPhaseUnit := ![⟨false,0⟩,⟨!a₀,a₁⟩,⟨!b₀,b₁⟩]
  have huv : (fun i => (u i).value) = ![1,-x,-y] := by
    funext i
    fin_cases i
    · rfl
    · change phaseSign (!a₀) * root a₁ = -x
      rw [← ha]
      change phaseSign (!a₀) * root a₁ = -(phaseSign a₀ * root a₁)
      cases a₀ <;> simp [phaseSign]
    · change phaseSign (!b₀) * root b₁ = -y
      rw [← hb]
      change phaseSign (!b₀) * root b₁ = -(phaseSign b₀ * root b₁)
      cases b₀ <;> simp [phaseSign]
  refine ⟨u, ?_⟩
  change phaseSign a₀ * root a₁ = x at ha
  change phaseSign b₀ * root b₁ = y at hb
  change phaseSign c₀ * root c₁ = z at hc
  simpa only [ha, hb, hc, ← huv] using hh a₀ b₀ c₀ a₁ b₁ c₁ (by rwa [ha, hb, hc])

private theorem weighted_defect_gauge (x y z : Eisenstein) (e : Bool → Fin 3 → Eisenstein)
    (hx : x.norm = 1) (hy : y.norm = 1) (hz : z.norm = 1) (he : ∀ g i, (e g i).norm = 1)
    (hd : (weightedTriangle x y z).det = -2) :
    ∃ u : TrianglePairIndex → EisensteinPhaseUnit, ∀ i j,
      (u i).value * weightedTriangleDefect x y z e i j * star (u j).value = triangleDefect i j := by
  obtain ⟨u,hu⟩ := triangle_unit_gauge x y z hx hy hz hd
  have hpair (g : Bool) (i : Fin 3) := norm_one_phaseUnit (e g i) (he g i)
  choose v hv using hpair
  let a : TrianglePairIndex → EisensteinPhaseUnit := fun
    | .inl i => u i
    | .inr (g,i,b) => if b = 0 then ⟨false,0⟩ else v g i
  refine ⟨a, ?_⟩
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hu i j
    | inr j => simp [weightedTriangleDefect, triangleDefect]
  | inr i =>
    cases j with
    | inl j => simp [weightedTriangleDefect, triangleDefect]
    | inr j =>
      obtain ⟨g,i,b⟩ := i
      obtain ⟨h,j,c⟩ := j
      by_cases hh : (g,i,1-b) = (h,j,c)
      · have hg := congrArg Prod.fst hh
        have hj := congrArg (fun q : Bool × Fin 3 × Fin 2 => q.2.1) hh
        have hc := congrArg (fun q : Bool × Fin 3 × Fin 2 => q.2.2) hh
        change g = h at hg
        change i = j at hj
        change 1-b = c at hc
        subst h
        subst j
        subst c
        have hv₁ : (v g i).value * star (v g i).value = 1 :=
          (mul_comm _ _).trans (v g i).star_mul
        have hb : b = 0 ∨ b = 1 := by
          fin_cases b
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hb with rfl | rfl
        · simp only [show 1 - (0 : Fin 2) = 1 from rfl, a, weightedTriangleDefect, triangleDefect,
            if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)]
          change 1 * e g i * star (v g i).value = 1
          rw [← hv, one_mul, hv₁]
        · simp only [show 1 - (1 : Fin 2) = 0 from rfl, a, weightedTriangleDefect, triangleDefect,
            if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)]
          change (v g i).value * star (e g i) * star (1 : Eisenstein) = 1
          rw [← hv, star_one, mul_one, hv₁]
      · simp [weightedTriangleDefect, triangleDefect, hh]


/-- The unit edge data of one triangle and six matched pairs. The triangle
determinant is the product of the specified eigenvalues (1,1,-2). -/
structure TriangleMatchingWeights where
  x : Eisenstein
  y : Eisenstein
  z : Eisenstein
  pair : Bool → Fin 3 → Eisenstein
  x_unit : x.norm = 1
  y_unit : y.norm = 1
  z_unit : z.norm = 1
  pair_unit : ∀ g i, (pair g i).norm = 1
  triangle_det : (weightedTriangle x y z).det = -2

def TriangleMatchingWeights.defect (w : TriangleMatchingWeights) :
    Matrix TrianglePairIndex TrianglePairIndex Eisenstein :=
  weightedTriangleDefect w.x w.y w.z w.pair

private theorem gauge_unitary (f : TrianglePairIndex → EisensteinPhaseUnit) :
    (Matrix.diagonal fun i => (f i).value)ᴴ * (Matrix.diagonal fun i => (f i).value) = 1 ∧
      (Matrix.diagonal fun i => (f i).value) * (Matrix.diagonal fun i => (f i).value)ᴴ = 1 := by
  constructor <;> rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] <;>
    apply Matrix.ext <;> intro i j <;> by_cases h : i = j
  · subst j
    simpa using (f i).star_mul
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  · subst j
    simpa [mul_comm] using (f i).star_mul
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private theorem gauge_gram
    (w : TriangleMatchingWeights) (f : TrianglePairIndex → EisensteinPhaseUnit)
    (hf : ∀ i j, (f i).value * w.defect i j * star (f j).value = triangleDefect i j) :
    let U := Matrix.diagonal fun i => (f i).value
    U * ((15 : Eisenstein) • 1 + (3 : Eisenstein) • w.defect) * Uᴴ =
      (15 : Eisenstein) • 1 + (3 : Eisenstein) • triangleDefect := by
  dsimp only
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    (gauge_unitary f).2, Matrix.mul_smul, Matrix.smul_mul]
  have hD : (Matrix.diagonal fun i => (f i).value) * w.defect *
      (Matrix.diagonal fun i => (f i).value)ᴴ = triangleDefect := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact hf i j
  rw [hD]

/-- The triangle obstruction for arbitrary unit-labelled supports. Each
triangle has determinant minus two, as it does with eigenvalues (1,1,-2). -/
theorem no_weighted_triangle_matching_defects
    (H : TrianglePairIndex → TrianglePairIndex → Phase) (L R : TriangleMatchingWeights)
    (hR : let M : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := fun i j => root (H i j)
      M * Mᴴ = (15 : Eisenstein) • 1 + (3 : Eisenstein) • L.defect)
    (hC : let M : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := fun i j => root (H i j)
      Mᴴ * M = (15 : Eisenstein) • 1 + (3 : Eisenstein) • R.defect) : False := by
  obtain ⟨u,hu⟩ := weighted_defect_gauge L.x L.y L.z L.pair L.x_unit L.y_unit L.z_unit L.pair_unit L.triangle_det
  obtain ⟨v,hv⟩ := weighted_defect_gauge R.x R.y R.z R.pair R.x_unit R.y_unit R.z_unit R.pair_unit R.triangle_det
  let M : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := fun i j => root (H i j)
  let U := Matrix.diagonal fun i => (u i).value
  let V := Matrix.diagonal fun i => (v i).value
  let X := U * M * Vᴴ
  have hp (i j : TrianglePairIndex) :
      X i j = phaseSign (u i).negative * phaseSign (v j).negative *
        root ((u i).exponent + H i j - (v j).exponent) := by
    dsimp only [X, U, V]
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (u i).value * root (H i j) * star (v j).value = _
    rw [EisensteinPhaseUnit.value, EisensteinPhaseUnit.value, star_mul', phaseSign_star,
      root_sub, root_mul]
    ring
  have hU : Uᴴ * U = 1 := (gauge_unitary u).1
  have hV : Vᴴ * V = 1 := (gauge_unitary v).1
  apply no_signed_canonical_triangle_matching_defects _ _ _ X hp
  · calc
      X * Xᴴ = U * (M * (Vᴴ * V) * Mᴴ) * Uᴴ := by
        simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        noncomm_ring
      _ = U * (M * Mᴴ) * Uᴴ := by rw [hV, Matrix.mul_one]
      _ = _ := by
        change M * Mᴴ = _ at hR
        rw [hR]
        exact gauge_gram L u hu
  · calc
      Xᴴ * X = V * (Mᴴ * (Uᴴ * U) * M) * Vᴴ := by
        simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        noncomm_ring
      _ = V * (Mᴴ * M) * Vᴴ := by rw [hU, Matrix.mul_one]
      _ = _ := by
        change Mᴴ * M = _ at hC
        rw [hC]
        exact gauge_gram R v hv

/-- The manuscript's triangle obstruction on the original order-fifteen
indexing, using separate row and column orderings of the two supports. -/
theorem no_triangle_plus_six_pairs (H : Exponents 15)
    (p q : TrianglePairIndex ≃ Fin 15) (L R : TriangleMatchingWeights)
    (hR : (rowGram H).submatrix p p = (15 : Eisenstein) • 1 + (3 : Eisenstein) • L.defect)
    (hC : (columnGram H).submatrix q q = (15 : Eisenstein) • 1 + (3 : Eisenstein) • R.defect) :
    False := by
  let K (i j : TrianglePairIndex) := H (p i) (q j)
  let M : Matrix TrianglePairIndex TrianglePairIndex Eisenstein := (matrix H).submatrix p q
  apply no_weighted_triangle_matching_defects K L R
  · change M * Mᴴ = _
    rw [show Mᴴ = ((matrix H)ᴴ).submatrix q p from rfl, Matrix.submatrix_mul_equiv]
    exact hR
  · change Mᴴ * M = _
    rw [show Mᴴ = ((matrix H)ᴴ).submatrix q p from rfl, Matrix.submatrix_mul_equiv]
    exact hC


/-- The characteristic polynomial for the specified triangle spectrum gives
the determinant hypothesis used by the unit-labelled obstruction. -/
theorem weightedTriangle_det_of_charpoly (x y z : Eisenstein)
    (h : ((weightedTriangle x y z).map toComplex).charpoly =
      (Polynomial.X - 1)^2 * (Polynomial.X + Polynomial.C 2)) :
    (weightedTriangle x y z).det = -2 := by
  let A := weightedTriangle x y z
  have h0 : ((A.map toComplex).charpoly).eval 0 = 2 := by
    change (((weightedTriangle x y z).map toComplex).charpoly).eval 0 = 2
    rw [h]
    norm_num
  have hcomplex : (A.map toComplex).det = -2 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero, h0, Fintype.card_fin]
    norm_num
  have hmap : toComplex A.det = -2 :=
    (RingHom.map_det toComplex.toRingHom A).trans hcomplex
  by_contra hn
  change A.det ≠ -2 at hn
  exact toComplex_ne_zero (sub_ne_zero.mpr hn) (by
    rw [map_sub, hmap, map_neg, show toComplex (2 : Eisenstein) = 2 from map_natCast toComplex 2,
      sub_self])

end Det15
