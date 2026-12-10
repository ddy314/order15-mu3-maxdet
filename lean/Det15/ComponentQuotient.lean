import Det15.GramComponents
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

namespace Det15

open scoped Matrix
open Finset

/-- Equivalence of normalized Gram components by permutation and diagonal
unitary similarity over the Eisenstein integers. -/
def ComponentEquivalent {n : ℕ} (A B : ComponentMatrix n) : Prop :=
  ∃ (p : Equiv.Perm (Fin n)) (u : Fin n → Eisenstein),
    (∀ i, u i ∈ sixthRoots) ∧ B = switchComponent (A.submatrix p p) u

theorem ComponentEquivalent.refl {n : ℕ} (A : ComponentMatrix n) : ComponentEquivalent A A := by
  exact ⟨Equiv.refl _, (fun _ => 1), (fun _ => show (1 : Eisenstein) ∈ sixthRoots by decide),
    Matrix.ext (fun _ _ => by simp [switchComponent])⟩

theorem ComponentEquivalent.symm {n : ℕ} {A B : ComponentMatrix n}
    (hAB : ComponentEquivalent A B) : ComponentEquivalent B A := by
  obtain ⟨p, u, hu, rfl⟩ := hAB
  refine ⟨p.symm, fun i => star (u (p.symm i)), fun i => sixthRoots_star (hu (p.symm i)), ?_⟩
  apply Matrix.ext
  intro i j
  simp only [switchComponent, Matrix.submatrix_apply, Equiv.apply_symm_apply, star_star]
  calc
    A i j = (star (u (p.symm i)) * u (p.symm i)) * A i j *
        (star (u (p.symm j)) * u (p.symm j)) := by simp [sixthRoots_star_mul, hu]
    _ = _ := by ring

theorem ComponentEquivalent.trans {n : ℕ} {A B C : ComponentMatrix n}
    (hAB : ComponentEquivalent A B) (hBC : ComponentEquivalent B C) : ComponentEquivalent A C := by
  obtain ⟨p, u, hu, rfl⟩ := hAB
  obtain ⟨q, v, hv, rfl⟩ := hBC
  refine ⟨q.trans p, (fun i => u (q i) * v i), (fun i => sixthRoots_mul (hu (q i)) (hv i)), ?_⟩
  apply Matrix.ext
  intro i j
  simp only [switchComponent, Matrix.submatrix_apply, Equiv.trans_apply, star_mul]
  ring

/-- Spectral calculations on a quotient representative apply to the original
component. The switching acts by diagonal similarity. -/
theorem ComponentEquivalent.charpoly_eq {n : ℕ} {A B : ComponentMatrix n}
    (hAB : ComponentEquivalent A B) : B.charpoly = A.charpoly := by
  obtain ⟨p, u, hu, rfl⟩ := hAB
  let M := A.submatrix p p
  let D := Matrix.diagonal u
  let E := Matrix.diagonal (star ∘ u)
  have hprod : D * E = 1 := by
    dsimp [D, E]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => by
      change u i * star (u i) = 1
      rw [mul_comm, sixthRoots_star_mul (hu i)])
  have hswitch : switchComponent M u = E * M * D := by
    apply Matrix.ext
    intro i j
    dsimp [D, E]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  change (switchComponent M u).charpoly = A.charpoly
  rw [hswitch, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hprod, Matrix.one_mul]
  exact Matrix.charpoly_reindex p.symm A

private abbrev VertexMap (n k : ℕ) := Fin k → Fin n × Eisenstein

private def columnMatches {n k : ℕ} (A : ComponentMatrix n) (B : ComponentMatrix (k + 1))
    (f : VertexMap n k) (v : Fin n) (u : Eisenstein) (i : Fin k) : Bool :=
  let (p, s) := f i
  decide (p ≠ v) &&
    decide (B i.castSucc (Fin.last k) = star s * A p v * u) &&
    decide (B (Fin.last k) i.castSucc = star u * A v p * s)

/-- Enumerate partial isomorphisms using only choices that agree on every
previously placed vertex. -/
private def matchingMaps {n : ℕ} (A : ComponentMatrix n) :
    {k : ℕ} → ComponentMatrix k → List (VertexMap n k)
  | 0, _ => [Fin.elim0]
  | k + 1, B => (matchingMaps A (dropLast B)).flatMap fun f =>
    (List.finRange n).flatMap fun v => sixthRoots.filterMap fun u =>
      if B (Fin.last k) (Fin.last k) = star u * A v v * u ∧
          (List.finRange k).all (columnMatches A B f v u) = true
      then some (Fin.snoc f (v, u)) else none

private theorem mem_matchingMaps {n k : ℕ} {A : ComponentMatrix n} {B : ComponentMatrix k}
    {f : VertexMap n k} : f ∈ matchingMaps A B ↔
      Function.Injective (Prod.fst ∘ f) ∧ (∀ i, (f i).2 ∈ sixthRoots) ∧
        ∀ i j, B i j = star (f i).2 * A (f i).1 (f j).1 * (f j).2 := by
  induction k with
  | zero =>
    have he : f = Fin.elim0 := funext fun i => Fin.elim0 i
    constructor
    · intro _
      exact ⟨fun {i} => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · intro _
      simp [matchingMaps, he]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨g, hg, v, _, u, hu, h⟩ := by
        simpa only [matchingMaps, List.mem_flatMap, List.mem_filterMap] using h
      split at h
      next hcond =>
        have he : Fin.snoc g (v, u) = f := Option.some.inj h
        subst f
        obtain ⟨hi, hs, hm⟩ := ih.mp hg
        have hcol i := List.all_eq_true.mp hcond.2 i (List.mem_finRange i)
        simp only [columnMatches, Bool.and_eq_true, decide_eq_true_eq] at hcol
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij
          cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
            simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last] at hij
          · rfl
          · exact ((hcol _).1.1 hij.symm).elim
          · exact ((hcol _).1.1 hij).elim
          · exact congrArg Fin.castSucc (hi hij)
        · intro i
          cases i using Fin.lastCases <;> simp [hu, hs]
        · intro i j
          cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
          · exact hcond.1
          · exact (hcol _).2
          · exact (hcol _).1.2
          · exact hm _ _
      next => simp at h
    · rintro ⟨hi, hs, hm⟩
      let g : VertexMap n k := fun i => f i.castSucc
      let v := (f (Fin.last k)).1
      let u := (f (Fin.last k)).2
      have hg : g ∈ matchingMaps A (dropLast B) := ih.mpr ⟨
        fun a b hab => Fin.castSucc_inj.mp (hi hab), fun i => hs _, fun i j => hm _ _⟩
      have hcol : (List.finRange k).all (columnMatches A B g v u) = true := by
        apply List.all_eq_true.mpr
        intro i _
        simp only [columnMatches, Bool.and_eq_true, decide_eq_true_eq, g, v, u]
        exact ⟨⟨fun e => (Fin.castSucc_lt_last i).ne (hi e), hm _ _⟩, hm _ _⟩
      have hdiag : B (Fin.last k) (Fin.last k) = star u * A v v * u := hm _ _
      have he : Fin.snoc g (v,u) = f := by
        funext i
        cases i using Fin.lastCases <;> simp [g, v, u]
      simp only [matchingMaps, List.mem_flatMap, List.mem_filterMap]
      exact ⟨g, hg, v, List.mem_finRange v, u, hs _, by simp [hdiag, hcol, he]⟩

/-- Check permutation and unitary switching equivalence with exact arithmetic. -/
def componentEquivalent {n : ℕ} (A B : ComponentMatrix n) : Bool :=
  !(matchingMaps A B).isEmpty

theorem componentEquivalent_eq_true {n : ℕ} {A B : ComponentMatrix n} :
    componentEquivalent A B = true ↔ ComponentEquivalent A B := by
  classical
  rw [componentEquivalent, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hi, hu, hm⟩ := mem_matchingMaps.mp hf
    exact ⟨Equiv.ofBijective (Prod.fst ∘ f) hi.bijective_of_finite, Prod.snd ∘ f, hu,
      Matrix.ext hm⟩
  · rintro ⟨p, u, hu, rfl⟩
    exact ⟨fun i => (p i, u i), mem_matchingMaps.mpr ⟨p.injective, hu, fun _ _ => rfl⟩⟩

/-- Retain one representative of each class in a list. -/
def quotientComponents {n : ℕ} : List (ComponentMatrix n) → List (ComponentMatrix n)
  | [] => []
  | A :: tail =>
    let reps := quotientComponents tail
    if reps.any (componentEquivalent A) then reps else A :: reps

theorem quotientComponents_sublist {n : ℕ} (xs : List (ComponentMatrix n)) :
    (quotientComponents xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons A xs ih =>
    simp only [quotientComponents]
    split
    · exact ih.cons A
    · exact ih.cons_cons A

theorem quotientComponents_pairwise {n : ℕ} (xs : List (ComponentMatrix n)) :
    (quotientComponents xs).Pairwise fun A B => ¬ ComponentEquivalent A B := by
  induction xs with
  | nil => exact .nil
  | cons A xs ih =>
    simp only [quotientComponents]
    split
    · exact ih
    · rename_i h
      apply List.Pairwise.cons _ ih
      intro B hB hab
      exact h (List.any_eq_true.mpr ⟨B, hB, componentEquivalent_eq_true.mpr hab⟩)

theorem quotientComponents_complete {n : ℕ} {xs : List (ComponentMatrix n)}
    {A : ComponentMatrix n} (hA : A ∈ xs) :
    ∃ B ∈ quotientComponents xs, ComponentEquivalent A B := by
  induction xs with
  | nil => simp at hA
  | cons C xs ih =>
    simp only [quotientComponents]
    rcases List.mem_cons.mp hA with rfl | hA
    · split
      · rename_i h
        obtain ⟨B, hB, hAB⟩ := List.any_eq_true.mp h
        exact ⟨B, hB, componentEquivalent_eq_true.mp hAB⟩
      · exact ⟨A, List.mem_cons_self, ComponentEquivalent.refl A⟩
    · obtain ⟨B, hB, hAB⟩ := ih hA
      split
      · exact ⟨B, hB, hAB⟩
      · exact ⟨B, List.mem_cons_of_mem C hB, hAB⟩

/-- The unordered energy is invariant under reindexing a Hermitian matrix. -/
theorem componentWeight_perm {n : ℕ} (A : ComponentMatrix n) (ha : Aᴴ = A)
    (p : Equiv.Perm (Fin n)) : componentWeight (A.submatrix p p) = componentWeight A := by
  have hpa : (A.submatrix p p)ᴴ = A.submatrix p p := by
    exact Matrix.ext fun i j => congr_fun (congr_fun ha (p i)) (p j)
  have h₁ := ordered_component_weight _ hpa
  have h₂ := ordered_component_weight _ ha
  have he (i : Fin n) : univ.erase i = univ.filter (· ≠ i) := by ext j; simp
  simp_rw [he, sum_filter, Matrix.submatrix_apply] at h₁ h₂
  let f (i j : Fin n) := if j ≠ i then (A i j).norm else 0
  have hh : (∑ i, ∑ j, f (p i) (p j)) = ∑ i, ∑ j, f i j := by
    calc
      _ = ∑ i, ∑ j, f (p i) j := sum_congr rfl fun i _ => Equiv.sum_comp p (f (p i))
      _ = _ := Equiv.sum_comp p (fun i => ∑ j, f i j)
  have h₁' : (∑ i, ∑ j, f (p i) (p j)) = 2 * componentWeight (A.submatrix p p) := by
    simpa only [f, p.injective.ne_iff] using h₁
  change (∑ i, ∑ j, f i j) = _ at h₂
  omega

/-- Quotient each complete border generation before computing the next order. -/
def componentQuotientCatalogue (b : ℤ) : (n : ℕ) → List (ComponentMatrix n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => quotientComponents (extendComponentCatalogue b (componentQuotientCatalogue b n))

private def extendPermLast {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  let e := finSuccEquiv' (Fin.last n)
  e.trans ((Equiv.optionCongr p).trans e.symm)

@[simp] private theorem extendPermLast_last {n : ℕ} (p : Equiv.Perm (Fin n)) :
    extendPermLast p (Fin.last n) = Fin.last n := by
  simp [extendPermLast]

@[simp] private theorem extendPermLast_castSucc {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermLast p i.castSucc = (p i).castSucc := by
  simp [extendPermLast, finSuccEquiv'_last_apply_castSucc]

/-- Every connected ordered component passing the tests is equivalent to a
representative of the quotient catalogue. The last vertex is kept fixed when
replacing a principal prefix by its representative. -/
theorem componentQuotientCatalogue_complete_ordered {n : ℕ} (b : ℤ) (A : ComponentMatrix n)
    (hdiag : ∀ i, A i i = 5) (hstar : ∀ i j, A j i = star (A i j))
    (hlabel : ∀ i j, i < j → A i j ∈ edgeAlphabet)
    (hord : ∀ j, 0 < j.val → ∃ i, i < j ∧ A i j ≠ 0)
    (hpass : prefixPasses A) (hweight : componentWeight A ≤ b) :
    ∃ B ∈ componentQuotientCatalogue b n, ComponentEquivalent A B := by
  induction n with
  | zero =>
    exact ⟨A, List.mem_singleton.mpr (funext fun i => Fin.elim0 i), ComponentEquivalent.refl A⟩
  | succ n ih =>
    have hwt : componentWeight (dropLast A) ≤ b := by
      rw [componentWeight_succ] at hweight
      have h0 : 0 ≤ ∑ i : Fin n, (A i.castSucc (Fin.last n)).norm :=
        sum_nonneg fun _ _ => norm_nonneg _
      omega
    obtain ⟨B, hB, p, s, hs, rfl⟩ := ih (dropLast A) (fun i => hdiag i.castSucc)
      (fun i j => hstar i.castSucc j.castSucc) (fun i j hij => hlabel _ _ hij)
      (fun j hj => by
        obtain ⟨i, hi, he⟩ := hord j.castSucc hj
        exact ⟨⟨i.val, lt_trans hi j.isLt⟩, hi, he⟩) hpass.2 hwt
    let q := extendPermLast p
    let C := A.submatrix q q
    have hCpref : dropLast C = (dropLast A).submatrix p p := by
      apply Matrix.ext
      intro i j
      simp [dropLast, C, q]
    have hCweight : componentWeight C = componentWeight A :=
      componentWeight_perm A (Matrix.ext fun i j => (hstar j i).symm) q
    have hCpass : componentPasses C = true := by
      simpa only [componentPasses, hCweight, exactDet_eq_det, Matrix.det_submatrix_equiv_self, C]
        using hpass.1
    obtain ⟨t, ht, hT⟩ := switch_border_mem b C _ s hs (by rw [hCpref]; exact hB)
      (hdiag _) (fun i => hstar _ _) (fun i => by
        simpa [C, q] using hlabel _ _ (Fin.castSucc_lt_last (p i))) (fun hn => by
        obtain ⟨i, hi, he⟩ := hord (Fin.last n) hn
        let k : Fin n := ⟨i.val, hi⟩
        exact ⟨p.symm k, by simpa [C, q, show k.castSucc = i from rfl] using he⟩)
      hCpass (by rwa [hCweight])
    obtain ⟨D, hD, hCD⟩ := quotientComponents_complete hT
    exact ⟨D, hD, (show ComponentEquivalent A (switchComponent C t) from ⟨q, t, ht, rfl⟩).trans hCD⟩

theorem componentQuotientCatalogue_pairwise (b : ℤ) (n : ℕ) :
    (componentQuotientCatalogue b n).Pairwise fun A B => ¬ ComponentEquivalent A B := by
  cases n with
  | zero => exact List.pairwise_singleton _ _
  | succ n => exact quotientComponents_pairwise _

/-- Every connected same-colour component of a qualifying order-fifteen Gram
matrix is represented in the quotient search at its local weight budget. -/
theorem gram_component_in_local_quotient_catalogue {n : ℕ} (H : Exponents 15)
    (h : bound < squaredDet H ∨ bound ≤ squaredDet H ∧ n < 15)
    (hQ : energy H ≤ 168) (b : ℤ)
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n)
    (hdiag : ∀ i, A i i = 5) (hstar : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hcolour : ∀ i j, rowColour H (f i) = rowColour H (f j))
    (hconn : (componentSupport A hstar).Connected) (hweight : componentWeight A ≤ b) :
    ∃ B ∈ componentQuotientCatalogue b n, ComponentEquivalent A B := by
  obtain ⟨p, hp⟩ := exists_connected_order _ hconn
  let M := A.submatrix p p
  let g := p.toEmbedding.trans f
  have hm : Mᴴ = M := Matrix.ext fun i j => (hstar (p j) (p i)).symm
  have hbase : bound ≤ squaredDet H := h.elim le_of_lt And.left
  have hscale' : (rowGram H).submatrix g g = (3 : Eisenstein) • M :=
    congrArg (fun N : ComponentMatrix n => N.submatrix p p) hscale
  have hpass : prefixPasses M := by
    rcases h with hlo | ⟨hle, hn⟩
    · exact gram_component_prefix_passes H hlo hQ g M hm hscale'
    · exact gram_component_prefix_passes_inclusive H hle hn hQ g M hm hscale'
  have hwt : componentWeight M ≤ b := by
    dsimp only [M]
    rwa [componentWeight_perm A (Matrix.ext fun i j => (hstar j i).symm)]
  have hs : ∀ i j, M j i = star (M i j) := fun i j => hstar (p i) (p j)
  have hd : ∀ i, M i i = 5 := fun i => hdiag (p i)
  obtain ⟨B, hB, hEq⟩ := componentQuotientCatalogue_complete_ordered b M hd hs
    (componentLabels_of_edge_test H hbase g M hd hs hscale' (fun i j => hcolour (p i) (p j)))
    (fun j hj => by
      obtain ⟨i, hij, hij'⟩ := hp j hj
      exact ⟨i, hij, hij'.2⟩) hpass hwt
  exact ⟨B, hB, (show ComponentEquivalent A M from
    ⟨p, (fun _ => 1), (fun _ => show (1 : Eisenstein) ∈ sixthRoots by decide),
      Matrix.ext fun _ _ => by simp [M, switchComponent]⟩).trans hEq⟩

/-- A global energy bound can supply the local budget in the quotient search. -/
theorem gram_component_in_quotient_catalogue {n : ℕ} (H : Exponents 15)
    (h : bound < squaredDet H ∨ bound ≤ squaredDet H ∧ n < 15)
    (hQ : energy H ≤ 168) (b : ℤ) (hb : energy H < 9 * (b + 1))
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n)
    (hdiag : ∀ i, A i i = 5) (hstar : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hcolour : ∀ i j, rowColour H (f i) = rowColour H (f j))
    (hconn : (componentSupport A hstar).Connected) :
    ∃ B ∈ componentQuotientCatalogue b n, ComponentEquivalent A B := by
  apply gram_component_in_local_quotient_catalogue H h hQ b f A hdiag hstar hscale hcolour hconn
  have hle := gram_component_weight_le H f A (Matrix.ext fun i j => (hstar j i).symm) hscale
  omega

/-- The quotient acts by determinant-preserving operations. -/
theorem ComponentEquivalent.det_eq {n : ℕ} {A B : ComponentMatrix n}
    (hAB : ComponentEquivalent A B) : B.det = A.det := by
  obtain ⟨p, s, hs, rfl⟩ := hAB
  rw [switch_preserves_det _ _ hs, Matrix.det_submatrix_equiv_self]

/-- The quotient preserves the edge weights of a Hermitian component. -/
theorem ComponentEquivalent.weight_eq {n : ℕ} {A B : ComponentMatrix n}
    (hAB : ComponentEquivalent A B) (hA : Aᴴ = A) : componentWeight B = componentWeight A := by
  obtain ⟨p, s, hs, rfl⟩ := hAB
  rw [switch_preserves_weight _ _ hs, componentWeight_perm A hA]

end Det15
