import Det15.ComponentQuotient
import Std.Data.HashMap.Lemmas

namespace Det15

open Finset
open scoped Matrix

private abbrev ComponentKey := ℤ × ℤ × ℤ

private def rowWeight {n : ℕ} (A : ComponentMatrix n) (i : Fin n) : ℤ :=
  ∑ j, (A i j).norm

/-- Cheap permutation and switching invariants used to group the input to the
isomorphism test. Equal keys can occur for inequivalent matrices. -/
private def componentKey {n : ℕ} (A : ComponentMatrix n) : ComponentKey :=
  (∑ i, rowWeight A i, ∑ i, rowWeight A i ^ 2, ∑ i, rowWeight A i ^ 3)

private theorem componentKey_eq {n : ℕ} {A B : ComponentMatrix n}
    (hAB : ComponentEquivalent A B) : componentKey A = componentKey B := by
  obtain ⟨p, u, hu, rfl⟩ := hAB
  have hr (i : Fin n) : rowWeight (switchComponent (A.submatrix p p) u) i = rowWeight A (p i) := by
    simp only [rowWeight, switchComponent, Matrix.submatrix_apply, map_mul,
      QuadraticAlgebra.norm_star, fun j => sixthRoots_norm (hu j), one_mul, mul_one]
    exact Equiv.sum_comp p (fun j => (A (p i) j).norm)
  simp only [componentKey, hr, Equiv.sum_comp p (rowWeight A),
    Equiv.sum_comp p (fun i => rowWeight A i ^ 2), Equiv.sum_comp p (fun i => rowWeight A i ^ 3)]

private def representativesAndBuckets {n : ℕ} : List (ComponentMatrix n) →
    List (ComponentMatrix n) × Std.HashMap ComponentKey (List (ComponentMatrix n))
  | [] => ([], ∅)
  | A :: tail =>
    let (reps, buckets) := representativesAndBuckets tail
    let key := componentKey A
    let candidates := buckets[key]?.getD []
    if candidates.any (componentEquivalent A) then (reps, buckets)
    else (A :: reps, buckets.insert key (A :: candidates))

private theorem filtered_any {n : ℕ} (A : ComponentMatrix n) (l : List (ComponentMatrix n)) :
    ((l.filter fun B => componentKey B == componentKey A).any (componentEquivalent A)) =
      l.any (componentEquivalent A) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨B, ⟨hB, _⟩, h⟩
    exact ⟨B, hB, h⟩
  · rintro ⟨B, hB, h⟩
    exact ⟨B, ⟨hB, (componentKey_eq (componentEquivalent_eq_true.mp h)).symm⟩, h⟩

private theorem representativesAndBuckets_spec {n : ℕ} (l : List (ComponentMatrix n)) :
    (representativesAndBuckets l).1 = quotientComponents l ∧
    ∀ k, (representativesAndBuckets l).2[k]?.getD [] =
      (representativesAndBuckets l).1.filter (fun A => componentKey A == k) := by
  induction l with
  | nil => simp [representativesAndBuckets, quotientComponents]
  | cons A l ih =>
    rcases ih with ⟨hrep, hbucket⟩
    simp only [representativesAndBuckets, hbucket, filtered_any, quotientComponents, ← hrep]
    split
    · exact ⟨rfl, hbucket⟩
    · refine ⟨rfl, fun k => ?_⟩
      simp only [Std.HashMap.getElem?_insert, List.filter_cons]
      by_cases he : componentKey A == k
      · have hk := beq_iff_eq.mp he
        subst k
        simp
      · simp [he, hbucket]

/-- Use a keyed table to avoid equivalence tests between candidates with
different invariant keys. -/
def quotientComponentsBuckets {n : ℕ} (l : List (ComponentMatrix n)) : List (ComponentMatrix n) :=
  (representativesAndBuckets l).1

theorem quotientComponentsBuckets_eq {n : ℕ} (l : List (ComponentMatrix n)) :
    quotientComponentsBuckets l = quotientComponents l := (representativesAndBuckets_spec l).1

/-- Build the quotient catalogue using the keyed table at each order. -/
def componentBucketCatalogue (b : ℤ) : (n : ℕ) → List (ComponentMatrix n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => quotientComponentsBuckets (extendComponentCatalogue b (componentBucketCatalogue b n))

theorem componentBucketCatalogue_eq (b : ℤ) (n : ℕ) :
    componentBucketCatalogue b n = componentQuotientCatalogue b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [componentBucketCatalogue, quotientComponentsBuckets_eq, ih,
      componentQuotientCatalogue]

end Det15
