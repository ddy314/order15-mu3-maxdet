import Det15.ResidualSupport
import Det15.PureSmallShells
import Det15.Support
import Det15.ComplexClassification
import Det15.CapacityGraph
import Det15.SpectralCases
import Det15.TriangleNormalization

namespace Det15

open Finset OrthogonalCapacity
open private Suffix Suffix.dephase Suffix.orthZero Suffix.orthSecond Suffix.orthThird Suffix.orthPair
  from Det15.OrthogonalCapacity

def NineBound (H : Exponents 15) : Prop :=
  ∀ t : Finset (Fin 15), (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram H i j = 0) → t.card ≤ 9

/-- The graphs here are the full graphs in verify_orthogonality.cpp.
They do not need the maximal-triple pruning used in the smaller replay. -/
theorem capacity_of_three_graphs
    (graphs : ∀ t : Fin 5, t ≠ 0 → t ≠ 4 → ExcludesSeven t)
    (H : Exponents 15) : NineBound H := by
  intro s hs
  by_contra! h
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin 10) ≤ s.card by simp; omega)
  apply no_orthogonal_ten_of_suffix_checks _ (fun i j => H (e i) j)
  · intro i j hij
    change (∑ k, root (H (e i) k - H (e j) k)) = 0
    rw [← rowGram_apply]
    exact hs _ (he ⟨i,rfl⟩) _ (he ⟨j,rfl⟩) (e.injective.ne hij)
  · intro t h0 h4 X hX
    exact graphs t h0 h4 X (fun i => mem_candidates (Suffix.dephase hX i)
      (Suffix.orthZero hX i) (Suffix.orthSecond hX i) (Suffix.orthThird hX i)) (Suffix.orthPair hX)

def HasMajorityIsolate (H : Exponents 15) (c : Phase) : Prop :=
  ∃ i : colourFibre H c, ∀ j : colourFibre H c, i ≠ j → rowGram H i.val j.val = 0

/-- One-sided output of the fourteen-vertex enumeration. Here r consists
of isolates and u is a union of nonsingular defect components. -/
def FourteenCensus : Prop :=
  ∀ H : Exponents 15, bound ≤ squaredDet H → NineBound H →
    ∀ c : Phase, (colourFibre H c).card = 14 → HasMajorityIsolate H c →
    ∃ (h : Fin 15) (r u : Finset (Fin 15)), h ∉ r ∧ h ∉ u ∧
      2 ≤ r.card ∧ 7 ≤ u.card ∧
      (∀ j ∈ r, ∀ k, k ≠ j → k ≠ h → rowGram H k j = 0) ∧
      (∀ i ∈ u, ∀ k, k ∉ u → k ≠ h → rowGram H i k = 0) ∧
      (((rowGram H).map toComplex).submatrix (fun i : u => i.val) (fun j : u => j.val) -
        (15 : ℂ) • 1).rank = u.card

theorem exclude_fourteen_isolates (census : FourteenCensus)
    (H : Exponents 15) (ht : bound ≤ squaredDet H) (cap : ∀ K, NineBound K)
    (c d : Phase) (hc : (colourFibre H c).card = 14)
    (hd : (colourFibre (adjointExponents H) d).card = 14)
    (hi : HasMajorityIsolate H c) (hj : HasMajorityIsolate (adjointExponents H) d) : False := by
  obtain ⟨h,r,u,_,hu,hr,hu7,hiso,hoff,hrank⟩ := census H ht (cap H) c hc hi
  have ht' : bound ≤ squaredDet (adjointExponents H) := by rwa [squaredDet_adjointExponents]
  obtain ⟨h',r',_,hr',_,hr2,_,hcol,_⟩ := census _ ht' (cap _) d hd hj
  rw [rowGram_adjointExponents] at hcol
  obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < r.card by omega)
  have hrow (k : Fin 15) (hk : k ≠ i) (hkh : k ≠ h) : rowGram H i k = 0 := by
    rw [← rowGram_star_apply, hiso i hi' k hk hkh, star_zero]
  have := majority_opposite_isolates_le_one_of_full_rank H u r' hu7 hu hr' hoff hrow hcol hrank
  omega

/-- Every assembly in the first pure-colour search has a leaf or a
nonsingular component. This assertion concerns only one support. -/
def LeafOrInvertible (H : Exponents 15) : Prop :=
  (∃ j k : Fin 15, j ≠ k ∧ rowGram H k j ≠ 0 ∧
    ∀ l, l ≠ j → l ≠ k → rowGram H l j = 0) ∨
  ∃ (n : ℕ) (_ : 0 < n) (f : Fin n ↪ Fin 15),
    (∀ i k, k ∉ Set.range f → rowGram H (f i) k = 0) ∧
    ((rowGram H).submatrix f f - (15 : Eisenstein) • 1).det ≠ 0

theorem no_opposite_isolate (H : Exponents 15) (hc : LeafOrInvertible H)
    (j : Fin 15) : neighbours (adjointExponents H) j ≠ ∅ := by
  intro hj
  rcases hc with ⟨a,b,hab,hb,ha⟩ | ⟨n,hn,f,hf,hd⟩
  · have hrow (l : Fin 15) (hl : l ≠ j) : rowGram (adjointExponents H) j l = 0 := by
      by_contra hn
      have hm := mem_neighbours.mpr ⟨hl,hn⟩
      simp [hj] at hm
    have he : columnGram (adjointExponents H) = rowGram H := by
      rw [← rowGram_adjointExponents, adjoint_twice]
    rw [← he] at hb ha
    exact hb (row_isolate_excludes_column_leaf _ j a b hab hrow ha)
  · exact hd (gram_defect_singular_of_opposite_isolate H hn f j hj hf)

def HasSlice (H : Exponents 15) (n : ℕ) (f : Polynomial ℂ) : Prop :=
  ∃ s : Finset (Fin 15), s.card = n ∧
    (∀ i ∈ s, ∀ j ∉ s, rowGram H i j = 0) ∧
    (((rowGram H).map toComplex).submatrix (Subtype.val : s → Fin 15)
      (Subtype.val : s → Fin 15)).charpoly = f

/-- Record only one evaluation of the total characteristic polynomial and
the particular principal submatrices used by the rectangle certificates. -/
def FitsProfile (H : Exponents 15) (i : Fin 21) : Prop :=
  ((rowGram H).charpoly.eval 1).re = (pureProfile i).atOne ∧
  (∀ k ∈ (pureProfile i).left, HasSlice H (spectralCases k).rows (spectralCases k).left) ∧
  (∀ k ∈ (pureProfile i).right, HasSlice H (spectralCases k).cols (spectralCases k).right) ∧
  (i = 3 → ∃ (p : TrianglePairIndex ≃ Fin 15) (L : TriangleMatchingWeights),
    (rowGram H).submatrix p p = (15 : Eisenstein) • 1 + (3 : Eisenstein) • L.defect)

def PureCensus : Prop :=
  ∀ H : Exponents 15, bound ≤ squaredDet H → NineBound H → PureRows H →
    LeafOrInvertible H ∧ ((∀ j, neighbours H j ≠ ∅) → ∃ i, FitsProfile H i)

/-- Every pairing of the twenty-one single-side profiles is impossible.
Matching at one polynomial evaluation suffices for the finite comparison. -/
theorem exclude_pure_profiles (H : Exponents 15) (i j : Fin 21)
    (hi : FitsProfile H i) (hj : FitsProfile (adjointExponents H) j) : False := by
  have hkey : (pureProfile i).atOne = (pureProfile j).atOne := by
    rw [← hi.1, ← hj.1, rowGram_adjointExponents, rowGram, columnGram, Matrix.charpoly_mul_comm]
  rcases pureProfile_compatible i j hkey with ⟨hi3,hj3⟩ | ⟨k,hk,hk'⟩
  · obtain ⟨p,L,hL⟩ := hi.2.2.2 hi3
    obtain ⟨q,R,hR⟩ := hj.2.2.2 hj3
    rw [rowGram_adjointExponents] at hR
    exact no_triangle_plus_six_pairs H p q L R hL hR
  · obtain ⟨s,hs,hsoff,hsf⟩ := hi.2.1 k hk
    obtain ⟨t,ht,htoff,htf⟩ := hj.2.2.1 k hk'
    rw [rowGram_adjointExponents] at htf
    apply RectangleShape.exclude (spectralCases_obstructed k) H
    refine ⟨s,t,hs,ht,hsoff,?_,hsf,htf⟩
    intro a ha b hb
    rw [← rowGram_adjointExponents, ← rowGram_star_apply, htoff a ha b hb, star_zero]

theorem exclude_pure_census (census : PureCensus) (H : Exponents 15)
    (ht : bound ≤ squaredDet H) (cap : ∀ K, NineBound K)
    (hp : PureRows H) (hp' : PureRows (adjointExponents H)) : False := by
  have ht' : bound ≤ squaredDet (adjointExponents H) := by rwa [squaredDet_adjointExponents]
  obtain ⟨h₁,h₂⟩ := census H ht (cap _) hp
  obtain ⟨h₃,h₄⟩ := census _ ht' (cap _) hp'
  have h := no_opposite_isolate _ h₃
  rw [adjoint_twice] at h
  obtain ⟨i,hi⟩ := h₂ h
  obtain ⟨j,hj⟩ := h₄ (no_opposite_isolate H h₁)
  exact exclude_pure_profiles H i j hi hj

theorem competitive_of_censuses
    (graphs : ∀ t : Fin 5, t ≠ 0 → t ≠ 4 → ExcludesSeven t)
    (mixed : FourteenCensus) (pure : PureCensus) (H : Exponents 15)
    (ht : bound ≤ squaredDet H) :
    squaredDet H = bound ∧ energy H = 105 ∧
      ∃! r : Fin 9 × Bool, MonomialEquivalent H (attainingMatrices r) := by
  have cap := capacity_of_three_graphs graphs
  rcases competitive_classified_or_residual_support H ht cap with
    ⟨hd,hq,r,hr⟩ | ⟨hp,hp'⟩ | ⟨c,d,hc,hd,hi,hj⟩
  · refine ⟨hd,hq,r,hr,fun s hs => ?_⟩
    exact attainingMatrices_inequivalent (fano_monomial_trans (fano_monomial_symm hs) hr)
  · exact (exclude_pure_census pure H ht cap hp hp').elim
  · exact (exclude_fourteen_isolates mixed H ht cap c d hc hd hi hj).elim

/-- Both models of the bound and the unique attaining class. The graph and
component census hypotheses are external computations, not new axioms. -/
theorem order_fifteen_of_censuses
    (graphs : ∀ t : Fin 5, t ≠ 0 → t ≠ 4 → ExcludesSeven t)
    (mixed : FourteenCensus) (pure : PureCensus) :
    (∀ H : Exponents 15, squaredDet H ≤ bound) ∧
    (∀ A : Matrix (Fin 15) (Fin 15) ℂ, (∀ i j, A i j ^ 3 = 1) →
      ‖A.det‖ ≤ 120932352 * Real.sqrt 19 ∧
      (‖A.det‖ = 120932352 * Real.sqrt 19 →
        ∃! r : Fin 9 × Bool, ComplexMonomialEquivalent A (complexMatrix (attainingMatrices r)))) := by
  have hc := competitive_of_censuses graphs mixed pure
  have hu (H : Exponents 15) : squaredDet H ≤ bound := by
    by_contra! h
    exact h.ne' (hc H h.le).1
  refine ⟨hu, fun A ha => ⟨complex_upper_bound_iff.mpr hu A ha, ?_⟩⟩
  intro h
  obtain ⟨H,rfl⟩ := complex_roots_represented A ha
  obtain ⟨r,hr,hunique⟩ := (hc H ((complex_attaining_iff H).mp h).ge).2.2
  exact ⟨r,(complex_monomial_iff _ _).mpr hr,fun s hs => hunique s ((complex_monomial_iff _ _).mp hs)⟩

end Det15
