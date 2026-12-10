import Det15.LowShells
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Det15

open Finset
open scoped Matrix

/-- The restriction of an isolated column gives a cube-root kernel vector for
any principal Gram defect separated from the other rows. -/
theorem gram_defect_kernel_of_opposite_isolate {n : ℕ} (H : Exponents 15)
    (f : Fin n ↪ Fin 15) (j : Fin 15) (hj : neighbours (adjointExponents H) j = ∅)
    (hclosed : ∀ i k, k ∉ Set.range f → rowGram H (f i) k = 0) :
    ((rowGram H).submatrix f f - (15 : Eisenstein) • 1) *ᵥ (fun i => root (H (f i) j)) = 0 := by
  classical
  funext i
  let y (k : Fin 15) := rowGram H (f i) k * root (H k j)
  have hsub : neighbours H (f i) ⊆ (univ.erase i).map f := by
    intro k hk
    obtain ⟨hne,hz⟩ := mem_neighbours.mp hk
    have hm : k ∈ Set.range f := by
      by_contra hn
      exact hz (hclosed i k hn)
    obtain ⟨k',rfl⟩ := hm
    exact mem_map.mpr ⟨k', mem_erase.mpr ⟨fun he => hne (congrArg f he),mem_univ _⟩, rfl⟩
  have hs := sum_subset (f := y) hsub (fun k hₖ hnot => by
    obtain ⟨k',hm,rfl⟩ := mem_map.mp hₖ
    have hne := f.injective.ne (mem_erase.mp hm).1
    have hz : rowGram H (f i) (f k') = 0 := by
      by_contra! he
      exact hnot (mem_neighbours.mpr ⟨hne,he⟩)
    simp [y,hz])
  rw [neighbour_sum_zero_at_isolated_column H (f i) j hj, sum_map] at hs
  change (∑ k, (((rowGram H).submatrix f f - (15 : Eisenstein) • 1) i k) *
    root (H (f k) j)) = 0
  rw [← sum_erase_add (s := univ) _ (mem_univ i)]
  have hz (k : Fin n) (hk : k ∈ univ.erase i) :
      ((rowGram H).submatrix f f - (15 : Eisenstein) • 1) i k * root (H (f k) j) = y (f k) := by
    simp [Matrix.sub_apply, Matrix.one_apply_ne (mem_erase.mp hk).1.symm, y]
  rw [sum_congr rfl hz, ← hs]
  simp [Matrix.sub_apply]

/-- Each nonempty component defect is singular if the opposite Gram has an isolate. -/
theorem gram_defect_singular_of_opposite_isolate {n : ℕ} (H : Exponents 15) (hn : 0 < n)
    (f : Fin n ↪ Fin 15) (j : Fin 15) (hj : neighbours (adjointExponents H) j = ∅)
    (hclosed : ∀ i k, k ∉ Set.range f → rowGram H (f i) k = 0) :
    ((rowGram H).submatrix f f - (15 : Eisenstein) • 1).det = 0 := by
  let D := (rowGram H).submatrix f f - (15 : Eisenstein) • 1
  let y (i : Fin n) := root (H (f i) j)
  have hv : D *ᵥ y = 0 := gram_defect_kernel_of_opposite_isolate H f j hj hclosed
  have h := congrArg (fun v => D.adjugate *ᵥ v) hv
  change D.adjugate *ᵥ (D *ᵥ y) = D.adjugate *ᵥ 0 at h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  let i : Fin n := ⟨0,hn⟩
  have he : D.det * y i = 0 := congr_fun h i
  have hy : y i * star (y i) = 1 := by
    change root (H (f i) j) * star (root (H (f i) j)) = 1
    rw [star_root, ← root_mul, add_neg_cancel, root_zero]
  have e := congrArg (· * star (y i)) he
  rwa [mul_assoc, hy, mul_one, zero_mul] at e

end Det15
