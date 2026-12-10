import Det15.GramComponents
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

namespace Det15

open Finset
open scoped Matrix

private noncomputable def sigmaBlockEquiv {ι : Type*} (m : ι → Type*) (c : ι) :
    m c ≃ {u : Sigma m // u.1 = c} :=
  Equiv.ofBijective (fun i => ⟨⟨c,i⟩, rfl⟩) (by
    constructor
    · intro i j h
      exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
    · rintro ⟨⟨d,j⟩, h : d = c⟩
      subst d
      exact ⟨j, rfl⟩)

/-- The dependent block diagonal determinant, including blocks of differing sizes. -/
theorem det_blockDiagonal'_eq_prod {ι R : Type*} {m : ι → Type*} [Fintype ι]
    [LinearOrder ι] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [CommRing R]
    (A : ∀ i, Matrix (m i) (m i) R) : (Matrix.blockDiagonal' A).det = ∏ i, (A i).det := by
  have ht : (Matrix.blockDiagonal' A).BlockTriangular Sigma.fst := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    exact Matrix.blockDiagonal'_apply_ne _ a b h.ne'
  rw [ht.det_fintype]
  refine prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (sigmaBlockEquiv m i)
    ((Matrix.blockDiagonal' A).toSquareBlock Sigma.fst i)]
  congr 1
  apply Matrix.ext
  intro a b
  exact Matrix.blockDiagonal'_apply_eq A i a b

/-- A dependent block diagonal matrix has the product characteristic polynomial
of its blocks. -/
theorem charpoly_blockDiagonal'_eq_prod {ι R : Type*} {m : ι → Type*} [Fintype ι]
    [LinearOrder ι] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [CommRing R]
    (A : ∀ i, Matrix (m i) (m i) R) : (Matrix.blockDiagonal' A).charpoly = ∏ i, (A i).charpoly := by
  simp only [Matrix.charpoly]
  have hsplit : Matrix.charmatrix (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (A i).charmatrix) := by
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    rcases eq_or_ne i j with rfl | hij
    · simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal_apply]
    · have hne : (⟨i,a⟩ : Sigma m) ≠ ⟨j,b⟩ := fun he => hij (congrArg Sigma.fst he)
      simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal_apply_ne _ hne,
        Matrix.blockDiagonal'_apply_ne _ _ _ hij]
  rw [hsplit, det_blockDiagonal'_eq_prod]

/-- A reindexing with zero entries between blocks is the corresponding block
diagonal matrix. -/
theorem component_blocks_eq {n k : ℕ} {size : Fin k → ℕ} (A : ComponentMatrix n)
    (e : (Σ i, Fin (size i)) ≃ Fin n)
    (hzero : ∀ (i j : Σ i, Fin (size i)), i.1 ≠ j.1 → A (e i) (e j) = 0) :
    A.submatrix e e = Matrix.blockDiagonal' (fun i =>
      A.submatrix (fun j => e ⟨i,j⟩) (fun j => e ⟨i,j⟩)) := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    exact hzero ⟨i,a⟩ ⟨j,b⟩ hij

/-- The determinant of a matrix with no entries between distinct classes is the
product of its principal block determinants. -/
theorem det_eq_prod_componentBlocks {n k : ℕ} (A : ComponentMatrix n)
    (p : Fin n → Fin k) (hzero : ∀ i j, p i ≠ p j → A i j = 0) :
    A.det = ∏ c, (A.toSquareBlock p c).det := by
  apply Matrix.BlockTriangular.det_fintype
  intro i j hij
  exact hzero i j hij.ne'

/-- Reindex the support components as a dependent sum of finite intervals.
This gives disjoint connected principal blocks, with no entries between blocks. -/
theorem exists_component_partition {n : ℕ} (A : ComponentMatrix n)
    (hstar : ∀ i j, A j i = star (A i j)) :
    ∃ (k : ℕ) (size : Fin k → ℕ) (e : (Σ i, Fin (size i)) ≃ Fin n),
      (∑ i, size i) = n ∧
      (∀ (i j : Σ i, Fin (size i)), i.1 ≠ j.1 → A (e i) (e j) = 0) ∧
      ∀ c, (componentSupport (A.submatrix (fun i => e ⟨c,i⟩) (fun i => e ⟨c,i⟩))
        (fun i j => hstar (e ⟨c,i⟩) (e ⟨c,j⟩))).Connected := by
  classical
  let G := componentSupport A hstar
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let k := Fintype.card G.ConnectedComponent
  let q : Fin k ≃ G.ConnectedComponent := (Fintype.equivFin _).symm
  let _ (c : G.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
  let size (c : Fin k) := Fintype.card (q c).supp
  let f (c : Fin k) : Fin (size c) ≃ (q c).supp := (Fintype.equivFin _).symm
  let e := (Equiv.sigmaCongr q f).trans (Equiv.sigmaFiberEquiv G.connectedComponentMk)
  have he : ∀ i : Σ c, Fin (size c), e i = (f i.1 i.2).val := fun _ => rfl
  refine ⟨k, size, e, ?_, ?_, ?_⟩
  · simpa [Fintype.card_sigma] using Fintype.card_congr e
  · intro i j hij
    by_contra! hz
    have hi : G.connectedComponentMk (e i) = q i.1 := (f i.1 i.2).2
    have hj : G.connectedComponentMk (e j) = q j.1 := (f j.1 j.2).2
    have hd : e i ≠ e j := fun h => hij (q.injective (hi.symm.trans (h ▸ hj)))
    have hr : G.Adj (e i) (e j) := ⟨hd, hz⟩
    exact hij (q.injective (hi.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hr.reachable).trans hj)))
  · intro c
    let C := (q c).toSimpleGraph
    have hc : (C.comap (f c)).Connected :=
      (SimpleGraph.Iso.comap (f c) C).connected_iff.mpr (q c).connected_toSimpleGraph
    convert hc using 1
    ext i j
    change (i ≠ j ∧ A (e ⟨c,i⟩) (e ⟨c,j⟩) ≠ 0) ↔
      ((f c i).val ≠ (f c j).val ∧ A (f c i).val (f c j).val ≠ 0)
    rw [he, he]
    exact and_congr (not_congr ((Subtype.val_injective.comp (f c).injective).eq_iff.symm)) Iff.rfl

/-- Energy is additive under a component decomposition of a Hermitian matrix. -/
theorem weight_eq_sum_componentBlocks {n k : ℕ} {size : Fin k → ℕ} (A : ComponentMatrix n)
    (hstar : ∀ i j, A j i = star (A i j)) (e : (Σ i, Fin (size i)) ≃ Fin n)
    (hzero : ∀ (i j : Σ i, Fin (size i)), i.1 ≠ j.1 → A (e i) (e j) = 0) :
    componentWeight A =
      ∑ i, componentWeight (A.submatrix (fun j => e ⟨i,j⟩) (fun j => e ⟨i,j⟩)) := by
  classical
  let w (i j : Fin n) := if j ≠ i then (A i j).norm else 0
  have ha : Aᴴ = A := Matrix.ext fun i j => (hstar j i).symm
  have hE (i : Fin n) : univ.erase i = univ.filter (· ≠ i) := by ext j; simp
  have hh : ∑ i, ∑ j, w i j = 2 * componentWeight A := by
    simpa only [hE, sum_filter, w] using ordered_component_weight A ha
  have hf (i : Σ i, Fin (size i)) : (∑ j, w (e i) (e j)) = ∑ j : Fin (size i.1), w (e i) (e ⟨i.1,j⟩) := by
    rw [Fintype.sum_sigma, sum_eq_single i.1]
    · intro c _ hc
      apply sum_eq_zero
      intro a _
      simp [w, hzero i ⟨c,a⟩ hc.symm]
    · simp
  have hw (c : Fin k) : (∑ i : Fin (size c), ∑ j : Fin (size c), w (e ⟨c,i⟩) (e ⟨c,j⟩)) =
      2 * componentWeight (A.submatrix (fun j => e ⟨c,j⟩) (fun j => e ⟨c,j⟩)) := by
    let B := A.submatrix (fun j => e ⟨c,j⟩) (fun j => e ⟨c,j⟩)
    have hb : Bᴴ = B := Matrix.ext fun i j => (hstar (e ⟨c,j⟩) (e ⟨c,i⟩)).symm
    have hEB (i : Fin (size c)) : univ.erase i = univ.filter (· ≠ i) := by ext j; simp
    have hne (i j : Fin (size c)) : e ⟨c,j⟩ ≠ e ⟨c,i⟩ ↔ j ≠ i := by
      simp
    simpa only [w, hEB, hne, sum_filter, B, Matrix.submatrix_apply] using
      ordered_component_weight B hb
  have htotal := calc
    (∑ i, ∑ j, w i j) = ∑ i, ∑ j, w (e i) (e j) := by
      simp_rw [Equiv.sum_comp e]
      exact (Equiv.sum_comp e (fun i => ∑ j, w i j)).symm
    _ = ∑ i, ∑ j : Fin (size i.1), w (e i) (e ⟨i.1,j⟩) :=
      sum_congr rfl fun i _ => hf i
    _ = ∑ c, ∑ i : Fin (size c), ∑ j : Fin (size c), w (e ⟨c,i⟩) (e ⟨c,j⟩) :=
      Fintype.sum_sigma _
    _ = 2 * ∑ c, componentWeight (A.submatrix (fun j => e ⟨c,j⟩) (fun j => e ⟨c,j⟩)) := by
      rw [mul_sum]
      exact sum_congr rfl fun c _ => hw c
  omega

end Det15
