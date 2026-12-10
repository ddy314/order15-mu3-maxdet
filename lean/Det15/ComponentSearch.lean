import Det15.Finite
import Det15.ExactDet
import Det15.PrincipalMinors
import Det15.ConnectedOrder

namespace Det15

open Finset
open scoped Matrix

abbrev ComponentMatrix (n : ℕ) := Matrix (Fin n) (Fin n) Eisenstein

/-- Edge alphabet after the two-vertex test, closed under multiplication by sixth roots. -/
def edgeAlphabet : List Eisenstein :=
  0 :: (largeDetEdgeLabels ++ largeDetEdgeLabels.map Neg.neg).eraseDups

def sixthRoots : List Eisenstein := [1, ⟨0,1⟩, ⟨-1,-1⟩, -1, ⟨0,-1⟩, ⟨1,1⟩]

private def anchorLabels : List Eisenstein :=
  [⟨-3,-3⟩, ⟨-3,-2⟩, ⟨-3,-1⟩, ⟨-2,-2⟩, ⟨-2,-1⟩, ⟨-1,-1⟩]

theorem edgeAlphabet_count : edgeAlphabet.length = 37 := by decide +kernel

theorem edgeAlphabet_star {z : Eisenstein} (hz : z ∈ edgeAlphabet) : star z ∈ edgeAlphabet := by
  have h : edgeAlphabet.all (fun a => decide (star a ∈ edgeAlphabet)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)

theorem sixthRoots_mul {s t : Eisenstein} (hs : s ∈ sixthRoots) (ht : t ∈ sixthRoots) :
    s*t ∈ sixthRoots := by
  have h : sixthRoots.all (fun a => sixthRoots.all (fun u => decide (a*u ∈ sixthRoots))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht)

theorem edgeAlphabet_mul_unit {z s : Eisenstein} (hz : z ∈ edgeAlphabet) (hs : s ∈ sixthRoots) :
    z*s ∈ edgeAlphabet := by
  have h : edgeAlphabet.all (fun a => sixthRoots.all (fun u => decide (a*u ∈ edgeAlphabet))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h z hz) s hs)

theorem sixthRoots_star {s : Eisenstein} (hs : s ∈ sixthRoots) : star s ∈ sixthRoots := by
  have h : sixthRoots.all (fun s => decide (star s ∈ sixthRoots)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

theorem sixthRoots_star_mul {s : Eisenstein} (hs : s ∈ sixthRoots) : star s * s = 1 := by
  have h : sixthRoots.all (fun s => decide (star s * s = 1)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

private theorem has_anchor {z : Eisenstein} (hz : z ∈ edgeAlphabet) (hn : z ≠ 0) :
    ∃ s ∈ sixthRoots, z*s ∈ anchorLabels := by
  have h : edgeAlphabet.all (fun a => decide (a = 0) ||
      sixthRoots.any (fun s => decide (a*s ∈ anchorLabels))) = true := by decide +kernel
  have h' := List.all_eq_true.mp h z hz
  simp [hn, List.any_eq_true] at h'
  exact h'

private def words (alphabet : List Eisenstein) : (n : ℕ) → ℤ → List (Fin n → Eisenstein)
  | 0, _ => [Fin.elim0]
  | n + 1, b => (alphabet.filter fun a => decide (a.norm ≤ b)).flatMap fun a =>
      (words alphabet n (b-a.norm)).map (Fin.cons a)

private theorem word_mem {alphabet : List Eisenstein} {n : ℕ} (x : Fin n → Eisenstein) (b : ℤ)
    (hx : ∀ i, x i ∈ alphabet) (hw : ∑ i, (x i).norm ≤ b) : x ∈ words alphabet n b := by
  induction n generalizing b with
  | zero =>
    simp only [words, List.mem_singleton]
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hw
    have ht : 0 ≤ ∑ i : Fin n, (x i.succ).norm := sum_nonneg fun _ _ => norm_nonneg _
    apply List.mem_flatMap.mpr
    refine ⟨x 0, List.mem_filter.mpr ⟨hx 0, decide_eq_true (by omega)⟩,
      List.mem_map.mpr ⟨fun i => x i.succ, ih _ _ (fun i => hx i.succ) (by omega), ?_⟩⟩
    exact Fin.cons_self_tail x

/-- Nonzero columns whose first nonzero entry is an orbit representative. -/
private def anchoredColumns : (n : ℕ) → ℤ → List (Fin n → Eisenstein)
  | 0, _ => []
  | n + 1, b =>
    ((anchorLabels.filter fun a => decide (a.norm ≤ b)).flatMap fun a =>
      (words edgeAlphabet n (b - a.norm)).map (Fin.cons a)) ++
    (anchoredColumns n b).map (Fin.cons 0)

theorem sixthRoots_norm {s : Eisenstein} (hs : s ∈ sixthRoots) : s.norm = 1 := by
  have he := congrArg QuadraticAlgebra.re (QuadraticAlgebra.algebraMap_norm_eq_mul_star s)
  rw [mul_comm, sixthRoots_star_mul hs] at he
  exact he

private theorem column_can_anchor {n : ℕ} (x : Fin n → Eisenstein) (b : ℤ)
    (hlabel : ∀ i, x i ∈ edgeAlphabet) (hn : ∃ i, x i ≠ 0)
    (hw : ∑ i, (x i).norm ≤ b) :
    ∃ s ∈ sixthRoots, (fun i => x i * s) ∈ anchoredColumns n b := by
  induction n generalizing b with
  | zero => obtain ⟨i, _⟩ := hn; exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hw
    have ht : 0 ≤ ∑ i : Fin n, (x i.succ).norm := sum_nonneg fun _ _ => norm_nonneg _
    by_cases h0 : x 0 = 0
    · have htail : ∃ i : Fin n, x i.succ ≠ 0 := by
        obtain ⟨i, hi⟩ := hn
        cases i using Fin.cases with
        | zero => exact (hi h0).elim
        | succ i => exact ⟨i, hi⟩
      rw [h0, QuadraticAlgebra.norm_zero, zero_add] at hw
      obtain ⟨s, hs, hxs⟩ := ih (fun i => x i.succ) b (fun i => hlabel i.succ) htail hw
      refine ⟨s, hs, List.mem_append_right _ (List.mem_map.mpr ⟨_, hxs, ?_⟩)⟩
      funext i
      cases i using Fin.cases <;> simp [h0]
    · obtain ⟨s, hs, hxs⟩ := has_anchor (hlabel 0) h0
      have hhead : (x 0 * s).norm ≤ b := by rw [map_mul, sixthRoots_norm hs, mul_one]; omega
      have htail : ∑ i : Fin n, (x i.succ * s).norm ≤ b - (x 0*s).norm := by
        simp only [map_mul, sixthRoots_norm hs, mul_one]
        omega
      refine ⟨s, hs, List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,
        List.mem_filter.mpr ⟨hxs, decide_eq_true hhead⟩,
        List.mem_map.mpr ⟨_, word_mem (fun i => x i.succ * s) _
          (fun i => edgeAlphabet_mul_unit (hlabel i.succ) hs) htail, ?_⟩⟩)⟩
      exact Fin.cons_self_tail (fun i => x i * s)

private def extensionColumns (n : ℕ) (b : ℤ) : List (Fin n → Eisenstein) :=
  match n with
  | 0 => [Fin.elim0]
  | n + 1 => anchoredColumns (n + 1) b

/-- Border a matrix with one vertex, preserving the diagonal `5` and Hermitian symmetry. -/
def borderComponent {n : ℕ} (A : ComponentMatrix n) (x : Fin n → Eisenstein) :
    ComponentMatrix (n + 1) :=
  fun i => Fin.lastCases (Fin.snoc (fun j => star (x j)) 5) (fun k => Fin.snoc (A k) (x k)) i

def componentWeight {n : ℕ} (A : ComponentMatrix n) : ℤ :=
  ∑ j, ∑ i ∈ univ.filter (· < j), (A i j).norm

theorem componentWeight_succ {n : ℕ} (A : ComponentMatrix (n+1)) :
    componentWeight A = componentWeight (dropLast A) + ∑ i : Fin n, (A i.castSucc (Fin.last n)).norm := by
  simp only [componentWeight, sum_filter]
  rw [Fin.sum_univ_castSucc]
  have h₁ (j : Fin n) : (∑ i : Fin (n+1), if i < j.castSucc then (A i j.castSucc).norm else 0) =
      ∑ i : Fin n, if i < j then (dropLast A i j).norm else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [dropLast, not_lt_of_ge (Fin.le_last j.castSucc)]
  have h₂ : (∑ i : Fin (n+1), if i < Fin.last n then (A i (Fin.last n)).norm else 0) =
      ∑ i : Fin n, (A i.castSucc (Fin.last n)).norm := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.castSucc_lt_last]
  simp_rw [h₁, h₂]

/-- A connected ordering requires at least one unit of weight for every vertex
after the first. -/
theorem component_order_le_weight_add_one {n : ℕ} (A : ComponentMatrix n)
    (hord : ∀ j, 0 < j.val → ∃ i, i < j ∧ A i j ≠ 0) :
    (n : ℤ) ≤ componentWeight A + 1 := by
  induction n with
  | zero => simp [componentWeight]
  | succ n ih =>
    rw [componentWeight_succ]
    cases n with
    | zero => simp [componentWeight]
    | succ n =>
      have hp := ih (dropLast A) (fun j hj => by
        obtain ⟨i, hi, hz⟩ := hord j.castSucc hj
        let k : Fin (n+1) := ⟨i.val, lt_trans hi j.isLt⟩
        exact ⟨k, hi, hz⟩)
      obtain ⟨i, hi, hz⟩ := hord (Fin.last (n+1)) (by simp)
      let k : Fin (n+1) := ⟨i.val, hi⟩
      have he : 0 < (A k.castSucc (Fin.last (n+1))).norm := by
        exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun he => hz (norm_eq_zero.mp he)))
      have hsum := single_le_sum (f := fun j : Fin (n+1) => (A j.castSucc (Fin.last (n+1))).norm)
        (fun j _ => norm_nonneg _) (mem_univ k)
      omega

def componentPasses {n : ℕ} (A : ComponentMatrix n) : Bool :=
  decide (componentWeight A ≤ 18 ∧ bound * 5^n < (exactDet A).re * 15^15)

/-- Extend a list of connected prefixes by one vertex and run the exact tests. -/
def extendComponentCatalogue {n : ℕ} (b : ℤ) (l : List (ComponentMatrix n)) :
    List (ComponentMatrix (n+1)) :=
  l.flatMap fun A => (extensionColumns n (b - componentWeight A)).filterMap fun x =>
    let C := borderComponent A x
    if componentPasses C then some C else none

/-- Generate connected prefixes with anchored columns and test each completed prefix. -/
def componentCatalogueWithBudget (b : ℤ) : (n : ℕ) → List (ComponentMatrix n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => extendComponentCatalogue b (componentCatalogueWithBudget b n)

def componentCatalogue (n : ℕ) : List (ComponentMatrix n) := componentCatalogueWithBudget 18 n

def prefixPasses : {n : ℕ} → ComponentMatrix n → Prop
  | 0, _ => True
  | _ + 1, A => componentPasses A = true ∧ prefixPasses (dropLast A)

def switchComponent {n : ℕ} (A : ComponentMatrix n) (s : Fin n → Eisenstein) : ComponentMatrix n :=
  fun i j => star (s i) * A i j * s j

theorem switch_preserves_weight {n : ℕ} (A : ComponentMatrix n) (s : Fin n → Eisenstein)
    (hs : ∀ i, s i ∈ sixthRoots) : componentWeight (switchComponent A s) = componentWeight A := by
  simp [componentWeight, switchComponent, fun i => sixthRoots_norm (hs i)]

theorem switch_preserves_det {n : ℕ} (A : ComponentMatrix n) (s : Fin n → Eisenstein)
    (hs : ∀ i, s i ∈ sixthRoots) : (switchComponent A s).det = A.det := by
  have hm : switchComponent A s = Matrix.diagonal (star ∘ s) * A * Matrix.diagonal s := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  rw [mul_right_comm, ← prod_mul_distrib]
  have hu (i : Fin n) : star (s i) * s i = 1 := sixthRoots_star_mul (hs i)
  simp [hu]

theorem switch_preserves_test {n : ℕ} (A : ComponentMatrix n) (s : Fin n → Eisenstein)
    (hs : ∀ i, s i ∈ sixthRoots) : componentPasses (switchComponent A s) = componentPasses A := by
  simp only [componentPasses, switch_preserves_weight A s hs, exactDet_eq_det, switch_preserves_det A s hs]

/-- A connected border can be extended from any list containing the switched
principal prefix. -/
theorem switch_border_mem {n : ℕ} (b : ℤ) (A : ComponentMatrix (n+1))
    (l : List (ComponentMatrix n)) (s : Fin n → Eisenstein) (hs : ∀ i, s i ∈ sixthRoots)
    (hsA : switchComponent (dropLast A) s ∈ l)
    (hdiag : A (Fin.last n) (Fin.last n) = 5)
    (hstar : ∀ i : Fin n, A (Fin.last n) i.castSucc = star (A i.castSucc (Fin.last n)))
    (hlabel : ∀ i : Fin n, A i.castSucc (Fin.last n) ∈ edgeAlphabet)
    (hne : 0 < n → ∃ i : Fin n, A i.castSucc (Fin.last n) ≠ 0)
    (hpass : componentPasses A = true) (hweight : componentWeight A ≤ b) :
    ∃ t : Fin (n+1) → Eisenstein, (∀ i, t i ∈ sixthRoots) ∧
      switchComponent A t ∈ extendComponentCatalogue b l := by
  rw [componentWeight_succ] at hweight
  let x (i : Fin n) := star (s i) * A i.castSucc (Fin.last n)
  have hx i : x i ∈ edgeAlphabet := by
    rw [show x i = A i.castSucc (Fin.last n) * star (s i) by exact mul_comm _ _]
    exact edgeAlphabet_mul_unit (hlabel i) (sixthRoots_star (hs i))
  let slack := b - componentWeight (switchComponent (dropLast A) s)
  have hbudget : ∑ i, (x i).norm ≤ slack := by
    dsimp [slack, x]
    simp only [switch_preserves_weight _ _ hs, map_mul, QuadraticAlgebra.norm_star,
      fun i => sixthRoots_norm (hs i), one_mul]
    omega
  obtain ⟨v, hv, hxv⟩ : ∃ v ∈ sixthRoots, (fun i => x i * v) ∈ extensionColumns n slack := by
    cases n with
    | zero =>
      refine ⟨1, by decide, ?_⟩
      simp only [extensionColumns, List.mem_singleton]
      exact funext (fun i => Fin.elim0 i)
    | succ n =>
      refine column_can_anchor x slack hx ?_ hbudget
      obtain ⟨k, hk⟩ := hne (by omega)
      refine ⟨k, fun hz => hk ?_⟩
      have he := congrArg (fun t => s k * t) hz
      change s k * (star (s k) * A k.castSucc (Fin.last (n+1))) = s k * 0 at he
      rw [← mul_assoc, mul_comm (s k) (star (s k)), sixthRoots_star_mul (hs k), one_mul, mul_zero] at he
      exact he
  let t : Fin (n+1) → Eisenstein := Fin.snoc (α := fun _ => Eisenstein) s v
  have ht i : t i ∈ sixthRoots := by
    cases i using Fin.lastCases with
    | last => simpa [t] using hv
    | cast i => simpa [t] using hs i
  have he : borderComponent (switchComponent (dropLast A) s) (fun i => x i * v) =
      switchComponent A t := by
    apply Matrix.ext
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [borderComponent, switchComponent, t, x, Fin.lastCases_last,
        Fin.lastCases_castSucc, Fin.snoc_last, Fin.snoc_castSucc, dropLast, Matrix.submatrix_apply]
    · rw [hdiag]
      calc
        5 = 5 * (star v * v) := by rw [sixthRoots_star_mul hv, mul_one]
        _ = _ := by ring
    · rw [hstar]
      simp only [star_mul, star_star]
      ring
  refine ⟨t, ht, List.mem_flatMap.mpr ⟨_, hsA, List.mem_filterMap.mpr ⟨_, hxv, ?_⟩⟩⟩
  dsimp
  rw [he, switch_preserves_test _ _ ht, hpass]
  rfl

/-- Completeness of the anchored search for a matrix in connected order whose
principal prefixes satisfy the energy and determinant tests. -/
theorem componentCatalogueWithBudget_complete_ordered {n : ℕ} (b : ℤ) (A : ComponentMatrix n)
    (hdiag : ∀ i, A i i = 5) (hstar : ∀ i j, A j i = star (A i j))
    (hlabel : ∀ i j, i < j → A i j ∈ edgeAlphabet)
    (hord : ∀ j, 0 < j.val → ∃ i, i < j ∧ A i j ≠ 0)
    (hpass : prefixPasses A) (hweight : componentWeight A ≤ b) :
    ∃ s : Fin n → Eisenstein, (∀ i, s i ∈ sixthRoots) ∧
      switchComponent A s ∈ componentCatalogueWithBudget b n := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, (fun i => Fin.elim0 i), ?_⟩
    apply List.mem_singleton.mpr
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    have hsum := hweight
    rw [componentWeight_succ] at hsum
    have hwt : componentWeight (dropLast A) ≤ b := by
      have h : 0 ≤ ∑ i : Fin n, (A i.castSucc (Fin.last n)).norm := sum_nonneg fun _ _ => norm_nonneg _
      omega
    obtain ⟨s, hs, hsA⟩ := ih (dropLast A) (fun i => hdiag i.castSucc)
      (fun i j => hstar i.castSucc j.castSucc) (fun i j hij => hlabel _ _ hij)
      (fun j hj => by
        obtain ⟨i, hi, hA⟩ := hord j.castSucc hj
        let k : Fin n := ⟨i.val, lt_trans hi j.isLt⟩
        have hk : k.castSucc = i := rfl
        exact ⟨k, hi, by simpa only [dropLast, Matrix.submatrix_apply, hk] using hA⟩) hpass.2 hwt
    apply switch_border_mem b A _ s hs hsA (hdiag _) (fun i => hstar _ _)
      (fun i => hlabel _ _ (Fin.castSucc_lt_last i)) _ hpass.1 hweight
    intro hn
    obtain ⟨i, hi, hz⟩ := hord (Fin.last n) hn
    exact ⟨⟨i.val, hi⟩, hz⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem componentCatalogue_three_count : (componentCatalogue 3).length = 157 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem componentCatalogue_four_weight_five_count :
    (componentCatalogueWithBudget 5 4).length = 258 := by decide +kernel

end Det15
