import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Roots

namespace Det15

open Finset
open scoped Matrix ComplexOrder

private theorem trace_mul_adjoint_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) : (X * Xᴴ).trace.re = ∑ i, ∑ j, Complex.normSq (X i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private theorem sum_mem_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Finset ι) (f : ι → ℝ) :
    (∑ i, if i ∈ u then f i else 0) = ∑ i ∈ u, f i := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

private theorem sum_const_ite_eq {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (p : Prop) [Decidable p] :
    (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  split <;> simp [*]

private theorem diagonal_capacity_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Z : Matrix m n ℂ) (a : m → ℝ) (b : n → ℝ)
    (hA : (Matrix.diagonal (fun i => (a i : ℂ)) - Z * Zᴴ).PosSemidef)
    (hB : (Matrix.diagonal (fun j => (b j : ℂ)) - Zᴴ * Z).PosSemidef)
    (hzero : ∀ i j, a i ≠ b j → Z i j = 0)
    (s : Finset m) (t : Finset n)
    (hcover : ∀ i j, a i = b j → i ∈ s ∨ j ∈ t) :
    ∑ i, ∑ j, Complex.normSq (Z i j) ≤ (∑ i ∈ s, a i) + ∑ j ∈ t, b j := by
  classical
  let w (i : m) (j : n) := Complex.normSq (Z i j)
  have hr (i : m) : ∑ j, w i j ≤ a i := by
    have h := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
    simpa only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.sub_re,
      Complex.ofReal_re, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.re_sum, sub_nonneg, w] using h
  have hc (j : n) : ∑ i, w i j ≤ b j := by
    have h := (Complex.nonneg_iff.mp (hB.diag_nonneg (i := j))).1
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.sub_re,
      Complex.ofReal_re, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.normSq_eq_conj_mul_self.symm, Complex.ofReal_re, sub_nonneg] at h
    exact h
  have hw (i j) : w i j ≤ (if i ∈ s then w i j else 0) + (if j ∈ t then w i j else 0) := by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;> simp only [hi, hj, if_pos, if_false]
    · linarith [Complex.normSq_nonneg (Z i j)]
    · simp
    · simp
    · have hab : a i ≠ b j := fun h => (hcover i j h).elim hi hj
      simp [w, hzero i j hab]
  calc
    (∑ i, ∑ j, w i j) ≤ ∑ i, ∑ j, ((if i ∈ s then w i j else 0) + (if j ∈ t then w i j else 0)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hw i j
    _ = (∑ i ∈ s, ∑ j, w i j) + ∑ j ∈ t, ∑ i, w i j := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun i j => if j ∈ t then w i j else 0)]
      congr 1
      · exact (sum_congr rfl fun i _ => sum_const_ite_eq (w i) (i ∈ s)).trans
          (sum_mem_eq s fun i => ∑ j, w i j)
      · exact (sum_congr rfl fun j _ => sum_const_ite_eq (fun i => w i j) (j ∈ t)).trans
          (sum_mem_eq t fun j => ∑ i, w i j)
    _ ≤ _ := add_le_add (sum_le_sum fun i _ => hr i) (sum_le_sum fun j _ => hc j)

/-- Bound the squared Frobenius norm of a rectangle intertwining two Hermitian
operators. To cover a shared eigenvalue, take all of its eigenvalue indices
on either side. Taking the side with smaller multiplicity gives the spectral
rectangle bound. The certificate consists of a cover and the spectral sums. -/
theorem spectral_rectangle_trace_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℂ)
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hAX : (A - X * Xᴴ).PosSemidef) (hBX : (B - Xᴴ * X).PosSemidef)
    (hcomm : A * X = X * B) (s : Finset m) (t : Finset n)
    (hcover : ∀ i j, ha.eigenvalues i = hb.eigenvalues j → i ∈ s ∨ j ∈ t) :
    ∑ i, ∑ j, Complex.normSq (X i j) ≤
      (∑ i ∈ s, ha.eigenvalues i) + ∑ j ∈ t, hb.eigenvalues j := by
  let U : Matrix m m ℂ := ha.eigenvectorUnitary
  let V : Matrix n n ℂ := hb.eigenvectorUnitary
  let Z := Uᴴ * X * V
  let D := Matrix.diagonal fun i => (ha.eigenvalues i : ℂ)
  let E := Matrix.diagonal fun j => (hb.eigenvalues j : ℂ)
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem ha.eigenvectorUnitary.2
  have hu' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem ha.eigenvectorUnitary.2
  have hv : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hb.eigenvectorUnitary.2
  have hv' : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hb.eigenvectorUnitary.2
  have hd : Uᴴ * A * U = D := by
    change star U * A * U = Matrix.diagonal (RCLike.ofReal ∘ ha.eigenvalues)
    simpa only [Unitary.conjStarAlgAut_star_apply] using ha.conjStarAlgAut_star_eigenvectorUnitary
  have he : Vᴴ * B * V = E := by
    change star V * B * V = Matrix.diagonal (RCLike.ofReal ∘ hb.eigenvalues)
    simpa only [Unitary.conjStarAlgAut_star_apply] using hb.conjStarAlgAut_star_eigenvectorUnitary
  have hzA : Z * Zᴴ = Uᴴ * (X * Xᴴ) * U := by
    simp only [Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc
      _ = Uᴴ * (X * ((V * Vᴴ) * (Xᴴ * U))) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hv']
  have hzB : Zᴴ * Z = Vᴴ * (Xᴴ * X) * V := by
    simp only [Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc
      _ = Vᴴ * (Xᴴ * ((U * Uᴴ) * (X * V))) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hu']
  have hpA : (D - Z * Zᴴ).PosSemidef := by
    rw [← hd, hzA, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact hAX.conjTranspose_mul_mul_same U
  have hpB : (E - Zᴴ * Z).PosSemidef := by
    rw [← he, hzB, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact hBX.conjTranspose_mul_mul_same V
  have hdiagComm : D * Z = Z * E := by
    rw [← hd, ← he]
    calc
      _ = (Uᴴ * (A * (U * Uᴴ)) * X) * V := by simp only [Z, Matrix.mul_assoc]
      _ = Uᴴ * (A * X) * V := by simp [hu', Matrix.mul_assoc]
      _ = Uᴴ * (X * B) * V := by rw [hcomm]
      _ = Uᴴ * X * ((V * Vᴴ) * B) * V := by simp [hv', Matrix.mul_assoc]
      _ = _ := by simp only [Z, Matrix.mul_assoc]
  have hz (i j) (hne : ha.eigenvalues i ≠ hb.eigenvalues j) : Z i j = 0 := by
    have h := congr_fun (congr_fun hdiagComm i) j
    simp only [D, E, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hp : ((ha.eigenvalues i : ℂ) - (hb.eigenvalues j : ℂ)) * Z i j = 0 := by
      rw [sub_mul, mul_comm (hb.eigenvalues j : ℂ), h, sub_self]
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))
  have htrace : (Z * Zᴴ).trace = (X * Xᴴ).trace := by
    rw [hzA, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hu', Matrix.one_mul]
  rw [← trace_mul_adjoint_eq_sum, ← htrace, trace_mul_adjoint_eq_sum]
  exact diagonal_capacity_bound Z ha.eigenvalues hb.eigenvalues hpA hpB hz s t hcover

/-- Multiplicity of a value in a finite family of eigenvalues. -/
noncomputable def spectralMultiplicity {ι : Type*} [Fintype ι] (f : ι → ℝ) (r : ℝ) : ℕ :=
  by classical exact (univ.filter fun i => f i = r).card

private theorem sum_selected_eigenvalues {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (s : Finset ℝ) (h : ∀ i, f i ∈ s) (p : ℝ → Prop) [DecidablePred p] :
    (∑ i ∈ univ.filter (fun i => p (f i)), f i) =
      ∑ r ∈ s, if p r then (spectralMultiplicity f r : ℝ) * r else 0 := by
  classical
  let t := univ.filter fun i => p (f i)
  change (∑ i ∈ t, f i) = _
  rw [← sum_fiberwise_of_maps_to' (s := t) (t := s) (g := f) (fun i _ => h i) (fun r : ℝ => r)]
  apply sum_congr rfl
  intro r hr
  by_cases hp : p r
  · have he : t.filter (fun i => f i = r) = univ.filter (fun i => f i = r) := by
      ext i
      simp only [t, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hi => ⟨hi.symm ▸ hp, hi⟩⟩
    simp [he, hp, spectralMultiplicity, nsmul_eq_mul]
  · have he : t.filter (fun i => f i = r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hpi, he⟩ := mem_filter.mp hi
      exact hp (he ▸ (mem_filter.mp hpi).2)
    simp [he, hp]

/-- Spectral capacity obtained by summing each common eigenvalue with the
smaller of its two multiplicities. The finite set may include other values. -/
theorem spectral_rectangle_multiplicity_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℂ)
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hAX : (A - X * Xᴴ).PosSemidef) (hBX : (B - Xᴴ * X).PosSemidef)
    (hcomm : A * X = X * B) (s : Finset ℝ)
    (hsA : ∀ i, ha.eigenvalues i ∈ s) (hsB : ∀ j, hb.eigenvalues j ∈ s) :
    ∑ i, ∑ j, Complex.normSq (X i j) ≤
      ∑ r ∈ s, (min (spectralMultiplicity ha.eigenvalues r) (spectralMultiplicity hb.eigenvalues r) : ℕ) * r := by
  classical
  let p (r : ℝ) := spectralMultiplicity ha.eigenvalues r ≤ spectralMultiplicity hb.eigenvalues r
  let u := univ.filter fun i => p (ha.eigenvalues i)
  let v := univ.filter fun j => ¬ p (hb.eigenvalues j)
  have hcover (i j) (h : ha.eigenvalues i = hb.eigenvalues j) : i ∈ u ∨ j ∈ v := by
    by_cases hp : p (ha.eigenvalues i)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hp⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h ▸ hp⟩)
  have h := spectral_rectangle_trace_bound X ha hb hAX hBX hcomm u v hcover
  have hrow := sum_selected_eigenvalues ha.eigenvalues s hsA p
  have hcol := sum_selected_eigenvalues hb.eigenvalues s hsB (fun r => ¬ p r)
  change (∑ i ∈ u, ha.eigenvalues i) = _ at hrow
  change (∑ j ∈ v, hb.eigenvalues j) = _ at hcol
  rw [hrow, hcol, ← sum_add_distrib] at h
  refine h.trans_eq (sum_congr rfl fun r _ => ?_)
  by_cases hp : spectralMultiplicity ha.eigenvalues r ≤ spectralMultiplicity hb.eigenvalues r
  · simp [p, hp]
  · simp [p, hp, min_eq_right (le_of_lt (lt_of_not_ge hp))]

/-- Apply the rectangle inequality to invariant coordinate blocks of the two
Gram matrices. The complementary blocks may have arbitrary sizes. -/
theorem gram_block_spectral_rectangle {m m' n n' : Type*}
    [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    [DecidableEq m] [DecidableEq n]
    {X : Matrix m n ℂ} {Y : Matrix m n' ℂ} {Z : Matrix m' n ℂ} {W : Matrix m' n' ℂ}
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} {A' : Matrix m' m' ℂ} {B' : Matrix n' n' ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hA : Matrix.fromBlocks X Y Z W * (Matrix.fromBlocks X Y Z W)ᴴ = Matrix.fromBlocks A 0 0 A')
    (hB : (Matrix.fromBlocks X Y Z W)ᴴ * Matrix.fromBlocks X Y Z W = Matrix.fromBlocks B 0 0 B')
    (hflat : ∀ i j, Complex.normSq (X i j) = 1) (s : Finset ℝ)
    (hsA : ∀ i, ha.eigenvalues i ∈ s) (hsB : ∀ j, hb.eigenvalues j ∈ s) :
    (Fintype.card m : ℝ) * Fintype.card n ≤
      ∑ r ∈ s, (min (spectralMultiplicity ha.eigenvalues r) (spectralMultiplicity hb.eigenvalues r) : ℕ) * r := by
  have hprod : Matrix.fromBlocks A 0 0 A' * Matrix.fromBlocks X Y Z W =
      Matrix.fromBlocks X Y Z W * Matrix.fromBlocks B 0 0 B' := by
    rw [← hA, ← hB, Matrix.mul_assoc]
  have hcomm : A * X = X * B := by
    simpa only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.zero_mul, Matrix.mul_zero, add_zero] using congrArg Matrix.toBlocks₁₁ hprod
  have hrows : X * Xᴴ + Y * Yᴴ = A := by
    simpa only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ hA
  have hcols : Xᴴ * X + Zᴴ * Z = B := by
    simpa only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ hB
  have hpA : (A - X * Xᴴ).PosSemidef := by
    rw [← hrows, add_comm, add_sub_cancel_right]
    exact Matrix.posSemidef_self_mul_conjTranspose Y
  have hpB : (B - Xᴴ * X).PosSemidef := by
    rw [← hcols, add_comm, add_sub_cancel_right]
    exact Matrix.posSemidef_conjTranspose_mul_self Z
  have h := spectral_rectangle_multiplicity_bound X ha hb hpA hpB hcomm s hsA hsB
  simpa [hflat, mul_comm] using h

private theorem count_charpoly_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (r : ℝ) [DecidableEq ℂ] :
    A.charpoly.roots.count (r : ℂ) = spectralMultiplicity ha.eigenvalues r := by
  classical
  rw [ha.roots_charpoly_eq_eigenvalues, Multiset.count_map]
  unfold spectralMultiplicity
  simp only [← Finset.filter_val, ← Finset.card_def, Function.comp_apply]
  congr 1
  ext i
  simp [eq_comm, show (RCLike.ofReal : ℝ → ℂ) = Complex.ofReal by rfl]

private theorem root_count_of_common_factor {p q r : Polynomial ℂ} [DecidableEq ℂ]
    (hq : p * q ≠ 0) (hr : p * r ≠ 0) (hc : IsCoprime q r) (x : ℂ) :
    min ((p*q).roots.count x) ((p*r).roots.count x) = p.roots.count x := by
  rw [Polynomial.roots_mul hq, Polynomial.roots_mul hr, Multiset.count_add, Multiset.count_add]
  have hzero : q.roots.count x = 0 ∨ r.roots.count x = 0 := by
    by_contra! h
    have hrootQ := Polynomial.isRoot_of_mem_roots ((Multiset.count_pos.mp (Nat.pos_of_ne_zero h.1)))
    have hrootR := Polynomial.isRoot_of_mem_roots ((Multiset.count_pos.mp (Nat.pos_of_ne_zero h.2)))
    obtain ⟨a,b,hab⟩ := hc
    have hh := congrArg (Polynomial.eval x) hab
    simp [Polynomial.IsRoot.def.mp hrootQ, Polynomial.IsRoot.def.mp hrootR] at hh
  rcases hzero with h | h <;> omega

/-- A common characteristic factor with coprime cofactors gives an exact
spectral rectangle certificate. A Bézout identity can certify coprimality,
and the available capacity is the real part of the sum of the factor's roots. -/
theorem spectral_rectangle_of_common_factor {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℂ)
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hAX : (A - X * Xᴴ).PosSemidef) (hBX : (B - Xᴴ * X).PosSemidef)
    (hcomm : A * X = X * B) {p q r : Polynomial ℂ}
    (hA : A.charpoly = p*q) (hB : B.charpoly = p*r) (hc : IsCoprime q r) :
    ∑ i, ∑ j, Complex.normSq (X i j) ≤ p.roots.sum.re := by
  classical
  let s := univ.image ha.eigenvalues ∪ univ.image hb.eigenvalues
  have hsA (i : m) : ha.eigenvalues i ∈ s :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hsB (j : n) : hb.eigenvalues j ∈ s :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have h := spectral_rectangle_multiplicity_bound X ha hb hAX hBX hcomm s hsA hsB
  have hnonA : p*q ≠ 0 := hA ▸ A.charpoly_monic.ne_zero
  have hnonB : p*r ≠ 0 := hB ▸ B.charpoly_monic.ne_zero
  have hcnt (a : ℝ) : min (spectralMultiplicity ha.eigenvalues a)
      (spectralMultiplicity hb.eigenvalues a) = p.roots.count (a : ℂ) := by
    rw [← count_charpoly_root ha, ← count_charpoly_root hb, hA, hB]
    exact root_count_of_common_factor hnonA hnonB hc a
  have hsupp : p.roots.toFinset ⊆ s.image Complex.ofReal := by
    intro x hx
    have hp : x ∈ p.roots := Multiset.mem_toFinset.mp hx
    have hAroot : x ∈ A.charpoly.roots := by
      rw [hA, Polynomial.roots_mul hnonA]
      exact Multiset.mem_add.mpr (Or.inl hp)
    rw [ha.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hAroot
    obtain ⟨i,_,rfl⟩ := hAroot
    exact mem_image_of_mem _ (hsA i)
  have heq : ∑ a ∈ s, (p.roots.count (a : ℂ) : ℝ) * a = p.roots.sum.re := by
    let f := fun x : ℂ => (p.roots.count x : ℝ) * x.re
    calc
      _ = ∑ x ∈ s.image Complex.ofReal, f x := by
        rw [sum_image (fun _ _ _ _ he => Complex.ofReal_injective he)]
        rfl
      _ = ∑ x ∈ p.roots.toFinset, f x := by
        symm
        apply sum_subset hsupp
        intro x _ hx
        have hz : p.roots.count x = 0 :=
          Multiset.count_eq_zero.mpr (fun hh => hx (Multiset.mem_toFinset.mpr hh))
        change (p.roots.count x : ℝ) * x.re = 0
        rw [hz]
        simp
      _ = (p.roots.map Complex.re).sum := by
        simpa only [f, nsmul_eq_mul] using (Finset.sum_multiset_map_count p.roots Complex.re).symm
      _ = p.roots.sum.re := (map_multiset_sum Complex.reAddGroupHom p.roots).symm
  simpa only [hcnt, heq] using h

end Det15
