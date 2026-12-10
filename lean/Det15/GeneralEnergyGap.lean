import Det15.IsolateFrame
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Det15

open Finset
open scoped Matrix

private def coordinateSum : Eisenstein →+ Phase where
  toFun z := (z.re : Phase) + (z.im : Phase)
  map_zero' := rfl
  map_add' a b := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]
    abel

private theorem coordinateSum_root (e : Phase) : coordinateSum (root e) = 1 := by
  fin_cases e <;> decide

private theorem unit_coordinate_cases : ∀ a b : Fin 3,
    let z : Eisenstein := ⟨(a.val : ℤ)-1,(b.val : ℤ)-1⟩
    z.norm = 1 → coordinateSum z = 1 → ∃ e : Phase, root e = z := by decide +kernel

private theorem root_of_norm_and_coordinateSum (z : Eisenstein)
    (hn : z.norm = 1) (hc : coordinateSum z = 1) : ∃ e : Phase, root e = z := by
  have hn' := hn
  simp only [QuadraticAlgebra.norm_def] at hn'
  have ha₂ : 3*z.re^2 ≤ 4 := by nlinarith [sq_nonneg (2*z.im-z.re)]
  have hb₂ : 3*z.im^2 ≤ 4 := by nlinarith [sq_nonneg (2*z.re-z.im)]
  have hbnd (x : ℤ) (h : 3*x^2 ≤ 4) : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> by_contra! hn
    · have hx : x ≤ -2 := by omega
      nlinarith [sq_nonneg (x+2)]
    · have hx : 2 ≤ x := by omega
      nlinarith [sq_nonneg (x-2)]
  obtain ⟨ha₁,ha₃⟩ := hbnd _ ha₂
  obtain ⟨hb₁,hb₃⟩ := hbnd _ hb₂
  let a : Fin 3 := ⟨(z.re+1).toNat, by omega⟩
  let b : Fin 3 := ⟨(z.im+1).toNat, by omega⟩
  have hz : (⟨(a.val : ℤ)-1,(b.val : ℤ)-1⟩ : Eisenstein) = z := by
    apply QuadraticAlgebra.ext <;> dsimp [a,b] <;> omega
  exact unit_coordinate_cases a b (hz.symm ▸ hn) (hz.symm ▸ hc) |>.imp fun _ he => he.trans hz

set_option maxHeartbeats 650000 in
/-- Complete the Gram of a family of all but one orthogonal third-root row. -/
theorem complete_orthogonal_rows {n : ℕ} (hn3 : n % 3 = 0) (hn : 0 < n)
    (H : Exponents n) (h : Fin n)
    (ho : ∀ i j, i ≠ h → j ≠ h → i ≠ j → rowGram H i j = 0) :
    ∃ H' : Exponents n, rowGram H' = (n : Eisenstein) • 1 := by
  classical
  let j₀ : Fin n := ⟨0, hn⟩
  let u := (univ.erase h : Finset (Fin n))
  let M : Matrix u (Fin n) Eisenstein := (matrix H).submatrix Subtype.val id
  let X := M.map toComplex
  let W : Matrix (Fin n) (Fin n) Eisenstein := (n : Eisenstein) • 1 - Mᴴ * M
  let Z := W.map toComplex
  have hc : u.card = n - 1 := by simp [u, card_erase_of_mem (mem_univ h)]
  have hcast : toComplex (n : Eisenstein) = (n : ℂ) := map_natCast toComplex n
  have hXX : X * Xᴴ = (n : ℂ) • 1 := by
    apply Matrix.ext
    intro i j
    have he : (X * Xᴴ) i j = toComplex (rowGram H i.val j.val) := by
      change (complexMatrix H * (complexMatrix H)ᴴ) i.val j.val = _
      rw [← complexGram]
      rfl
    rw [he]
    by_cases hij : i = j
    · subst j
      simp [hcast]
    · have he' : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      simp [Matrix.one_apply_ne hij, ho i.val j.val (mem_erase.mp i.2).1 (mem_erase.mp j.2).1 he']
  have hZ : Z = (n : ℂ) • 1 - Xᴴ * X := by
    have hstar : (Mᴴ).map toComplex = Xᴴ := Matrix.ext fun i j => toComplex_star _
    have hmap : (Mᴴ * M).map toComplex = (Mᴴ).map toComplex * X := Matrix.map_mul (f := toComplex)
    unfold Z W
    rw [Matrix.map_sub, hmap, hstar]
    congr 1
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [hcast]
    · simp [Matrix.one_apply_ne hij]
    · exact fun a b => map_sub toComplex a b
  have hXZ : X * Z = 0 := by
    rw [hZ, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hXX,
      Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hrX : n - 1 ≤ X.rank := by
    have hr := Matrix.rank_mul_le_left X Xᴴ
    rw [hXX, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')),
      Matrix.rank_one, Fintype.card_coe, hc] at hr
    exact hr
  have hrZ := Matrix.rank_add_rank_le_card_of_mul_eq_zero hXZ
  simp only [Fintype.card_fin] at hrZ
  have hr : Z.rank ≤ 1 := by omega
  have hWdiag (i : Fin n) : W i i = 1 := by
    have hone (k : u) : star (M k i) * M k i = 1 := by
      change star (root (H k.val i)) * root (H k.val i) = 1
      rw [star_root, ← root_mul, neg_add_cancel, root_zero]
    simp [W, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hone, hc]
    have hn' : (n : ℤ) - (n - 1 : ℕ) = 1 := by omega
    exact_mod_cast hn'
  have hWstar (i j : Fin n) : W j i = star (W i j) := by
    have ht : Wᴴ = W := by
      simp [W, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul]
    exact (congr_fun (congr_fun ht j) i).symm
  have hWprod (i j : Fin n) : W i j = W i j₀ * W j₀ j := by
    let N := Z.submatrix (![j₀,i] : Fin 2 → Fin n) (![j₀,j] : Fin 2 → Fin n)
    have hr' : N.rank ≤ 1 :=
      (Matrix.rank_submatrix_le Z (![j₀,i] : Fin 2 → Fin n) (![j₀,j] : Fin 2 → Fin n)).trans hr
    have hdet : N.det = 0 := by
      by_contra! h
      have hh := Matrix.rank_of_det_ne_zero h
      change N.rank ≤ 1 at hr'
      rw [hh, Fintype.card_fin] at hr'
      omega
    have hm : N = !![Z j₀ j₀, Z j₀ j; Z i j₀, Z i j] := by
      apply Matrix.ext
      intro a b
      fin_cases a <;> fin_cases b <;> rfl
    rw [hm, Matrix.det_fin_two_of] at hdet
    change toComplex (W j₀ j₀) * toComplex (W i j) - toComplex (W j₀ j) * toComplex (W i j₀) = 0 at hdet
    rw [hWdiag, map_one, one_mul, mul_comm (toComplex (W j₀ j)), ← map_mul, ← map_sub] at hdet
    apply sub_eq_zero.mp
    by_contra! hz
    exact toComplex_ne_zero hz hdet
  have hnorm (j : Fin n) : (W j₀ j).norm = 1 := by
    have he := (hWprod j j).symm.trans (hWdiag j)
    rw [hWstar j₀ j, mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at he
    exact congrArg QuadraticAlgebra.re he
  have hcs (j : Fin n) : coordinateSum (W j₀ j) = 1 := by
    by_cases hj : j = j₀
    · rw [hj, hWdiag]
      decide
    · have hW : W j₀ j = -(∑ k : u, root (-H k.val j₀ + H k.val j)) := by
        simp [W, Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hj), Matrix.mul_apply, M,
          Matrix.conjTranspose_apply, matrix, star_root, ← root_mul]
      rw [hW, map_neg, map_sum]
      simp [coordinateSum_root, hc]
      have hmod : (((n - 1 : ℕ) : Phase)) = -1 := by
        have hx : ((n : ℕ) : Phase) = 0 := by
          rw [← ZMod.natCast_mod n 3, hn3, Nat.cast_zero]
        have he : n - 1 + 1 = n := by omega
        rw [← he, Nat.cast_add, Nat.cast_one] at hx
        exact eq_neg_of_add_eq_zero_left hx
      rw [hmod, neg_neg]
  choose e he using fun j => root_of_norm_and_coordinateSum (W j₀ j) (hnorm j) (hcs j)
  let H' : Exponents n := fun i j => if i = h then e j else H i j
  have hfinal : columnGram H' = (n : Eisenstein) • 1 := by
    apply Matrix.ext
    intro i j
    have hM : (Mᴴ * M) i j = ∑ k ∈ u, star (root (H k i)) * root (H k j) := by
      rw [Matrix.mul_apply]
      exact sum_coe_sort u (fun k => star (root (H k i)) * root (H k j))
    have hcol : columnGram H' i j = (Mᴴ * M) i j + star (root (e i)) * root (e j) := by
      rw [columnGram, Matrix.mul_apply, ← sum_erase_add (s := univ) _ (mem_univ h), hM]
      rw [show (matrix H')ᴴ i h * matrix H' h j = star (root (e i)) * root (e j) by
        simp [H', Matrix.conjTranspose_apply, matrix]]
      congr 1
      exact sum_congr rfl fun k hk => by
        have hh := (mem_erase.mp hk).1
        simp [H', hh, Matrix.conjTranspose_apply, matrix]
    rw [hcol, he, he, ← hWstar, ← hWprod]
    change (Mᴴ * M) i j + (((n : Eisenstein) • (1 : Matrix (Fin n) (Fin n) Eisenstein)) i j - (Mᴴ * M) i j) = _
    ring
  exact ⟨adjointExponents H', by rw [rowGram_adjointExponents, hfinal]⟩

/-- The Fourier matrix on three phases is a Butson matrix. -/
theorem exists_bh3 : ∃ H : Exponents 3, rowGram H = (3 : Eisenstein) • 1 := by
  let H : Exponents 3 := ![![0,0,0], ![0,1,2], ![0,2,1]]
  refine ⟨H, Matrix.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- An explicit Butson matrix of order six. -/
theorem exists_bh6 : ∃ H : Exponents 6, rowGram H = (6 : Eisenstein) • 1 := by
  let H : Exponents 6 := ![![0,0,0,0,0,0], ![0,0,1,1,2,2], ![0,1,0,2,2,1],
    ![0,1,2,0,1,2], ![0,2,2,1,0,1], ![0,2,1,2,1,0]]
  refine ⟨H, Matrix.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem sum_on_set_and_hub {n : ℕ} (u : Finset (Fin n)) (h : Fin n)
    (hh : h ∉ u) (p : Fin n → ℂ) (hz : ∀ i, i ∉ u → i ≠ h → p i = 0) :
    (∑ i, p i) = (∑ i : u, p i) + p h := by
  rw [sum_coe_sort, add_comm, ← sum_insert hh]
  apply (sum_subset (subset_univ _) _).symm
  intro i _ hi
  exact hz i (fun hu => hi (mem_insert_of_mem hu)) (fun he => hi (he ▸ mem_insert_self _ _))

private theorem rank_add_le {r c : Type*} [Fintype r] [Fintype c] (A B : Matrix r c ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add, Matrix.rank, Matrix.rank]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The rank bound of the manuscript's isolate lemma, expressed using the
unscaled defect of a union of majority support components. -/
private theorem hub_isolates_frame_bound_general {n : ℕ} (hn : 0 < n) (H : Exponents n) (u r : Finset (Fin n))
    {h h' i₀ : Fin n} (hh : h ∉ u) (hh' : h' ∉ r) (hr : r.Nonempty)
    (hu : ∀ i ∈ u, ∀ k, k ∉ u → k ≠ h → rowGram H i k = 0)
    (hrow : ∀ k, k ≠ i₀ → k ≠ h → rowGram H i₀ k = 0)
    (hcol : ∀ j ∈ r, ∀ k, k ≠ j → k ≠ h' → columnGram H k j = 0) :
    let T := ((rowGram H).map toComplex).submatrix (fun i : u => i.val) (fun j : u => j.val) - (n : ℂ) • 1
    (u.card+1) * r.card ≤ n * (u.card - T.rank + 1) := by
  classical
  dsimp only
  let X := complexMatrix H
  let D := (X * Xᴴ) - (n : ℂ) • 1
  let L := (Xᴴ * X) - (n : ℂ) • 1
  let T := D.submatrix (fun i : u => i.val) (fun j : u => j.val)
  have hT : T = ((rowGram H).map toComplex).submatrix (fun i : u => i.val) (fun j : u => j.val) - (n : ℂ) • 1 := by
    change (X * Xᴴ - (n : ℂ) • 1).submatrix (Subtype.val : u → Fin n) Subtype.val = _
    rw [Matrix.submatrix_sub, ← show (rowGram H).map toComplex = X * Xᴴ from complexGram H]
    change ((rowGram H).map toComplex).submatrix (Subtype.val : u → Fin n) Subtype.val -
      (n : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix (Subtype.val : u → Fin n) Subtype.val) = _
    rw [Matrix.submatrix_one _ Subtype.val_injective]
  rw [← hT]
  have hcast : toComplex (n : Eisenstein) = (n : ℂ) := map_natCast toComplex n
  have hd (i : Fin n) : D i i = 0 := by
    change ((X * Xᴴ) - (n : ℂ) • 1) i i = 0
    rw [← show (rowGram H).map toComplex = X * Xᴴ from complexGram H]
    simp [Matrix.sub_apply, rowGram_diag, hcast]
  have hl (j : Fin n) : L j j = 0 := by
    change ((Xᴴ * X) - (n : ℂ) • 1) j j = 0
    rw [← show (columnGram H).map toComplex = Xᴴ * X from complexColumnGram H]
    simp [Matrix.sub_apply, columnGram_diag, hcast]
  have hd0 (i j : Fin n) (hij : i ≠ j) (hz : rowGram H i j = 0) : D i j = 0 := by
    change ((X * Xᴴ) - (n : ℂ) • 1) i j = 0
    rw [← show (rowGram H).map toComplex = X * Xᴴ from complexGram H]
    simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hz]
  have hl0 (i j : Fin n) (hij : i ≠ j) (hz : columnGram H i j = 0) : L i j = 0 := by
    change ((Xᴴ * X) - (n : ℂ) • 1) i j = 0
    rw [← show (columnGram H).map toComplex = Xᴴ * X from complexColumnGram H]
    simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hz]
  have hDX : D * X = X * L := by
    simp only [D, L, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hs (i : Fin n) (j : r) : (D * X) i j.val = X i h' * L h' j.val := by
    rw [hDX, Matrix.mul_apply, sum_eq_single h']
    · intro k _ hk
      by_cases hk' : k = j.val
      · subst k
        rw [hl, mul_zero]
      · rw [hl0 _ _ hk' (hcol j.val j.2 k hk' hk), mul_zero]
    · simp
  have hiz (j : r) : (D * X) i₀ j.val = D i₀ h * X h j.val := by
    rw [Matrix.mul_apply, sum_eq_single h]
    · intro k _ hk
      by_cases hk' : k = i₀
      · subst k
        rw [hd, zero_mul]
      · rw [hd0 _ _ (fun he => hk' he.symm) (hrow k hk' hk), zero_mul]
    · simp
  have hf (i j : Fin n) : Complex.normSq (X i j) = 1 := complex_root_normSq (H i j)
  have hne (i j : Fin n) : X i j ≠ 0 := by
    intro he
    have hn := hf i j
    rw [he, map_zero] at hn
    exact zero_ne_one hn
  let a := D i₀ h / X i₀ h'
  have hLj (j : r) : L h' j.val = a * X h j.val := by
    have he := (hs i₀ j).symm.trans (hiz j)
    dsimp [a]
    field_simp [hne i₀ h']
    linear_combination he
  let Y : Matrix (Fin n) r ℂ := X.submatrix id Subtype.val
  let YU : Matrix u r ℂ := Y.submatrix Subtype.val id
  have hY : Yᴴ * Y = (n : ℂ) • 1 := by
    apply Matrix.ext
    intro i j
    change (Xᴴ * X) i.val j.val = _
    rw [← show (columnGram H).map toComplex = Xᴴ * X from complexColumnGram H]
    by_cases hEq : i = j
    · subst j
      simp [columnGram_diag, hcast]
    · have hne' : i.val ≠ j.val := fun hEq' => hEq (Subtype.ext hEq')
      rw [Matrix.map_apply, hcol j.val j.2 i.val hne' (fun he => hh' (he ▸ i.2)), map_zero]
      simp [Matrix.one_apply_ne hEq]
  let w : u → ℂ := fun i => X i.val h' * a - D i.val h
  let b : r → ℂ := fun j => X h j.val
  have hTY : T * YU = Matrix.vecMulVec w b := by
    apply Matrix.ext
    intro i j
    have he := hs i.val j
    rw [hLj, Matrix.mul_apply, sum_on_set_and_hub u h hh _ (fun k hk hh' =>
      by rw [hd0 _ _ (fun eq : i.val = k => hk (eq ▸ i.2)) (hu i.val i.2 k hk hh'), zero_mul])] at he
    change (T * YU) i j + D i.val h * b j = X i.val h' * (a * b j) at he
    rw [Matrix.vecMulVec_apply]
    dsimp [w]
    linear_combination he
  obtain ⟨j₀, hj₀⟩ := hr
  let j : r := ⟨j₀,hj₀⟩
  let c : u → ℂ := fun i => YU i j / b j
  have hTc : T *ᵥ c = w := by
    funext i
    have hc := congr_fun (congr_fun hTY i) j
    change (∑ k, T i k * YU k j) = w i * b j at hc
    change (∑ k, T i k * (YU k j / b j)) = w i
    calc
      _ = (∑ k, T i k * YU k j) / b j := by
        rw [sum_div]
        exact sum_congr rfl fun k _ => (mul_div_assoc _ _ _).symm
      _ = _ := by rw [hc, mul_div_cancel_right₀ _ (hne h j₀)]
  let V := YU - Matrix.vecMulVec c b
  have hV : T * V = 0 := by
    rw [Matrix.mul_sub, hTY, Matrix.mul_vecMulVec, hTc, sub_self]
  have hdim : T.rank + V.rank ≤ u.card := by
    simpa only [Fintype.card_coe] using Matrix.rank_add_rank_le_card_of_mul_eq_zero hV
  let f : u ⊕ Unit ↪ Fin n := ⟨Sum.elim Subtype.val (fun _ => h), by
    rintro (i | _) (j | _) hij
    · exact congrArg Sum.inl (Subtype.ext hij)
    · change i.val = h at hij
      exact (hh (hij ▸ i.2)).elim
    · change h = j.val at hij
      exact (hh (hij.symm ▸ j.2)).elim
    · rfl⟩
  let Z := Y.submatrix f id
  let E : Matrix (u ⊕ Unit) u ℂ := fun k i => Sum.elim
    (fun j => (1 : Matrix u u ℂ) j i) (fun _ => 0) k
  let d : u ⊕ Unit → ℂ := Sum.elim c (fun _ => 1)
  have hZ : Z = E * V + Matrix.vecMulVec d b := by
    apply Matrix.ext
    rintro (i | i) j
    · change YU i j = ((1 : Matrix u u ℂ) * V) i j + c i * b j
      simp [V, Matrix.sub_apply, Matrix.vecMulVec_apply]
    · change b j = (∑ k : u, 0 * V k j) + 1 * b j
      simp
  have hZrank : Z.rank ≤ V.rank + 1 := by
    rw [hZ]
    exact (rank_add_le _ _).trans (Nat.add_le_add
      (Matrix.rank_mul_le_right _ _) (Matrix.rank_vecMulVec_le _ _))
  have hbound := flat_frame_rank_bound Y (a := (n : ℝ)) (by exact_mod_cast hn) hY (fun i j => hf i j.val) f
  have hn : (u.card+1) * r.card ≤ n * Z.rank := by
    have hreal : (u.card+1 : ℝ) * (r.card : ℝ) ≤ n * (Z.rank : ℝ) := by
      simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit, Nat.cast_add, Nat.cast_one] using hbound
    exact_mod_cast hreal
  exact hn.trans (Nat.mul_le_mul_left _ (by omega))

private def gapNeighbours {n : ℕ} (H : Exponents n) (i : Fin n) : Finset (Fin n) :=
  (univ.erase i).filter fun j => rowGram H i j ≠ 0

private theorem mem_gapNeighbours {n : ℕ} {H : Exponents n} {i j : Fin n} :
    j ∈ gapNeighbours H i ↔ j ≠ i ∧ rowGram H i j ≠ 0 := by
  simp [gapNeighbours]

private def gapActiveRows {n : ℕ} (H : Exponents n) : Finset (Fin n) :=
  univ.filter fun i => 0 < (gapNeighbours H i).card

private theorem gap_column_isolate_zero {n : ℕ} (H : Exponents n) {l u : Fin n} (hu : u ≠ l)
    (hiso : gapNeighbours (adjointExponents H) l = ∅) : columnGram H u l = 0 := by
  have he : rowGram (adjointExponents H) l u = 0 := by
    by_contra hh
    have hm := (mem_gapNeighbours (H := adjointExponents H)).mpr ⟨hu, hh⟩
    rw [hiso] at hm
    exact (notMem_empty _) hm
  have hh := congrArg star he
  rw [rowGram_star_apply (adjointExponents H), star_zero, rowGram_adjointExponents] at hh
  exact hh

private theorem gap_neighbour_sum_zero {n : ℕ} (H : Exponents n) (i l : Fin n)
    (hiso : gapNeighbours (adjointExponents H) l = ∅) :
    ∑ u ∈ gapNeighbours H i, rowGram H i u * root (H u l) = 0 := by
  have he : (∑ u, rowGram H i u * root (H u l)) = ∑ u, root (H i u) * columnGram H u l :=
    congr_fun (congr_fun (gram_intertwines H) i) l
  have hr : (∑ u, root (H i u) * columnGram H u l) = (n : Eisenstein) * root (H i l) := by
    rw [sum_eq_single l]
    · rw [columnGram_diag, mul_comm]
    · exact fun u _ hu => by rw [gap_column_isolate_zero H hu hiso, mul_zero]
    · simp
  rw [hr, ← sum_erase_add (s := univ) (fun u => rowGram H i u * root (H u l)) (mem_univ i),
    rowGram_diag] at he
  have hzero : (∑ u ∈ univ.erase i, rowGram H i u * root (H u l)) = 0 :=
    add_right_cancel (he.trans (zero_add _).symm)
  rw [gapNeighbours, sum_filter]
  refine (sum_congr rfl (fun u _ => ?_)).trans hzero
  by_cases hu : rowGram H i u = 0 <;> simp [hu]

private theorem rank_lt_card_of_row_relation {d r : Type*} [Fintype d] [Fintype r]
    (Z : Matrix d r ℂ) {x : d → ℂ} (hx : x ≠ 0) (hker : Zᵀ *ᵥ x = 0) :
    Z.rank < Fintype.card d := by
  classical
  let A := Zᵀ.mulVecLin
  have hmem : x ∈ LinearMap.ker A := hker
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker A) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hmem⟩, fun h => hx (congrArg Subtype.val h)⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker A
  have hrank : Module.finrank ℂ (LinearMap.range A) = Z.rank := Matrix.rank_transpose Z
  rw [hrank, Module.finrank_fintype_fun_eq_card] at hdim
  omega

private theorem isolate_of_not_active {n : ℕ} (H : Exponents n) {i : Fin n}
    (hi : i ∉ gapActiveRows H) : gapNeighbours H i = ∅ := by
  apply card_eq_zero.mp
  by_contra hh
  apply hi
  exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hh⟩

/-- On the coordinates adjacent to one row, the opposite isolated columns
have a nontrivial row relation. The frame inequality bounds their number. -/
private theorem degree_mul_opposite_active_ge_order_general {n : ℕ} (hn : 0 < n) (H : Exponents n) (i : Fin n)
    (hi : i ∈ gapActiveRows H) :
    n ≤ (gapNeighbours H i).card * (gapActiveRows (adjointExponents H)).card := by
  let s := (gapActiveRows (adjointExponents H))ᶜ
  let t := gapNeighbours H i
  let Y : Matrix (Fin n) s ℂ := (complexMatrix H).submatrix id Subtype.val
  let f : t ↪ Fin n := Function.Embedding.subtype _
  let Z := Y.submatrix f id
  have hYY : Yᴴ * Y = (n : ℂ) • 1 := by
    apply Matrix.ext
    intro j k
    have hsub : (Yᴴ * Y) j k = toComplex (columnGram H j.val k.val) := by
      change ((complexMatrix H)ᴴ * complexMatrix H) j.val k.val = _
      rw [← complexColumnGram]
      rfl
    rw [hsub]
    by_cases he : j = k
    · subst k
      rw [columnGram_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact map_natCast toComplex n
    · have hk : gapNeighbours (adjointExponents H) k.val = ∅ := isolate_of_not_active _ (mem_compl.mp k.2)
      have hjk : j.val ≠ k.val := fun h => he (Subtype.ext h)
      rw [gap_column_isolate_zero H hjk hk, map_zero, Matrix.smul_apply, Matrix.one_apply_ne he, smul_zero]
  have hflat (j k) : Complex.normSq (Y j k) = 1 := complex_root_normSq (H j k.val)
  let x : t → ℂ := fun j => toComplex (rowGram H i j.val)
  have hx : x ≠ 0 := by
    obtain ⟨j, hj⟩ := card_pos.mp (mem_filter.mp hi).2
    intro hz
    exact toComplex_ne_zero (mem_gapNeighbours.mp hj).2 (congr_fun hz ⟨j,hj⟩)
  have hk : Zᵀ *ᵥ x = 0 := by
    funext l
    have hs := gap_neighbour_sum_zero H i l.val
      (isolate_of_not_active _ (mem_compl.mp l.2))
    have h := congrArg toComplex hs
    simp only [map_sum, map_mul, map_zero] at h
    rw [← Finset.sum_coe_sort] at h
    change (∑ j : t, toComplex (root (H j.val l.val)) * toComplex (rowGram H i j.val)) = 0
    simpa only [mul_comm] using h
  have hframe := flat_frame_rank_bound Y (a := (n : ℝ)) (by exact_mod_cast hn) hYY hflat f
  have hrank : Z.rank < t.card := by simpa only [Fintype.card_coe] using rank_lt_card_of_row_relation Z hx hk
  simp only [Fintype.card_coe] at hframe
  have hLn : t.card * s.card ≤ n * Z.rank := by exact_mod_cast hframe
  have hc : s.card = n - (gapActiveRows (adjointExponents H)).card := by simp [s, card_compl]
  have he : s.card + (gapActiveRows (adjointExponents H)).card = n := by
    have hh : (gapActiveRows (adjointExponents H)).card ≤ n := by
      simpa using card_le_univ (s := gapActiveRows (adjointExponents H))
    omega
  have ht : t.card * s.card + t.card * (gapActiveRows (adjointExponents H)).card = n * t.card := by
    rw [← Nat.mul_add, he, Nat.mul_comm t.card n]
  have hh := Nat.mul_le_mul_left n (show Z.rank + 1 ≤ t.card by omega)
  rw [Nat.mul_add, Nat.mul_one] at hh
  change n ≤ t.card * (gapActiveRows (adjointExponents H)).card
  omega

private def MinorityHub {n : ℕ} (H : Exponents n) (h : Fin n) (c : Phase) : Prop :=
  rowColour H h ≠ c ∧ ∀ i, i ≠ h → rowColour H i = c

private theorem pure_or_minority_of_low_energy {n : ℕ} (H : Exponents n)
    (hn3 : n % 3 = 0) (hn9 : 9 ≤ n) (hE : 2 * energy H < 9 * (n : ℤ)) :
    PureRows H ∨ ∃ h c, MinorityHub H h c := by
  classical
  let C := colourFibre H
  have hsum : ∑ c : Phase, (C c).card = n := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
      (t := (univ : Finset Phase)) (f := rowColour H) (fun _ _ => mem_univ _)
    simpa [C, colourFibre] using h.symm
  have hsome : ∃ c, 2 ≤ (C c).card := by
    by_contra! hn
    have hh := sum_le_sum (s := (univ : Finset Phase)) (fun c _ => show (C c).card ≤ 1 from by
      have := hn c
      omega)
    rw [hsum] at hh
    have hc : Fintype.card Phase = 3 := rfl
    simp [hc] at hh
    omega
  obtain ⟨c,hc⟩ := hsome
  have hlt : n - 1 ≤ (C c).card := by
    by_contra! hb
    have ht := energy_colour_cut H hn3 c
    change 3 * ((C c).card : ℤ) * ((n : ℤ) - (C c).card) ≤ energy H at ht
    have hm : 0 ≤ ((C c).card - 2 : ℤ) * ((n : ℤ) - 2 - (C c).card) :=
      mul_nonneg (by omega) (by omega)
    have hn9' : (9 : ℤ) ≤ n := by exact_mod_cast hn9
    nlinarith [hE]
  have hhi : (C c).card ≤ n := by simpa using card_le_univ (s := C c)
  have hh : (C c).card = n - 1 ∨ (C c).card = n := by omega
  rcases hh with hh | hh
  · have hcompl : ((C c)ᶜ : Finset (Fin n)).card = 1 := by rw [card_compl, hh, Fintype.card_fin]; omega
    obtain ⟨i,hi⟩ := card_eq_one.mp hcompl
    refine Or.inr ⟨i,c,?_,?_⟩
    · intro he
      have hm : i ∈ (C c)ᶜ := by simp [hi]
      exact (mem_compl.mp hm) (mem_filter.mpr ⟨mem_univ _, he⟩)
    · intro j hj
      have hm : j ∉ (C c)ᶜ := by simp [hi, hj]
      have hmj : j ∈ colourFibre H c := by simpa [C] using hm
      exact (mem_filter.mp hmj).2
  · have hU : C c = univ := eq_univ_of_card (C c) (by simpa using hh)
    have he (i : Fin n) : rowColour H i = c := by
      have hi : i ∈ colourFibre H c := by
        change i ∈ C c
        rw [hU]
        exact mem_univ _
      exact (mem_filter.mp hi).2
    exact Or.inl (fun i j => (he i).trans (he j).symm)

private def gapMajorityPairs {n : ℕ} (h : Fin n) : Finset (Fin n × Fin n) :=
  ((univ.erase h).product (univ.erase h)).filter fun p => p.1 ≠ p.2

private theorem mem_gapMajorityPairs {n : ℕ} {h i j : Fin n} : (i,j) ∈ gapMajorityPairs h ↔ i ≠ h ∧ j ≠ h ∧ i ≠ j := by
  simp [gapMajorityPairs, and_assoc]

private theorem gap_majority_energy_eq {n : ℕ} (H : Exponents n) (h : Fin n) :
    ∑ p ∈ gapMajorityPairs h, (rowGram H p.1 p.2).norm = 2 * (energy H - rowEnergy H h) := by
  let s := (univ.erase h : Finset (Fin n))
  let g (i j : Fin n) := (rowGram H i j).norm
  let a (i : Fin n) := ∑ j ∈ s.filter (fun j => i ≠ j), g i j
  have hs : (∑ p ∈ gapMajorityPairs h, g p.1 p.2) = ∑ i ∈ s, a i := by
    simp only [gapMajorityPairs, sum_filter, a, s]
    exact sum_product _ _ (fun p => if p.1 ≠ p.2 then g p.1 p.2 else 0)
  have ha (i : Fin n) (hi : i ∈ s) : rowEnergy H i = a i + g i h := by
    have hh : h ∈ (univ.erase i : Finset (Fin n)) :=
      mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, mem_univ _⟩
    have hset : s.filter (fun j => i ≠ j) = (univ.erase i).erase h := by
      ext j
      simp only [s, mem_filter, mem_erase, mem_univ, and_true]
      tauto
    exact (sum_erase_add (univ.erase i) (g i) hh).symm.trans (by simp only [a, hset])
  have ht : (∑ i ∈ s, rowEnergy H i) + rowEnergy H h = 2 * energy H := by
    rw [show s = univ.erase h by rfl, sum_erase_add _ _ (mem_univ _), sum_rowEnergy_eq_twiceEnergy,
      twiceEnergy_eq_two_mul]
  have hsym (i : Fin n) : g i h = g h i := by
    have he := congrArg QuadraticAlgebra.norm (rowGram_star_apply H i h)
    simpa only [QuadraticAlgebra.norm_star] using he
  rw [sum_congr rfl ha, sum_add_distrib] at ht
  simp_rw [hsym] at ht
  change (∑ i ∈ s, a i) + rowEnergy H h + rowEnergy H h = _ at ht
  rw [hs]
  omega

private theorem gap_norm_ge_nine {n : ℕ} (H : Exponents n) (hn3 : n % 3 = 0)
    (i j : Fin n) (hc : rowColour H i = rowColour H j) (h : rowGram H i j ≠ 0) :
    9 ≤ (rowGram H i j).norm := by
  have hm := (gram_colour_arithmetic H hn3 i j).2
  rw [if_pos hc] at hm
  have hp := norm_nonneg (rowGram H i j)
  have hn := mt norm_eq_zero.mp h
  omega

private theorem gap_rowEnergy_ge_degree {n : ℕ} (H : Exponents n) (hn3 : n % 3 = 0)
    (hp : PureRows H) (i : Fin n) : 9 * ((gapNeighbours H i).card : ℤ) ≤ rowEnergy H i := by
  calc
    _ = ∑ _j ∈ gapNeighbours H i, (9 : ℤ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ gapNeighbours H i, (rowGram H i j).norm :=
      sum_le_sum fun j hj => gap_norm_ge_nine H hn3 i j (hp i j) (mem_gapNeighbours.mp hj).2
    _ ≤ rowEnergy H i := sum_le_sum_of_subset_of_nonneg
      (fun _ hj => (mem_filter.mp hj).1) (fun _ _ _ => norm_nonneg _)

private theorem gap_exists_edge {n : ℕ} (H : Exponents n)
    (hno : rowGram H ≠ (n : Eisenstein) • 1) :
    ∃ i j : Fin n, j ≠ i ∧ rowGram H i j ≠ 0 := by
  by_contra! hh
  apply hno
  apply Matrix.ext
  intro i j
  by_cases hij : j = i
  · subst j
    simp
  · simp [hh i j hij, Matrix.one_apply_ne (Ne.symm hij)]

private theorem gap_pure_of_active_le {n : ℕ} (H : Exponents n) (hn : 0 < n)
    (hn3 : n % 3 = 0) (hno : rowGram H ≠ (n : Eisenstein) • 1) (hp : PureRows H)
    (hcard : (gapActiveRows (adjointExponents H)).card ≤ (gapActiveRows H).card) :
    9 * (n : ℤ) ≤ 2 * energy H := by
  let s := gapActiveRows H
  let v : ℤ := s.card
  let w : ℤ := (gapActiveRows (adjointExponents H)).card
  let d : Fin n → ℤ := fun i => (gapNeighbours H i).card
  have hv : 0 < v := by
    obtain ⟨i,j,hn,hh⟩ := gap_exists_edge H hno
    have h : i ∈ s := mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨j, mem_gapNeighbours.mpr ⟨hn,hh⟩⟩⟩
    dsimp only [v]
    exact_mod_cast (card_pos.mpr ⟨i,h⟩ : 0 < s.card)
  have hle : w ≤ v := by dsimp only [w, v, s]; exact_mod_cast hcard
  have hl (i) (hi : i ∈ s) : (n : ℤ) ≤ d i * v := by
    have hh : (n : ℤ) ≤ d i * w := by
      dsimp [d, w]
      exact_mod_cast degree_mul_opposite_active_ge_order_general hn H i hi
    exact hh.trans (mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg _))
  have hleft := sum_le_sum hl
  rw [← sum_mul, sum_const, nsmul_eq_mul] at hleft
  change v * (n : ℤ) ≤ (∑ i ∈ s, d i) * v at hleft
  rw [mul_comm v] at hleft
  have hd : (n : ℤ) ≤ ∑ i ∈ s, d i := le_of_mul_le_mul_right hleft hv
  have hb : 9 * (∑ i ∈ s, d i) ≤ 2 * energy H := by
    calc
      _ = ∑ i ∈ s, 9 * d i := mul_sum _ _ _
      _ ≤ ∑ i ∈ s, rowEnergy H i := sum_le_sum (fun i _ => gap_rowEnergy_ge_degree H hn3 hp i)
      _ ≤ ∑ i, rowEnergy H i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sum_nonneg (fun _ _ => norm_nonneg _))
      _ = _ := by rw [sum_rowEnergy_eq_twiceEnergy, twiceEnergy_eq_two_mul]
  exact (Int.mul_le_mul_of_nonneg_left hd (by decide)).trans hb

private theorem gap_adjoint_involutive {n : ℕ} (H : Exponents n) :
    adjointExponents (adjointExponents H) = H := by
  funext i j
  exact neg_neg _

private theorem gap_pure_both {n : ℕ} (H : Exponents n) (hn : 0 < n) (hn3 : n % 3 = 0)
    (hno : ∀ K : Exponents n, rowGram K ≠ (n : Eisenstein) • 1)
    (hp : PureRows H) (hp' : PureRows (adjointExponents H)) : 9 * (n : ℤ) ≤ 2 * energy H := by
  rcases le_total (gapActiveRows (adjointExponents H)).card (gapActiveRows H).card with h | h
  · exact gap_pure_of_active_le H hn hn3 (hno H) hp h
  · have h' := gap_pure_of_active_le (adjointExponents H) hn hn3 (hno _) hp'
      (by simpa only [gap_adjoint_involutive] using h)
    rwa [energy_adjoint] at h'

private theorem gap_pure_residue {n : ℕ} (H : Exponents n) (hn3 : n % 3 = 0)
    (h : PureRows H) : energy H % 9 = 0 := by
  apply Int.dvd_iff_emod_eq_zero.mp
  unfold energy
  exact dvd_sum (fun i _ => dvd_sum (fun j _ => Int.dvd_iff_emod_eq_zero.mpr
    (by simpa [h i j] using (gram_colour_arithmetic H hn3 i j).2)))

private theorem gap_minority_residue {n : ℕ} (H : Exponents n) (hn3 : n % 3 = 0)
    {h : Fin n} {c : Phase} (hm : MinorityHub H h c) : energy H % 9 = 6 := by
  have he (i j : Fin n) :
      ((rowGram H i j).norm : ZMod 9) =
        if rowColour H i = rowColour H j then 0 else 3 := by
    have hc : ((rowGram H i j).norm % 9 : ℤ) = _ :=
      (gram_colour_arithmetic H hn3 i j).2
    rw [← ZMod.intCast_mod _ 9]
    change (((rowGram H i j).norm % 9 : ℤ) : ZMod 9) = _
    rw [hc]
    split <;> rfl
  have hmj (j : Fin n) (hj : j ≠ h) :
      ((rowGram H h j).norm : ZMod 9) = 3 := by
    rw [he, hm.2 j hj, if_neg hm.1]
  have hr : (rowEnergy H h : ZMod 9) = (n - 1 : ℕ) * 3 := by
    simp only [rowEnergy, Int.cast_sum]
    rw [sum_congr rfl (fun j hj => hmj j (mem_erase.mp hj).1), sum_const,
      nsmul_eq_mul, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin]
  have hi (i : Fin n) (hi : i ∈ univ.erase h) : (rowEnergy H i : ZMod 9) = 3 := by
    have hne := (mem_erase.mp hi).1
    have hmem : h ∈ (univ.erase i : Finset (Fin n)) := by simp [hne.symm]
    simp only [rowEnergy, Int.cast_sum]
    rw [← sum_erase_add _ _ hmem]
    rw [show (∑ j ∈ (univ.erase i).erase h, ((rowGram H i j).norm : ZMod 9)) = 0 by
      apply sum_eq_zero
      intro j hj
      rw [he, hm.2 i hne, hm.2 j (mem_erase.mp hj).1, if_pos rfl]]
    rw [zero_add, he, hm.2 i hne, if_neg hm.1.symm]
  have hh := congrArg (fun x : ℤ => (x : ZMod 9)) (sum_rowEnergy_eq_twiceEnergy H)
  simp only [twiceEnergy_eq_two_mul, Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hh
  rw [← sum_erase_add _ _ (mem_univ h), hr, sum_congr rfl hi, sum_const,
    nsmul_eq_mul, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin] at hh
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun hz => Fin.elim0 (hz ▸ h)
  have hk : (n - 1 : ℕ) = 3 * (n / 3 - 1) + 2 := by omega
  rw [hk] at hh
  push_cast at hh
  have hh' : (3 : ZMod 9) = (2 * energy H : ℤ) := by
    rw [Int.cast_mul, Int.cast_ofNat, ← hh]
    symm
    calc
      _ = 18 * ((n / 3 - 1 : ℕ) : ZMod 9) + 12 := by ring
      _ = 3 := by
        rw [show (18 : ZMod 9) = 0 by decide, zero_mul, zero_add]
        decide
  have hh'' := (ZMod.intCast_eq_intCast_iff' 3 (2 * energy H) 9).mp hh'
  omega

private theorem graph_component_size_bound {V : Type} [Fintype V] (G : SimpleGraph V) :
    2 * Fintype.card V ≤ Nat.card {p : V × V // G.Adj p.1 p.2} +
      2 * Nat.card G.ConnectedComponent := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let E : Finset (V × V) := univ.filter fun p => G.Adj p.1 p.2
  let f := G.connectedComponentMk
  have hv : ∑ c : G.ConnectedComponent, Fintype.card c = Fintype.card V := by
    let e : (Σ c : G.ConnectedComponent, c) ≃ V :=
      (Equiv.sigmaCongrRight fun c => Equiv.subtypeEquivRight (SimpleGraph.ConnectedComponent.mem_supp_iff c)).trans
        (Equiv.sigmaFiberEquiv f)
    simpa only [Fintype.card_sigma] using Fintype.card_congr e
  have he (c : G.ConnectedComponent) :
      2 * Fintype.card c ≤ (E.filter fun p => f p.1 = c).card + 2 := by
    have hconn := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hconn
    have hd := c.toSimpleGraph.two_mul_card_edgeFinset
    have hmap : (univ.filter fun p : c × c => c.toSimpleGraph.Adj p.1 p.2).card ≤
        (E.filter fun p => f p.1 = c).card := by
      apply card_le_card_of_injOn (fun p : c × c => (p.1.val,p.2.val))
      · intro p hp
        have hval := (mem_filter.mp hp).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hval⟩, (c.mem_supp_iff _).mp p.1.2⟩
      · intro a _ b _ h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    exact le_trans (Nat.mul_le_mul_left 2 hconn) (by rw [Nat.mul_add, hd]; exact Nat.add_le_add_right hmap _)
  have hh := sum_le_sum (fun c (_ : c ∈ (univ : Finset G.ConnectedComponent)) => he c)
  rw [← mul_sum, hv, sum_add_distrib, sum_const, nsmul_eq_mul] at hh
  have hs : (∑ c : G.ConnectedComponent, (E.filter fun p => f p.1 = c).card) = E.card :=
    (card_eq_sum_card_fiberwise (fun (_ : V × V) _ => mem_univ _)).symm
  rw [hs, card_univ] at hh
  have ht : Nat.card {p : V × V // G.Adj p.1 p.2} = E.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [ht, Nat.card_eq_fintype_card, mul_comm 2 (Fintype.card G.ConnectedComponent)]
  exact hh

private theorem graph_component_rank_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (A : Matrix V V ℂ) (hA : ∀ i j, A i j ≠ 0 ↔ G.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j) :
    2 * Nat.card G.ConnectedComponent ≤ A.rank := by
  classical
  let C := G.ConnectedComponent
  let : Fintype C := Fintype.ofFinite _
  have he (c : C) : ∃ i j, G.connectedComponentMk i = c ∧ G.Adj i j := by
    obtain ⟨i, hi⟩ := c.nonempty_supp
    obtain ⟨j, hj⟩ := hG i
    exact ⟨i, j, (c.mem_supp_iff _).mp hi, hj⟩
  choose a b ha hab using he
  let f : C × Bool → V := fun p => if p.2 then b p.1 else a p.1
  have hf (p : C × Bool) : G.connectedComponentMk (f p) = p.1 := by
    have hc := SimpleGraph.ConnectedComponent.sound (hab p.1).reachable
    cases h : p.2 <;> simp [f, h, ha, ← hc]
  have hflip (p : C × Bool) : G.Adj (f p) (f (p.1, !p.2)) := by
    cases h : p.2 <;> simp [f, h, hab, (hab p.1).symm]
  let M := A.submatrix f f
  have hM : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    funext p
    let q : C × Bool := (p.1, !p.2)
    have hprod := congrFun hx q
    change (∑ r, A (f q) (f r) * x r) = 0 at hprod
    rw [sum_eq_single p] at hprod
    · exact (mul_eq_zero.mp hprod).resolve_left ((hA _ _).mpr (hflip p).symm)
    · intro r _ hr
      have hz : A (f q) (f r) = 0 := by
        by_contra hn
        have hr' := (hA _ _).mp hn
        have hc := SimpleGraph.ConnectedComponent.sound hr'.reachable
        rw [hf, hf] at hc
        have hfst : p.1 = r.1 := hc
        have hneq : q.2 ≠ r.2 := by
          intro he
          rw [show q = r from Prod.ext hc he] at hr'
          exact G.loopless.irrefl _ hr'
        have hsnd : p.2 = r.2 := by
          change (!p.2) ≠ r.2 at hneq
          cases hp : p.2 <;> cases hr₂ : r.2 <;> simp_all
        exact hr (Prod.ext hfst hsnd).symm
      rw [hz, zero_mul]
    · simp
  have hr := Matrix.rank_submatrix_le A f f
  have heq : M.rank = Fintype.card (C × Bool) := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hM, Module.finrank_fintype_fun_eq_card]
  change M.rank ≤ A.rank at hr
  rw [heq, Fintype.card_prod, Fintype.card_bool, mul_comm] at hr
  simpa only [Nat.card_eq_fintype_card] using hr

private noncomputable def majorityActive {n : ℕ} (H : Exponents n) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ.erase h).filter fun i => ∃ j, j ≠ h ∧ i ≠ j ∧ rowGram H i j ≠ 0

private theorem mem_majorityActive {n : ℕ} {H : Exponents n} {h i : Fin n} :
    i ∈ majorityActive H h ↔ i ≠ h ∧ ∃ j, j ≠ h ∧ i ≠ j ∧ rowGram H i j ≠ 0 := by
  simp [majorityActive]

private theorem gap_gram_nonzero_symm {n : ℕ} (H : Exponents n) (i j : Fin n) :
    rowGram H i j ≠ 0 ↔ rowGram H j i ≠ 0 := by
  have hs : rowGram H j i = star (rowGram H i j) := (rowGram_star_apply H i j).symm
  rw [hs, star_ne_zero]

private theorem majority_isolate_zero {n : ℕ} (H : Exponents n) (h i j : Fin n)
    (hi : i ∉ majorityActive H h) (hih : i ≠ h) (hjh : j ≠ h) (hij : i ≠ j) :
    rowGram H i j = 0 := by
  by_contra h
  exact hi (mem_majorityActive.mpr ⟨hih, j, hjh, hij, h⟩)

private noncomputable def majorityDefect {n : ℕ} (H : Exponents n) (h : Fin n) :
    Matrix (majorityActive H h) (majorityActive H h) ℂ :=
  ((rowGram H).map toComplex).submatrix Subtype.val Subtype.val - (n : ℂ) • 1

private theorem majority_support_stats {n : ℕ} (H : Exponents n) (h : Fin n) (c : Phase)
    (hn : 0 < n) (hn3 : n % 3 = 0) (hm : MinorityHub H h c)
    (hno : ∀ K : Exponents n, rowGram K ≠ (n : Eisenstein) • 1) :
    ∃ components : ℕ, 1 ≤ components ∧
      2 * components ≤ (majorityDefect H h).rank ∧
      3 * ((n : ℤ) - 1) + 9 * (((majorityActive H h).card - components : ℕ) : ℤ) ≤ energy H := by
  classical
  let u := majorityActive H h
  let G : SimpleGraph u := {
    Adj := fun i j => i ≠ j ∧ rowGram H i.val j.val ≠ 0
    symm := ⟨fun _ _ hij => ⟨hij.1.symm, (gap_gram_nonzero_symm H _ _).mp hij.2⟩⟩
    loopless := ⟨fun _ hij => hij.1 rfl⟩ }
  have hG (i : u) : ∃ j, G.Adj i j := by
    obtain ⟨hih,j,hjh,hij,hnz⟩ := mem_majorityActive.mp i.2
    have hj : j ∈ u := mem_majorityActive.mpr
      ⟨hjh, i.val, hih, hij.symm, (gap_gram_nonzero_symm H _ _).mp hnz⟩
    exact ⟨⟨j,hj⟩, fun he => hij (congrArg Subtype.val he), hnz⟩
  have hA (i j : u) : majorityDefect H h i j ≠ 0 ↔ G.Adj i j := by
    by_cases hij : i = j
    · subst j
      have hc : toComplex (n : Eisenstein) = (n : ℂ) := map_natCast _ _
      simp [majorityDefect, G, Matrix.sub_apply, hc]
    · simp only [majorityDefect, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.map_apply,
        Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, sub_zero, G]
      exact ⟨fun he => ⟨hij, fun hz => he (by rw [hz, map_zero])⟩,
        fun he => toComplex_ne_zero he.2⟩
  let components := Nat.card G.ConnectedComponent
  have hpos : 1 ≤ components := by
    have hu : u.Nonempty := by
      by_contra hu
      have hz : ∀ i j, i ≠ h → j ≠ h → i ≠ j → rowGram H i j = 0 :=
        fun i j hi hj hij => majority_isolate_zero H h i j (fun he => hu ⟨i, he⟩) hi hj hij
      obtain ⟨K,hK⟩ := complete_orthogonal_rows hn3 hn H h hz
      exact hno K hK
    let : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨hu.choose, hu.choose_spec⟩⟩
    exact Nat.card_pos
  refine ⟨components, hpos, graph_component_rank_bound G _ hA hG, ?_⟩
  let s := (gapMajorityPairs h).filter fun p => rowGram H p.1 p.2 ≠ 0
  have hcard : Nat.card {p : u × u // G.Adj p.1 p.2} ≤ s.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    apply Fintype.card_le_of_injective
      (fun p : {p : u × u // G.Adj p.1 p.2} =>
        (⟨(p.val.1.val,p.val.2.val), mem_filter.mpr ⟨mem_gapMajorityPairs.mpr
          ⟨(mem_majorityActive.mp p.val.1.2).1, (mem_majorityActive.mp p.val.2.2).1,
            fun he => p.2.1 (Subtype.ext he)⟩, p.2.2⟩⟩ : s))
    intro p q he
    apply Subtype.ext
    have he' := congrArg Subtype.val he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he')) (Subtype.ext (congrArg Prod.snd he'))
  have hb := graph_component_size_bound G
  rw [Fintype.card_coe] at hb
  have hc2 : 2 * (u.card - components) ≤ s.card := by
    change 2 * u.card ≤ _ + 2 * components at hb
    omega
  have hlo : 9 * (s.card : ℤ) ≤ ∑ p ∈ gapMajorityPairs h, (rowGram H p.1 p.2).norm := by
    calc
      _ = ∑ _p ∈ s, (9 : ℤ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ s, (rowGram H p.1 p.2).norm := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hi,hj,_⟩ := mem_gapMajorityPairs.mp (mem_filter.mp hp).1
        exact gap_norm_ge_nine H hn3 _ _ ((hm.2 _ hi).trans (hm.2 _ hj).symm) (mem_filter.mp hp).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)
  rw [gap_majority_energy_eq] at hlo
  have hspoke : 3 * ((n : ℤ) - 1) ≤ rowEnergy H h := by
    have hl (j : Fin n) (hj : j ∈ univ.erase h) : 3 ≤ (rowGram H h j).norm :=
      gram_different_colours H hn3 h j (by simpa only [hm.2 j (mem_erase.mp hj).1] using hm.1)
    have hb := sum_le_sum (s := univ.erase h) hl
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin,
      Int.natCast_sub hn, Nat.cast_one] at hb
    change _ ≤ rowEnergy H h at hb
    linarith
  have hc2' : 2 * ((u.card - components : ℕ) : ℤ) ≤ (s.card : ℤ) := by exact_mod_cast hc2
  change 3 * ((n : ℤ) - 1) + 9 * ((u.card - components : ℕ) : ℤ) ≤ energy H
  linarith

private theorem majority_active_subset {n : ℕ} (H : Exponents n) (h : Fin n) :
    majorityActive H h ⊆ univ.erase h :=
  fun i hi => mem_erase.mpr ⟨(mem_majorityActive.mp hi).1, mem_univ i⟩

private theorem majority_active_card_le {n : ℕ} (H : Exponents n) (h : Fin n) :
    (majorityActive H h).card ≤ n - 1 := by
  have hh := card_le_card (majority_active_subset H h)
  rwa [card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin] at hh

private theorem majority_product_of_isolates {n : ℕ} (H : Exponents n) (hn : 0 < n)
    (h h' : Fin n) (c : ℕ) (hc : 2 * c ≤ (majorityDefect H h).rank)
    (hiso : (majorityActive H h).card < n - 1)
    (hiso' : (majorityActive (adjointExponents H) h').card < n - 1) :
    2 * c * n ≤ ((majorityActive H h).card + 1) *
      ((majorityActive (adjointExponents H) h').card + 1) := by
  classical
  let u := majorityActive H h
  let v := majorityActive (adjointExponents H) h'
  let r := (univ.erase h') \ v
  have hz : r.card + (v.card + 1) = n := by
    have he := card_sdiff_add_card_eq_card (majority_active_subset (adjointExponents H) h')
    rw [card_erase_of_mem (mem_univ h'), card_univ, Fintype.card_fin] at he
    change r.card + v.card = n - 1 at he
    omega
  have hr : r.Nonempty := card_pos.mp (by change v.card < n - 1 at hiso'; omega)
  have hu : ((univ.erase h) \ u : Finset (Fin n)).Nonempty := by
    apply card_pos.mp
    have he := card_sdiff_add_card_eq_card (majority_active_subset H h)
    rw [card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin] at he
    change ((univ.erase h) \ u).card + u.card = n - 1 at he
    change u.card < n - 1 at hiso
    omega
  obtain ⟨i₀, hi₀⟩ := hu
  have hframe := hub_isolates_frame_bound_general hn H u r
    (h := h) (h' := h') (i₀ := i₀)
    (fun hm => (mem_majorityActive.mp hm).1 rfl)
    (fun hm => (mem_erase.mp (mem_sdiff.mp hm).1).1 rfl) hr
    (fun i hi k hk hkh => by
      have hik : k ≠ i := fun he => hk (he ▸ hi)
      have hzero := majority_isolate_zero H h k i hk hkh (mem_majorityActive.mp hi).1 hik
      rw [← rowGram_star_apply H k i, hzero, star_zero])
    (fun k hk hkh => majority_isolate_zero H h i₀ k (mem_sdiff.mp hi₀).2
      (mem_erase.mp (mem_sdiff.mp hi₀).1).1 hkh hk.symm)
    (fun j hj k hk hkh => by
      have hzero := majority_isolate_zero (adjointExponents H) h' j k (mem_sdiff.mp hj).2
        (mem_erase.mp (mem_sdiff.mp hj).1).1 hkh hk.symm
      rw [rowGram_adjointExponents] at hzero
      have hstar : columnGram H k j = star (columnGram H j k) := by
        rw [← rowGram_adjointExponents]
        exact (rowGram_star_apply (adjointExponents H) j k).symm
      rw [hstar, hzero, star_zero])
  change (u.card + 1) * r.card ≤ n * (u.card - (majorityDefect H h).rank + 1) at hframe
  have hra : (majorityDefect H h).rank ≤ u.card := by
    simpa using Matrix.rank_le_card_width (majorityDefect H h)
  have hh := hframe.trans (Nat.mul_le_mul_left n (show
      u.card - (majorityDefect H h).rank + 1 ≤ u.card + 1 - 2 * c by omega))
  have hsub : u.card + 1 - 2 * c + 2 * c = u.card + 1 := by omega
  have hleft : n * (u.card + 1 - 2 * c) + n * (2 * c) = n * (u.card + 1) := by
    rw [← Nat.mul_add, hsub]
  have hright : (u.card + 1) * r.card + (u.card + 1) * (v.card + 1) = n * (u.card + 1) := by
    rw [← Nat.mul_add, hz, Nat.mul_comm]
  change 2 * c * n ≤ (u.card + 1) * (v.card + 1)
  rw [Nat.mul_comm (2 * c)]
  omega

private theorem majority_energy_gap {n : ℕ} (H : Exponents n) (hn9 : 9 ≤ n) (hn3 : n % 3 = 0)
    (hno : ∀ K : Exponents n, rowGram K ≠ (n : Eisenstein) • 1)
    {h h' : Fin n} {e e' : Phase} (hm : MinorityHub H h e)
    (hm' : MinorityHub (adjointExponents H) h' e') :
    min ((9 : ℝ) / 2 * n) (3 * n + 9 * Real.sqrt (2 * n) - 21) ≤ (energy H : ℝ) := by
  have hn : 0 < n := by omega
  let u := (majorityActive H h).card
  let v := (majorityActive (adjointExponents H) h').card
  obtain ⟨c, hc, hcr, hce⟩ := majority_support_stats H h e hn hn3 hm hno
  obtain ⟨d, hd, hdr, hde⟩ := majority_support_stats (adjointExponents H) h' e' hn hn3 hm' hno
  rw [energy_adjoint] at hde
  have hcu : 2 * c ≤ u := hcr.trans (by simpa [u] using Matrix.rank_le_card_width (majorityDefect H h))
  have hdv : 2 * d ≤ v := hdr.trans (by
    simpa [v] using Matrix.rank_le_card_width (majorityDefect (adjointExponents H) h'))
  let m := max (u - c) (v - d)
  let C := max c d
  have hcm : c ≤ m := (show c ≤ u-c by omega).trans (le_max_left _ _)
  have hdm : d ≤ m := (show d ≤ v-d by omega).trans (le_max_right _ _)
  have hC : 1 ≤ C := hc.trans (le_max_left _ _)
  have hCm : C ≤ m := max_le hcm hdm
  have hu : u ≤ m + C := by
    have ha : u-c ≤ m := le_max_left _ _
    have hb : c ≤ C := le_max_left _ _
    omega
  have hv : v ≤ m + C := by
    have ha : v-d ≤ m := le_max_right _ _
    have hb : d ≤ C := le_max_right _ _
    omega
  have henergy : 3 * ((n : ℝ) - 1) + 9 * (m : ℝ) ≤ (energy H : ℝ) := by
    change 3 * ((n : ℤ) - 1) + 9 * ((u-c : ℕ) : ℤ) ≤ energy H at hce
    change 3 * ((n : ℤ) - 1) + 9 * ((v-d : ℕ) : ℤ) ≤ energy H at hde
    rcases le_total (u-c) (v-d) with h | h
    · rw [show m = v-d from max_eq_right h]
      exact_mod_cast hde
    · rw [show m = u-c from max_eq_left h]
      exact_mod_cast hce
  have un : u ≤ n-1 := majority_active_card_le H h
  have vn : v ≤ n-1 := majority_active_card_le (adjointExponents H) h'
  have hl (hh : n-1 ≤ 2*m) :
      (9 : ℝ) / 2 * n ≤ (energy H : ℝ) := by
    have hm : (n : ℝ) - 1 ≤ 2 * (m : ℝ) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hn]
      exact_mod_cast hh
    have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn9
    linarith
  by_cases hui : u < n-1
  · by_cases hvi : v < n-1
    · have hp := majority_product_of_isolates H hn h h' c hcr hui hvi
      have hp' := majority_product_of_isolates (adjointExponents H) hn h' h d hdr hvi
        (by rwa [gap_adjoint_involutive])
      rw [gap_adjoint_involutive] at hp'
      change 2 * c * n ≤ (u+1)*(v+1) at hp
      change 2 * d * n ≤ (v+1)*(u+1) at hp'
      have hh : 2 * C * n ≤ (u+1)*(v+1) := by
        dsimp [C]
        rcases le_total c d with h | h
        · rw [max_eq_right h, Nat.mul_comm (u+1)]
          exact hp'
        · rwa [max_eq_left h]
      have hm : 2 * C * n ≤ (m+C+1)^2 := hh.trans (by
        rw [pow_two]
        exact Nat.mul_le_mul (Nat.add_le_add_right hu 1) (Nat.add_le_add_right hv 1))
      have hm' : 2 * (C : ℝ) * n ≤ ((m : ℝ) + C + 1)^2 := by exact_mod_cast hm
      have hlo : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have hhi : (C : ℝ) ≤ m := by exact_mod_cast hCm
      have hmx : (0 : ℝ) ≤ m := by positivity
      have hf : ((m : ℝ)+C+1)^2 ≤ (C : ℝ)*((m : ℝ)+2)^2 := by
        have hb : 0 ≤ ((m : ℝ)+1)^2 - C := by nlinarith [sq_nonneg (m : ℝ)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hlo) hb]
      have hsq : (2 : ℝ)*n ≤ ((m : ℝ)+2)^2 :=
        le_of_mul_le_mul_left (by linarith [hm'.trans hf]) (by linarith : (0 : ℝ) < C)
      have hs := (Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ m + 2)).2 hsq
      exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (hl (by
        have h : v-d ≤ m := le_max_right _ _
        omega))
  · exact (min_le_left _ _).trans (hl (by
      have h : u-c ≤ m := le_max_left _ _
      omega))

/-- At a positive order divisible by three without a Butson matrix, every
third-root matrix satisfies the energy gap in Section 4. -/
theorem energy_gap_no_butson {n : ℕ} (hn3 : n % 3 = 0) (hn : 0 < n)
    (hno : ∀ K : Exponents n, rowGram K ≠ (n : Eisenstein) • 1) (H : Exponents n) :
    min ((9 : ℝ) / 2 * n) (3 * n + 9 * Real.sqrt (2 * n) - 21) ≤ (energy H : ℝ) := by
  have hn9 : 9 ≤ n := by
    by_contra! h
    have hc : n = 3 ∨ n = 6 := by omega
    rcases hc with rfl | rfl
    · obtain ⟨K,hK⟩ := exists_bh3
      exact hno K hK
    · obtain ⟨K,hK⟩ := exists_bh6
      exact hno K hK
  by_cases he : 9 * (n : ℤ) ≤ 2 * energy H
  · apply (min_le_left _ _).trans
    have he' : 9 * (n : ℝ) ≤ 2 * (energy H : ℝ) := by exact_mod_cast he
    linarith
  have hE := lt_of_not_ge he
  rcases pure_or_minority_of_low_energy H hn3 hn9 hE with hp | ⟨h,c,hm⟩ <;>
    rcases pure_or_minority_of_low_energy (adjointExponents H) hn3 hn9
      (by rwa [energy_adjoint]) with hp' | ⟨h',c',hm'⟩
  · exact (he (gap_pure_both H hn hn3 hno hp hp')).elim
  · have h₀ := gap_pure_residue H hn3 hp
    have h₁ := gap_minority_residue _ hn3 hm'
    rw [energy_adjoint, h₀] at h₁
    omega
  · have h₀ := gap_pure_residue _ hn3 hp'
    have h₁ := gap_minority_residue H hn3 hm
    rw [energy_adjoint, h₁] at h₀
    omega
  · exact majority_energy_gap H hn9 hn3 hno hm hm'

end Det15
