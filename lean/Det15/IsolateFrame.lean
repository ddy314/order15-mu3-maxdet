import Det15.PureEnergy

namespace Det15

open Finset
open scoped Matrix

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
theorem hub_isolates_frame_bound (H : Exponents 15) (u r : Finset (Fin 15))
    {h h' i₀ : Fin 15} (hh : h ∉ u) (hh' : h' ∉ r) (hr : r.Nonempty)
    (hu : ∀ i ∈ u, ∀ k, k ∉ u → k ≠ h → rowGram H i k = 0)
    (hrow : ∀ k, k ≠ i₀ → k ≠ h → rowGram H i₀ k = 0)
    (hcol : ∀ j ∈ r, ∀ k, k ≠ j → k ≠ h' → columnGram H k j = 0) :
    let T := ((rowGram H).map toComplex).submatrix (fun i : u => i.val) (fun j : u => j.val) - (15 : ℂ) • 1
    (u.card+1) * r.card ≤ 15 * (u.card - T.rank + 1) := by
  classical
  dsimp only
  let X := complexMatrix H
  let D := (X * Xᴴ) - (15 : ℂ) • 1
  let L := (Xᴴ * X) - (15 : ℂ) • 1
  let T := D.submatrix (fun i : u => i.val) (fun j : u => j.val)
  have hT : T = ((rowGram H).map toComplex).submatrix (fun i : u => i.val) (fun j : u => j.val) - (15 : ℂ) • 1 := by
    change (X * Xᴴ - (15 : ℂ) • 1).submatrix (Subtype.val : u → Fin 15) Subtype.val = _
    rw [Matrix.submatrix_sub, ← show (rowGram H).map toComplex = X * Xᴴ from complexGram H]
    change ((rowGram H).map toComplex).submatrix (Subtype.val : u → Fin 15) Subtype.val -
      (15 : ℂ) • ((1 : Matrix (Fin 15) (Fin 15) ℂ).submatrix (Subtype.val : u → Fin 15) Subtype.val) = _
    rw [Matrix.submatrix_one _ Subtype.val_injective]
  rw [← hT]
  have h15 : toComplex (15 : Eisenstein) = (15 : ℂ) := map_natCast toComplex 15
  have hd (i : Fin 15) : D i i = 0 := by
    change ((X * Xᴴ) - (15 : ℂ) • 1) i i = 0
    rw [← show (rowGram H).map toComplex = X * Xᴴ from complexGram H]
    simp [Matrix.sub_apply, rowGram_diag, h15]
  have hl (j : Fin 15) : L j j = 0 := by
    change ((Xᴴ * X) - (15 : ℂ) • 1) j j = 0
    rw [← show (columnGram H).map toComplex = Xᴴ * X from complexColumnGram H]
    simp [Matrix.sub_apply, columnGram_diag, h15]
  have hd0 (i j : Fin 15) (hij : i ≠ j) (hz : rowGram H i j = 0) : D i j = 0 := by
    change ((X * Xᴴ) - (15 : ℂ) • 1) i j = 0
    rw [← show (rowGram H).map toComplex = X * Xᴴ from complexGram H]
    simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hz]
  have hl0 (i j : Fin 15) (hij : i ≠ j) (hz : columnGram H i j = 0) : L i j = 0 := by
    change ((Xᴴ * X) - (15 : ℂ) • 1) i j = 0
    rw [← show (columnGram H).map toComplex = Xᴴ * X from complexColumnGram H]
    simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hz]
  have hDX : D * X = X * L := by
    simp only [D, L, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hs (i : Fin 15) (j : r) : (D * X) i j.val = X i h' * L h' j.val := by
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
  have hf (i j : Fin 15) : Complex.normSq (X i j) = 1 := complex_root_normSq (H i j)
  have hne (i j : Fin 15) : X i j ≠ 0 := by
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
  let Y : Matrix (Fin 15) r ℂ := X.submatrix id Subtype.val
  let YU : Matrix u r ℂ := Y.submatrix Subtype.val id
  have hY : Yᴴ * Y = (15 : ℂ) • 1 := by
    apply Matrix.ext
    intro i j
    change (Xᴴ * X) i.val j.val = _
    rw [← show (columnGram H).map toComplex = Xᴴ * X from complexColumnGram H]
    by_cases hEq : i = j
    · subst j
      simp [columnGram_diag, h15]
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
  let f : u ⊕ Unit ↪ Fin 15 := ⟨Sum.elim Subtype.val (fun _ => h), by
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
  have hbound := flat_frame_rank_bound Y (a := 15) (by norm_num) hY (fun i j => hf i j.val) f
  have hn : (u.card+1) * r.card ≤ 15 * Z.rank := by
    have hreal : (u.card+1 : ℝ) * (r.card : ℝ) ≤ 15 * (Z.rank : ℝ) := by
      simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit, Nat.cast_add, Nat.cast_one] using hbound
    exact_mod_cast hreal
  omega

end Det15
