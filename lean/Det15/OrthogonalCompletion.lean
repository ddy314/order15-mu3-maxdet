import Det15.IsolateFrame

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
/-- A matrix of order fifteen cannot have fourteen mutually orthogonal rows. -/
theorem no_orthogonal_fourteen_rows (H : Exponents 15) (h : Fin 15)
    (ho : ∀ i j, i ≠ h → j ≠ h → i ≠ j → rowGram H i j = 0) : False := by
  classical
  let u := (univ.erase h : Finset (Fin 15))
  let M : Matrix u (Fin 15) Eisenstein := (matrix H).submatrix Subtype.val id
  let X := M.map toComplex
  let W : Matrix (Fin 15) (Fin 15) Eisenstein := (15 : Eisenstein) • 1 - Mᴴ * M
  let Z := W.map toComplex
  have hc : u.card = 14 := by simp [u, card_erase_of_mem (mem_univ h)]
  have h15 : toComplex (15 : Eisenstein) = (15 : ℂ) := map_natCast toComplex 15
  have hXX : X * Xᴴ = (15 : ℂ) • 1 := by
    apply Matrix.ext
    intro i j
    have he : (X * Xᴴ) i j = toComplex (rowGram H i.val j.val) := by
      change (complexMatrix H * (complexMatrix H)ᴴ) i.val j.val = _
      rw [← complexGram]
      rfl
    rw [he]
    by_cases hij : i = j
    · subst j
      simp [h15]
    · have he' : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      simp [Matrix.one_apply_ne hij, ho i.val j.val (mem_erase.mp i.2).1 (mem_erase.mp j.2).1 he']
  have hZ : Z = (15 : ℂ) • 1 - Xᴴ * X := by
    have hstar : (Mᴴ).map toComplex = Xᴴ := Matrix.ext fun i j => toComplex_star _
    have hmap : (Mᴴ * M).map toComplex = (Mᴴ).map toComplex * X := Matrix.map_mul (f := toComplex)
    unfold Z W
    rw [Matrix.map_sub, hmap, hstar]
    congr 1
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [h15]
    · simp [Matrix.one_apply_ne hij]
    · exact fun a b => map_sub toComplex a b
  have hXZ : X * Z = 0 := by
    rw [hZ, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hXX,
      Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hrX : 14 ≤ X.rank := by
    have hr := Matrix.rank_mul_le_left X Xᴴ
    rw [hXX, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
      Matrix.rank_one, Fintype.card_coe, hc] at hr
    exact hr
  have hrZ := Matrix.rank_add_rank_le_card_of_mul_eq_zero hXZ
  simp only [Fintype.card_fin] at hrZ
  have hr : Z.rank ≤ 1 := by omega
  have hWdiag (i : Fin 15) : W i i = 1 := by
    have hone (k : u) : star (M k i) * M k i = 1 := by
      change star (root (H k.val i)) * root (H k.val i) = 1
      rw [star_root, ← root_mul, neg_add_cancel, root_zero]
    simp [W, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hone, hc]
    decide
  have hWstar (i j : Fin 15) : W j i = star (W i j) := by
    have ht : Wᴴ = W := by
      simp [W, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul]
    exact (congr_fun (congr_fun ht j) i).symm
  have hWprod (i j : Fin 15) : W i j = W i 0 * W 0 j := by
    let N := Z.submatrix (![0,i] : Fin 2 → Fin 15) (![0,j] : Fin 2 → Fin 15)
    have hr' : N.rank ≤ 1 :=
      (Matrix.rank_submatrix_le Z (![0,i] : Fin 2 → Fin 15) (![0,j] : Fin 2 → Fin 15)).trans hr
    have hdet : N.det = 0 := by
      by_contra! h
      have hh := Matrix.rank_of_det_ne_zero h
      change N.rank ≤ 1 at hr'
      rw [hh, Fintype.card_fin] at hr'
      omega
    have hm : N = !![Z 0 0, Z 0 j; Z i 0, Z i j] := by
      apply Matrix.ext
      intro a b
      fin_cases a <;> fin_cases b <;> rfl
    rw [hm, Matrix.det_fin_two_of] at hdet
    change toComplex (W 0 0) * toComplex (W i j) - toComplex (W 0 j) * toComplex (W i 0) = 0 at hdet
    rw [hWdiag, map_one, one_mul, mul_comm (toComplex (W 0 j)), ← map_mul, ← map_sub] at hdet
    apply sub_eq_zero.mp
    by_contra! hz
    exact toComplex_ne_zero hz hdet
  have hnorm (j : Fin 15) : (W 0 j).norm = 1 := by
    have he := (hWprod j j).symm.trans (hWdiag j)
    rw [hWstar 0 j, mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at he
    exact congrArg QuadraticAlgebra.re he
  have hcs (j : Fin 15) : coordinateSum (W 0 j) = 1 := by
    by_cases hj : j = 0
    · rw [hj, hWdiag]
      decide
    · have hW : W 0 j = -(∑ k : u, root (-H k.val 0 + H k.val j)) := by
        simp [W, Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hj), Matrix.mul_apply, M,
          Matrix.conjTranspose_apply, matrix, star_root, ← root_mul]
      rw [hW, map_neg, map_sum]
      simp [coordinateSum_root, hc]
      decide
  choose e he using fun j => root_of_norm_and_coordinateSum (W 0 j) (hnorm j) (hcs j)
  let H' : Exponents 15 := fun i j => if i = h then e j else H i j
  have hfinal : columnGram H' = (15 : Eisenstein) • 1 := by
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
    change (Mᴴ * M) i j + (((15 : Eisenstein) • (1 : Matrix (Fin 15) (Fin 15) Eisenstein)) i j - (Mᴴ * M) i j) = _
    ring
  exact no_hadamard_order15 (adjointExponents H') (by
    rw [rowGram_adjointExponents]
    exact hfinal)

end Det15
