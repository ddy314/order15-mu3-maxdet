import Det15.Finite
import Det15.Witness

namespace Det15

open scoped Matrix
open Finset

@[simp] theorem columnGram_diag {n : ℕ} (H : Exponents n) (i : Fin n) :
    columnGram H i i = (n : Eisenstein) := by
  simp [columnGram, matrix, Matrix.mul_apply, ← root_mul]

private theorem root_conjugate_mul (e : Phase) : star (root e) * root e = 1 := by
  rw [star_root, ← root_mul, neg_add_cancel, root_zero]

/-- An isolated row forces the column support to have no vertex of degree one. -/
theorem row_isolate_excludes_column_leaf {n : ℕ} (H : Exponents n) (i j k : Fin n)
    (hjk : j ≠ k) (hi : ∀ l, l ≠ i → rowGram H i l = 0)
    (hj : ∀ l, l ≠ j → l ≠ k → columnGram H l j = 0) : columnGram H k j = 0 := by
  let A := matrix H
  let z := columnGram H k j
  have ht : (∑ l, rowGram H i l * A l j) = ∑ l, A i l * columnGram H l j :=
    congr_fun (congr_fun (gram_intertwines H) i) j
  have hleft : (∑ l, rowGram H i l * A l j) = (n : Eisenstein) * A i j := by
    rw [sum_eq_single i]
    · rw [rowGram_diag]
    · exact fun l _ hl => by rw [hi l hl, zero_mul]
    · simp
  have hright : (∑ l, A i l * columnGram H l j) = A i j * (n : Eisenstein) + A i k * z := by
    rw [← sum_erase_add (s := univ) (fun l => A i l * columnGram H l j) (mem_univ j)]
    rw [sum_eq_single k]
    · rw [columnGram_diag, add_comm]
    · exact fun l hl hne => by rw [hj l (mem_erase.mp hl).1 hne, mul_zero]
    · simp [hjk.symm]
  rw [hleft, hright, mul_comm (n : Eisenstein)] at ht
  have hz : A i k * z = 0 := by
    have h := add_left_cancel (ht.symm.trans (add_zero _).symm)
    exact h
  calc
    z = star (A i k) * (A i k * z) := by
      change z = star (root (H i k)) * (root (H i k) * z)
      rw [← mul_assoc, root_conjugate_mul, one_mul]
    _ = 0 := by rw [hz, mul_zero]

private theorem norm_mod_five_coordinates : ∀ a b : Fin 5,
    ((a.val : ℤ)^2 - (a.val : ℤ)*b.val + (b.val : ℤ)^2) % 5 = 0 → a = 0 ∧ b = 0 :=
  checkEntries (fun _ _ => inferInstance) (by rfl)

theorem norm_multiple_twentyfive_of_five (z : Eisenstein) (h : z.norm % 5 = 0) :
    ∃ w : Eisenstein, z.norm = 25 * w.norm := by
  let a : Fin 5 := ⟨(z.re % 5).toNat, by omega⟩
  let b : Fin 5 := ⟨(z.im % 5).toNat, by omega⟩
  have ha : (a.val : ℤ) = z.re % 5 := by dsimp [a]; omega
  have hb : (b.val : ℤ) = z.im % 5 := by dsimp [b]; omega
  have hr : z.re = 5 * (z.re / 5) + (a.val : ℤ) := by omega
  have hi : z.im = 5 * (z.im / 5) + (b.val : ℤ) := by omega
  have he : z.norm % 5 = ((a.val : ℤ)^2 - (a.val : ℤ)*b.val + (b.val : ℤ)^2) % 5 := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ 5).mp
    have hre : (z.re : ZMod 5) = a.val := by
      have hmod : z.re % (5 : ℤ) = (a.val : ℤ) % 5 := by rw [ha, Int.emod_emod]
      exact (ZMod.intCast_eq_intCast_iff' z.re (a.val : ℤ) 5).mpr hmod
    have him : (z.im : ZMod 5) = b.val := by
      have hmod : z.im % (5 : ℤ) = (b.val : ℤ) % 5 := by rw [hb, Int.emod_emod]
      exact (ZMod.intCast_eq_intCast_iff' z.im (b.val : ℤ) 5).mpr hmod
    simp only [QuadraticAlgebra.norm_def, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, hre, him, Int.cast_natCast]
    ring
  have ⟨h₁,h₂⟩ := norm_mod_five_coordinates a b (he.symm.trans h)
  have hr' : z.re = 5 * (z.re / 5) := by simpa [h₁] using hr
  have hi' : z.im = 5 * (z.im / 5) := by simpa [h₂] using hi
  refine ⟨⟨z.re/5, z.im/5⟩, ?_⟩
  simp only [QuadraticAlgebra.norm_def]
  linear_combination (z.re + 5*(z.re/5) - z.im)*hr' +
    (z.im + 5*(z.im/5) - 5*(z.re/5))*hi'

theorem no_odd_five_norm (a : ℤ) (ha : a % 5 ≠ 0) (k : ℕ) (z : Eisenstein) :
    z.norm ≠ 5^(2*k+1)*a := by
  induction k generalizing z with
  | zero =>
    intro h
    norm_num at h
    obtain ⟨w, hw⟩ := norm_multiple_twentyfive_of_five z (by omega)
    omega
  | succ k ih =>
    intro h
    have h' : z.norm = 25 * (5^(2*k+1)*a) := by
      rw [h, show 2*(k+1)+1 = 2+(2*k+1) by omega, pow_add]
      ring
    obtain ⟨w, hw⟩ := norm_multiple_twentyfive_of_five z (by omega)
    exact ih w (mul_left_cancel₀ (by decide : (25 : ℤ) ≠ 0) (hw.symm.trans h'))

/-- The arithmetic obstruction to a `BH(15, 3)` Gram matrix. -/
theorem no_hadamard_order15 (H : Exponents 15) : rowGram H ≠ (15 : Eisenstein) • 1 := by
  intro h
  have hd : squaredDet H = 15^15 := by
    have he := congrArg Matrix.det h
    rw [det_rowGram, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at he
    have hn : (15 : Eisenstein)^15 = algebraMap ℤ Eisenstein ((15 : ℤ)^15) := by
      rw [map_pow]
      rfl
    rw [hn] at he
    exact congrArg QuadraticAlgebra.re he
  apply no_odd_five_norm (3^15) (by decide) 7 (matrix H).det
  exact hd.trans (by decide)

end Det15
