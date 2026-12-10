import Det15.Support

namespace Det15

private theorem norm_mod_two_coordinates : ∀ a b : Fin 2,
    (a : ZMod 2)^2 - (a : ZMod 2)*b + (b : ZMod 2)^2 = 0 → a = 0 ∧ b = 0 :=
  checkEntries (fun _ _ => inferInstance) (by rfl)

/-- An Eisenstein norm divisible by two is divisible by four, with an
Eisenstein norm as its quotient. -/
theorem norm_multiple_four_of_two (z : Eisenstein) (h : z.norm % 2 = 0) :
    ∃ w : Eisenstein, z.norm = 4 * w.norm := by
  let a : ZMod 2 := (z.re : ZMod 2)
  let b : ZMod 2 := (z.im : ZMod 2)
  have hc : (z.norm : ZMod 2) = 0 := by
    rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff']
    simpa using h
  have hz : a^2-a*b+b^2 = 0 := by
    convert hc using 1
    simp only [QuadraticAlgebra.norm_def, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg,
      Int.cast_one, a, b]
    ring
  obtain ⟨ha, hb⟩ := norm_mod_two_coordinates a b hz
  have hr : z.re % 2 = 0 := by
    change (z.re : ZMod 2) = 0 at ha
    rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff'] at ha
    exact ha
  have hi : z.im % 2 = 0 := by
    change (z.im : ZMod 2) = 0 at hb
    rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff'] at hb
    exact hb
  have hre : z.re = 2 * (z.re / 2) := by omega
  have him : z.im = 2 * (z.im / 2) := by omega
  refine ⟨⟨z.re/2, z.im/2⟩, ?_⟩
  simp only [QuadraticAlgebra.norm_def]
  linear_combination (z.re + 2*(z.re/2) - z.im)*hre +
    (z.im + 2*(z.im/2) - 2*(z.re/2))*him

/-- The inert prime two has even valuation in a nonzero Eisenstein norm. -/
theorem no_odd_two_norm (a : ℤ) (ha : a % 2 ≠ 0) (k : ℕ) (z : Eisenstein) :
    z.norm ≠ 2^(2*k+1)*a := by
  induction k generalizing z with
  | zero =>
    intro h
    norm_num at h
    obtain ⟨w, hw⟩ := norm_multiple_four_of_two z (by omega)
    omega
  | succ k ih =>
    intro h
    have h' : z.norm = 4 * (2^(2*k+1)*a) := by
      rw [h, show 2*(k+1)+1 = 2+(2*k+1) by omega, pow_add]
      ring
    obtain ⟨w, hw⟩ := norm_multiple_four_of_two z (by omega)
    exact ih w (mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) (hw.symm.trans h'))

end Det15
