import Det15.Energy

namespace Det15

open Finset

def energy {n : ℕ} (H : Exponents n) : ℤ :=
  ∑ i, ∑ j ∈ univ.filter (i < ·), (rowGram H i j).norm

theorem twiceEnergy_eq_two_mul {n : ℕ} (H : Exponents n) : twiceEnergy H = 2 * energy H :=
  twiceEnergy_eq_sum H

private theorem weightedSquare_mod (u v : ℤ) (h : u % 3 = v % 3) :
    3 * (u : ZMod 9)^2 = 3 * (v : ZMod 9)^2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, u = v + 3*k := ⟨(u-v)/3, by omega⟩
  rw [hk]
  push_cast
  have h9 : (9 : ZMod 9) = 0 := rfl
  calc
    _ = 3 * (v : ZMod 9)^2 + 9 * (2 * (v : ZMod 9) * k + 3 * (k : ZMod 9)^2) := by ring
    _ = _ := by rw [h9, zero_mul, add_zero]

private theorem gram_weight_mod (H : Exponents 15) (i j : Fin 15) :
    ((rowGram H i j).norm : ZMod 9) =
      3 * (((rowColour H i).val : ZMod 9) - ((rowColour H j).val : ZMod 9))^2 := by
  let g := rowGram H i j
  let d : ℤ := (rowColour H i).val - (rowColour H j).val
  have hz : (g.re + g.im) % 3 = 0 := gram_coords_mod H i j
  have hk : g.re = 3 * ((g.re + g.im) / 3) - g.im := by omega
  have hd : g.im % 3 = d % 3 := by
    apply (ZMod.intCast_eq_intCast_iff' g.im d 3).mp
    change ((rowGram H i j).im : Phase) = _
    rw [gram_imMod_eq_colour]
    dsimp [d]
    push_cast
    simp [ZMod.natCast_val]
  have h9 : (9 : ZMod 9) = 0 := rfl
  change (g.norm : ZMod 9) = _
  calc
    _ = 3 * (g.im : ZMod 9)^2 := by
      let k := (g.re + g.im) / 3
      have hnorm : g.norm = 3*g.im^2 + 9*(k^2-k*g.im) := by
        change g.re = 3*k-g.im at hk
        rw [QuadraticAlgebra.norm_def, hk]
        ring
      rw [hnorm]
      push_cast
      rw [h9, zero_mul, add_zero]
    _ = 3 * (d : ZMod 9)^2 := weightedSquare_mod _ _ hd
    _ = _ := by simp only [d, Int.cast_sub, Int.cast_natCast]

/-- The energy residue is zero exactly when the sum of the row colours vanishes. -/
theorem energy_residue_of_colour_sum (H : Exponents 15) :
    energy H % 9 = if (∑ i, rowColour H i) = 0 then 0 else 6 := by
  let f := fun i => ((rowColour H i).val : ZMod 9)
  let s : ℤ := ∑ i, ((rowColour H i).val : ℤ)
  have hs : (s : ZMod 9) = ∑ i, f i := by push_cast [s]; rfl
  have h15 : ((15 : ℕ) : ZMod 9) = 6 := rfl
  have h18 : (18 : ZMod 9) = 0 := rfl
  have h3375 : (3375 : ZMod 9) = 0 := rfl
  have hinner (i : Fin 15) :
      (∑ j, 3*(f i - f j)^2) = (∑ j, 3*f j^2) - (6*f i)*(s : ZMod 9) := by
    simp_rw [show ∀ a b : ZMod 9, 3*(a-b)^2 = 3*a^2 + 3*b^2 - (6*a)*b by intro a b; ring,
      sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hh : (∑ j, (6*f i)*f j) = (6*f i)*(s : ZMod 9) := by rw [← mul_sum, ← hs]
    have h0 : ((15 : ℕ) : ZMod 9) * (3 * f i^2) = 0 := by
      rw [h15, ← mul_assoc, show (6 : ZMod 9) * 3 = 18 by rfl, h18, zero_mul]
    rw [h0, hh, zero_add]
  have hsum : ((twiceEnergy H : ℤ) : ZMod 9) = 3*(s : ZMod 9)^2 := by
    simp only [twiceEnergy, Int.cast_sub, Int.cast_sum, Int.cast_pow, gram_weight_mod]
    change (∑ i, ∑ j, 3*(f i-f j)^2) - 3375 = _
    simp_rw [hinner, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sum_mul, ← mul_sum, ← hs, h3375, sub_zero]
    calc
      _ = 18 * (∑ j, f j^2) - 6*(s : ZMod 9)^2 := by
        rw [h15]
        ring
      _ = _ := by
        rw [h18, zero_mul, zero_sub, ← neg_mul, show -(6 : ZMod 9) = 3 by rfl]
  have hcast : (twiceEnergy H : ZMod 9) = 3 * ((s % 3 : ℤ) : ZMod 9)^2 :=
    hsum.trans (weightedSquare_mod s (s%3) (Int.emod_emod _ _).symm)
  have hco : (s : Phase) = ∑ i, rowColour H i := by
    dsimp only [s]
    push_cast
    simp [ZMod.natCast_val]
  have hco' : (∑ i, rowColour H i) = 0 ↔ s % 3 = 0 := by
    rw [← hco, ← Int.cast_zero, ZMod.intCast_eq_intCast_iff']
    rfl
  rw [if_congr hco' rfl rfl]
  have hcases : s%3=0 ∨ s%3=1 ∨ s%3=2 := by omega
  rcases hcases with h | h | h <;> rw [h] at hcast ⊢ <;> norm_num only [if_pos, if_neg, Int.reduceEq] at ⊢
  · have he := (ZMod.intCast_eq_intCast_iff' (twiceEnergy H) 0 9).mp hcast
    rw [twiceEnergy_eq_two_mul] at he
    omega
  · have he := (ZMod.intCast_eq_intCast_iff' (twiceEnergy H) 3 9).mp hcast
    rw [twiceEnergy_eq_two_mul] at he
    omega
  · have he := (ZMod.intCast_eq_intCast_iff' (twiceEnergy H) 3 9).mp hcast
    rw [twiceEnergy_eq_two_mul] at he
    omega

/-- The two possible energy residues used in Section 3.2. -/
theorem energy_residues (H : Exponents 15) : energy H % 9 = 0 ∨ energy H % 9 = 6 := by
  rw [energy_residue_of_colour_sum]
  split <;> simp

theorem better_than_witness_energy_le (H : Exponents 15) (h : bound < squaredDet H) :
    energy H ≤ 168 := by
  have hm := energy_residues H
  have he := twiceEnergy_eq_two_mul H
  have hc : twiceEnergy H < 342 := by
    by_contra! hn
    exact (high_energy_excluded H hn).not_gt h
  omega

end Det15
