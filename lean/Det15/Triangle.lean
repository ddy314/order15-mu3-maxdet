import Det15.Witness
import Mathlib.Data.Rat.Defs

namespace Det15

private def phaseOf (i : Fin 6) : Phase := ((i.val % 3 : ℕ) : Phase)

private def doubleCount (i : Fin 6) : ℕ := if i.val < 3 then 1 else 0

private def blockSum (i : Fin 6) : Eisenstein :=
  if i.val < 3 then 2 * root (phaseOf i) else -root (phaseOf i)

private def sumPattern (i j k : Fin 6) : Prop :=
  doubleCount i + doubleCount j + doubleCount k ≤ 2 →
  blockSum i + blockSum j + blockSum k = 0 →
  (doubleCount i + doubleCount j + doubleCount k = 1 ∧
    phaseOf i = phaseOf j ∧ phaseOf j = phaseOf k) ∨
  (doubleCount i + doubleCount j + doubleCount k = 0 ∧
    phaseOf i ≠ phaseOf j ∧ phaseOf j ≠ phaseOf k ∧ phaseOf i ≠ phaseOf k)

private instance (i j k : Fin 6) : Decidable (sumPattern i j k) := by
  unfold sumPattern
  infer_instance

private theorem check_sumPattern (i j k : Fin 6) : sumPattern i j k := by
  have h : (List.finRange 6).all (fun i => (List.finRange 6).all fun j =>
    (List.finRange 6).all fun k => decide (sumPattern i j k)) = true := by rfl
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  exact of_decide_eq_true (List.all_eq_true.mp hj k (List.mem_finRange k))

/-- The three-term zero-sum test in the proof of `lem:triangle`. -/
theorem triangle_block_sum_pattern (a b c : Phase) (u v w : Bool)
    (hcount : u.toNat + v.toNat + w.toNat ≤ 2)
    (hzero : (if u then 2 * root a else -root a) +
             (if v then 2 * root b else -root b) + (if w then 2 * root c else -root c) = 0) :
    (u.toNat + v.toNat + w.toNat = 1 ∧ a = b ∧ b = c) ∨
    (u.toNat + v.toNat + w.toNat = 0 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
  let code (a : Phase) (u : Bool) : Fin 6 :=
    ⟨a.val + if u then 0 else 3, by have h := ZMod.val_lt a; split <;> omega⟩
  have hp (a : Phase) (u : Bool) : phaseOf (code a u) = a := by
    have ha := ZMod.val_lt a
    have he : (a.val + if u then 0 else 3) % 3 = a.val := by
      cases u <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
    change (((a.val + if u then 0 else 3) % 3 : ℕ) : Phase) = a
    rw [he, ZMod.natCast_val, ZMod.cast_id]
  have hc (a : Phase) (u : Bool) : doubleCount (code a u) = u.toNat := by
    cases u <;> fin_cases a <;> rfl
  have hs (a : Phase) (u : Bool) : blockSum (code a u) = if u then 2 * root a else -root a := by
    have ha := ZMod.val_lt a
    have he : (code a u).val < 3 ↔ u = true := by
      cases u <;> simp [code, ha]
    simp only [blockSum, hp, he]
  have h := check_sumPattern (code a u) (code b v) (code c w)
  unfold sumPattern at h
  simp only [hp, hc, hs] at h
  exact h hcount hzero

/-- The two terms in the last line of `lem:triangle` cannot cancel. -/
theorem triangle_two_terms_nonzero (a b : Phase) (u v : Bool) :
    (if u then 6 * root a else -3 * root a) +
      (if v then 6 * root b else -3 * root b) ≠ 0 := by
  cases u <;> cases v <;> fin_cases a <;> fin_cases b <;> decide

/-- The exact one-sided bound for the exceptional matching in Section 3.6. -/
theorem seven_edges_bound : (216 : ℚ)^7 * (15 - (7 : ℚ) / 3) = (bound : ℚ) := by
  decide +kernel

end Det15
