import Det15.Representatives
import Det15.Colours

namespace Det15

open Finset

/-- The paper's equivalence, in exponent coordinates. -/
def MonomialEquivalent {n : ℕ} (H K : Exponents n) : Prop :=
  ∃ (p q : Equiv.Perm (Fin n)) (r c : Fin n → Phase),
    ∀ i j, K i j = H (p i) (q j) + r i + c j

private def colColour (H : Exponents 15) (j : Fin 15) : Phase := ∑ i, H i j

private theorem rowColour_transform {H K : Exponents 15} {p q : Equiv.Perm (Fin 15)}
    {r c : Fin 15 → Phase} (h : ∀ i j, K i j = H (p i) (q j) + r i + c j) (i : Fin 15) :
    rowColour K i = rowColour H (p i) + ∑ j, c j := by
  unfold rowColour
  rw [sum_congr rfl (fun j _ => h i j)]
  simp only [sum_add_distrib, Equiv.sum_comp q (fun j => H (p i) j)]
  have hz : ∑ _j : Fin 15, r i = 0 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h15 : ((15 : ℕ) : Phase) = 0 := rfl
    rw [h15, zero_mul]
  rw [hz, add_zero]

private theorem colColour_transform {H K : Exponents 15} {p q : Equiv.Perm (Fin 15)}
    {r c : Fin 15 → Phase} (h : ∀ i j, K i j = H (p i) (q j) + r i + c j) (j : Fin 15) :
    colColour K j = colColour H (q j) + ∑ i, r i := by
  unfold colColour
  rw [sum_congr rfl (fun i _ => h i j)]
  simp only [sum_add_distrib, Equiv.sum_comp p (fun i => H i (q j))]
  have hz : ∑ _i : Fin 15, c j = 0 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h15 : ((15 : ℕ) : Phase) = 0 := rfl
    rw [h15, zero_mul]
  rw [hz, add_zero]

private theorem singleton_anchor {f : Fin 15 → Phase}
    (h : ∀ i j, f i = f j ↔ (i = 14 ↔ j = 14)) (i : Fin 15) :
    (∀ j, f j = f i → j = i) ↔ i = 14 := by
  constructor
  · intro hi
    by_contra hn
    have h0 : i = 0 := (hi 0 ((h 0 i).mpr (iff_of_false (by decide) hn))).symm
    have h1 : i = 1 := (hi 1 ((h 1 i).mpr (iff_of_false (by decide) hn))).symm
    exact (by decide : (0 : Fin 15) ≠ 1) (h0.symm.trans h1)
  · rintro rfl j hj
    exact ((h j 14).mp hj).mpr rfl

private theorem fixes_anchor {f g : Fin 15 → Phase} (p : Equiv.Perm (Fin 15)) {d : Phase}
    (hf : ∀ i j, f i = f j ↔ (i = 14 ↔ j = 14))
    (hg : ∀ i j, g i = g j ↔ (i = 14 ↔ j = 14))
    (h : ∀ i, g i = f (p i) + d) : p 14 = 14 := by
  apply (singleton_anchor hf _).mp
  intro j hj
  have he := (singleton_anchor hg 14).mpr rfl (p.symm j) (by rw [h, h, p.apply_symm_apply, hj])
  simpa using congrArg p he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem representative_row_anchor (r : Fin 9 × Bool) :
    ∀ i j, rowColour (attainingMatrices r) i = rowColour (attainingMatrices r) j ↔
      (i = 14 ↔ j = 14) := by
  rcases r with ⟨r, b⟩
  cases b <;> fin_cases r <;> exact checkEntries (fun _ _ => inferInstance) (by rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem representative_col_anchor (r : Fin 9 × Bool) :
    ∀ i j, colColour (attainingMatrices r) i = colColour (attainingMatrices r) j ↔
      (i = 14 ↔ j = 14) := by
  rcases r with ⟨r, b⟩
  cases b <;> fin_cases r <;> exact checkEntries (fun _ _ => inferInstance) (by rfl)

private def dephase (H : Exponents 15) : Exponents 15 :=
  fun i j => H i j - H i 14 - H 14 j + H 14 14

private def tripleMoment (A : Exponents 15) (a b c : Phase) : ℕ :=
  ∑ i, ∑ j, if (∑ l, if A i l = A j l then (1 : ℕ) else 0) = 7 then
    ∑ k, (∑ l, if A i l = a ∧ A j l = b ∧ A k l = c then 1 else 0)^3
  else 0

set_option maxHeartbeats 1000000 in
private theorem tripleMoment_reindex {A B : Exponents 15} (p q : Equiv.Perm (Fin 15))
    (h : ∀ i j, B i j = A (p i) (q j)) (a b c : Phase) :
    tripleMoment B a b c = tripleMoment A a b c := by
  unfold tripleMoment
  have hpair (i j : Fin 15) := Equiv.sum_comp q (fun l => if A i l = A j l then (1 : ℕ) else 0)
  have htri (i j k : Fin 15) := Equiv.sum_comp q (fun l =>
    if A i l = a ∧ A j l = b ∧ A k l = c then (1 : ℕ) else 0)
  simp_rw [h, hpair, htri]
  have hthird (i j : Fin 15) := Equiv.sum_comp p (fun k =>
    (∑ l, if A i l = a ∧ A j l = b ∧ A k l = c then (1 : ℕ) else 0)^3)
  simp_rw [hthird]
  let F : Fin 15 → Fin 15 → ℕ := fun i j =>
    if (∑ l, if A i l = A j l then (1 : ℕ) else 0) = 7 then
      ∑ k, (∑ l, if A i l = a ∧ A j l = b ∧ A k l = c then 1 else 0)^3
    else 0
  change (∑ i, ∑ j, F (p i) (p j)) = ∑ i, ∑ j, F i j
  calc
    _ = (∑ i, ∑ j, F (p i) j) := sum_congr rfl (fun i _ => Equiv.sum_comp p (F (p i)))
    _ = _ := Equiv.sum_comp p (fun i => ∑ j, F i j)

private def signature (A : Exponents 15) : ℕ × ℕ :=
  (tripleMoment (dephase A) 1 1 0, tripleMoment (dephase A) 2 2 0)

private def signatureTable (r : Fin 9 × Bool) : ℕ × ℕ :=
  (if r.2 then
    ![(0,4368), (192,1872), (0,1872), (624,2592), (264,1344),
      (96,2016), (0,2592), (96,1944), (168,1416)]
  else
    ![(4368,0), (1872,192), (1872,0), (2592,624), (1344,264),
      (2016,96), (2592,0), (1944,96), (1416,168)]) r.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem signature_checked (r : Fin 9 × Bool) : signature (attainingMatrices r) = signatureTable r := by
  rcases r with ⟨r, b⟩
  cases b <;> fin_cases r <;> rfl

private theorem signatureTable_injective : Function.Injective signatureTable := by
  have checked (u v : Bool) : ∀ a b : Fin 9,
      signatureTable (a,u) = signatureTable (b,v) → (a,u) = (b,v) := by
    cases u <;> cases v <;> exact checkEntries (fun _ _ => inferInstance) (by rfl)
  rintro ⟨a, u⟩ ⟨b, v⟩
  exact checked u v a b

/-- The eighteen attaining matrices lie in distinct third-root monomial classes. -/
theorem attainingMatrices_inequivalent {r s : Fin 9 × Bool}
    (h : MonomialEquivalent (attainingMatrices r) (attainingMatrices s)) : r = s := by
  obtain ⟨p, q, a, b, hh⟩ := h
  have hp := fixes_anchor p (representative_row_anchor r) (representative_row_anchor s)
    (rowColour_transform hh)
  have hq := fixes_anchor q (representative_col_anchor r) (representative_col_anchor s)
    (colColour_transform hh)
  have he i j : dephase (attainingMatrices s) i j = dephase (attainingMatrices r) (p i) (q j) := by
    simp only [dephase, hh, hp, hq]
    abel
  apply signatureTable_injective
  rw [← signature_checked, ← signature_checked]
  exact Prod.ext (tripleMoment_reindex p q he _ _ _).symm (tripleMoment_reindex p q he _ _ _).symm

end Det15
