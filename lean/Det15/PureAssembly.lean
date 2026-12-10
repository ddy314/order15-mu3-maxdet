import Det15.UnitTreeCatalogue
import Det15.InertTwo

namespace Det15

open Finset

/-- The integer data used to assemble principal Gram blocks. -/
structure ComponentRecord where
  order : ℕ
  weight : ℕ
  determinant : ℤ
  deriving DecidableEq

/-- Enumerate all determinant products with the specified number of blocks,
order and weight. Every multiplication is over the integers. -/
def assembleDeterminants (records : List ComponentRecord) : ℕ → ℕ → ℕ → List ℤ
  | 0, v, w => if v = 0 ∧ w = 0 then [1] else []
  | k+1, v, w => records.flatMap fun r =>
      if r.order ≤ v ∧ r.weight ≤ w then
        (assembleDeterminants records k (v - r.order) (w - r.weight)).map (r.determinant * ·)
      else []

/-- Every family with the prescribed totals contributes its determinant product. -/
theorem prod_mem_assembleDeterminants (records : List ComponentRecord) {k v w : ℕ}
    (r : Fin k → ComponentRecord) (hr : ∀ i, r i ∈ records)
    (hv : ∑ i, (r i).order = v) (hw : ∑ i, (r i).weight = w) :
    (∏ i, (r i).determinant) ∈ assembleDeterminants records k v w := by
  induction k generalizing v w with
  | zero =>
    simp at hv hw
    subst v
    subst w
    simp [assembleDeterminants]
  | succ k ih =>
    rw [Fin.sum_univ_succ] at hv hw
    have hv' : (r 0).order ≤ v := by omega
    have hw' : (r 0).weight ≤ w := by omega
    rw [Fin.prod_univ_succ, assembleDeterminants]
    apply List.mem_flatMap.mpr
    refine ⟨r 0, hr 0, ?_⟩
    rw [if_pos ⟨hv',hw'⟩]
    refine List.mem_map.mpr ⟨∏ i : Fin k, (r i.succ).determinant, ?_, rfl⟩
    exact ih (fun i => r i.succ) (fun i => hr i.succ) (by omega) (by omega)

/-- Possible determinants of the minimal-weight components that can occur
at energy 81 in a decomposition with six nontrivial blocks. -/
def minimalWeightRecords : List ComponentRecord :=
  [⟨2,1,24⟩, ⟨3,2,115⟩, ⟨4,3,550⟩, ⟨4,3,551⟩,
    ⟨5,4,2625⟩, ⟨5,4,2635⟩, ⟨5,4,2640⟩]

private def recorded {n : ℕ} (A : ComponentMatrix n) : Bool :=
  minimalWeightRecords.any fun r => decide (r.order = n ∧ (r.weight : ℤ) = componentWeight A ∧
    exactDet A = algebraMap ℤ Eisenstein r.determinant)

private theorem weight_one_records :
    (unitTreeCatalogue 2).all recorded = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem weight_two_records :
    (unitTreeCatalogue 3).all recorded = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem weight_three_records :
    (unitTreeCatalogue 4).all recorded = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem weight_four_records :
    (unitTreeCatalogue 5).all recorded = true := by
  decide +kernel

/-- Connected principal blocks of minimal weight and orders two through five
are covered by the exact unit-tree determinant table. -/
theorem min_weight_block_has_record (H : Exponents 15) (ht : bound ≤ squaredDet H)
    {n : ℕ} (hnlo : 2 ≤ n) (hnhi : n ≤ 5)
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n)
    (hd : ∀ i, A i i = 5) (hs : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hc : ∀ i j, rowColour H (f i) = rowColour H (f j))
    (hconn : (componentSupport A hs).Connected)
    (hw : componentWeight A = (n : ℤ)-1) :
    ∃ r ∈ minimalWeightRecords, r.order = n ∧ (r.weight : ℤ) = componentWeight A ∧
      A.det = algebraMap ℤ Eisenstein r.determinant := by
  obtain ⟨B,hB,hAB⟩ := gram_component_in_unitTreeCatalogue H ht f A hd hs hscale hc hconn hw
  have hBw := hAB.weight_eq (Matrix.ext fun i j => (hs j i).symm)
  have hs' : recorded B = true := by
    interval_cases n
    · exact List.all_eq_true.mp weight_one_records B hB
    · exact List.all_eq_true.mp weight_two_records B hB
    · exact List.all_eq_true.mp weight_three_records B hB
    · exact List.all_eq_true.mp weight_four_records B hB
  have h := List.any_eq_true.mp hs'
  obtain ⟨r,hr,he⟩ := h
  have he' := of_decide_eq_true he
  rw [hBw, exactDet_eq_det, hAB.det_eq] at he'
  exact ⟨r,hr,he'⟩

private def possibleSixDeterminants : List ℤ :=
  [115^3*24^3, 115*550*24^4, 115*551*24^4, 2625*24^5, 2635*24^5, 2640*24^5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem six_det_certificate :
    (assembleDeterminants minimalWeightRecords 6 15 9).all
      (fun d => decide (d ∈ possibleSixDeterminants)) = true := by
  decide +kernel

/-- None of the six-block pure-energy-81 determinant products can be a
third-root Gram determinant. The inert-prime tests use exact parity. -/
theorem six_blocks_energy_eightyone_norm_obstruction
    (z : Eisenstein) (r : Fin 6 → ComponentRecord) (hr : ∀ i, r i ∈ minimalWeightRecords)
    (hv : ∑ i, (r i).order = 15) (hw : ∑ i, (r i).weight = 9) :
    z.norm ≠ 3^15 * ∏ i, (r i).determinant := by
  have hmem := prod_mem_assembleDeterminants minimalWeightRecords r hr hv hw
  have he := of_decide_eq_true (List.all_eq_true.mp six_det_certificate _ hmem)
  simp only [possibleSixDeterminants, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h <;> rw [h]
  · refine fun e => no_odd_five_norm ((3^15 * (115^3*24^3)) / 125) (by decide) 1 z (e.trans ?_)
    decide
  · refine fun e => no_odd_five_norm ((3^15 * (115*550*24^4)) / 125) (by decide) 1 z (e.trans ?_)
    decide
  · refine fun e => no_odd_five_norm ((3^15 * (115*551*24^4)) / 5) (by decide) 0 z (e.trans ?_)
    decide
  · refine fun e => no_odd_two_norm ((3^15 * (2625*24^5)) / (2^15)) (by decide) 7 z (e.trans ?_)
    decide
  · refine fun e => no_odd_five_norm ((3^15 * (2635*24^5)) / 5) (by decide) 0 z (e.trans ?_)
    decide
  · refine fun e => no_odd_five_norm ((3^15 * (2640*24^5)) / 5) (by decide) 0 z (e.trans ?_)
    decide

end Det15
