import Det15.Colours

namespace Det15

open Finset

private def candidateLabel (a b : ℕ) : Eisenstein :=
  let c := 15 - (a + b)
  ⟨((a : ℤ) - c) / 3, ((b : ℤ) - c) / 3⟩

private def validCounts (a b : ℕ) : Bool :=
  let c := 15 - (a + b)
  decide (a + b ≤ 15 ∧ (a : ℤ) % 3 = (c : ℤ) % 3 ∧
    (b : ℤ) % 3 = (c : ℤ) % 3 ∧ ¬(a = 5 ∧ b = 5))

/-- The nonzero normalized Eisenstein labels obtained from the 15 entry differences. -/
def componentLabels : List Eisenstein :=
  ((List.range 16).flatMap fun a => (List.range 16).filterMap fun b =>
    if validCounts a b then some (candidateLabel a b) else none).eraseDups

theorem componentLabels_count : componentLabels.length = 45 := by decide

theorem componentLabels_norms :
    (componentLabels.map fun z => z.norm).eraseDups.toFinset = {1, 3, 4, 7, 9, 13, 16, 25} := by
  decide +kernel

/-- Labels of the two-vertex components with `ρ > B / 15^15`. The test
uses the integer numerator and denominator of `ρ = (25 - N(z)) / 25`. -/
def largeDetEdgeLabels : List Eisenstein := componentLabels.filter fun z =>
  decide (25 * bound < (25 - z.norm) * 15^15)

theorem largeDetEdgeLabels_count : largeDetEdgeLabels.length = 33 := by decide +kernel

theorem largeDetEdgeLabels_norms :
    (largeDetEdgeLabels.map fun z => z.norm).toFinset = {1, 3, 4, 7, 9} := by decide +kernel

theorem edgeComponent_det (z : Eisenstein) :
    (!![5, z; star z, 5] : Matrix (Fin 2) (Fin 2) Eisenstein).det =
      algebraMap ℤ Eisenstein (25 - z.norm) := by
  rw [Matrix.det_fin_two, map_sub, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rfl

theorem mem_largeDetEdgeLabels (z : Eisenstein) : z ∈ largeDetEdgeLabels ↔
    z ∈ componentLabels ∧ 25 * bound < (25 - z.norm) * 15^15 := by
  simp [largeDetEdgeLabels]

private def reCoord : Eisenstein →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def imCoord : Eisenstein →+ ℤ where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem root_reCoord (e : Phase) :
    reCoord (root e) = (if e = 0 then 1 else 0) - (if e = 2 then 1 else 0) := by
  fin_cases e <;> rfl

private theorem root_imCoord (e : Phase) :
    imCoord (root e) = (if e = 1 then 1 else 0) - (if e = 2 then 1 else 0) := by
  fin_cases e <;> rfl

theorem gram_label_mem (H : Exponents 15) (i j : Fin 15)
    (hcolour : rowColour H i = rowColour H j) (hne : rowGram H i j ≠ 0) :
    ∃ z ∈ componentLabels, rowGram H i j = 3 * z := by
  let e := fun k => H i k - H j k
  let N := fun (p : Phase) => (univ.filter fun k => e k = p).card
  have hcount : N 0 + N 1 + N 2 = 15 := by
    have he (p : Phase) : (if p = 0 then 1 else 0) + (if p = 1 then 1 else 0) +
        (if p = 2 then 1 else 0) = (1 : ℕ) := by fin_cases p <;> rfl
    change _ = _
    simp only [N, card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    simp [he]
  let g := rowGram H i j
  have hre : g.re = (N 0 : ℤ) - N 2 := by
    change reCoord (rowGram H i j) = _
    simp only [rowGram_apply, map_sum, root_reCoord, sum_sub_distrib, N, card_filter, e]
    simp
  have him : g.im = (N 1 : ℤ) - N 2 := by
    change imCoord (rowGram H i j) = _
    simp only [rowGram_apply, map_sum, root_imCoord, sum_sub_distrib, N, card_filter, e]
    simp
  obtain ⟨z, hz⟩ := (gram_colour_arithmetic H (by decide) i j).1 hcolour
  change g = _ at hz
  have hzr := congrArg QuadraticAlgebra.re hz
  have hzi := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat, mul_zero, zero_mul, add_zero] at hzr hzi
  have hc : 15 - (N 0 + N 1) = N 2 := by omega
  have hvalid : validCounts (N 0) (N 1) = true := by
    unfold validCounts
    rw [hc]
    apply decide_eq_true
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro ⟨ha, hb⟩
    have hN2 : N 2 = 5 := by omega
    apply hne
    change g = 0
    exact QuadraticAlgebra.ext (by simp only [QuadraticAlgebra.re_zero]; omega)
      (by simp only [QuadraticAlgebra.im_zero]; omega)
  have hz' : candidateLabel (N 0) (N 1) = z := by
    apply QuadraticAlgebra.ext <;> simp only [candidateLabel, hc] <;> omega
  refine ⟨z, ?_, hz⟩
  rw [← hz']
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨N 0, List.mem_range.mpr (by omega),
    List.mem_filterMap.mpr ⟨N 1, List.mem_range.mpr (by omega), by simp [hvalid]⟩⟩

/-- The arithmetic energy lower bound after deleting enough edges to leave independence number nine. -/
def colourClassLower (a b c : ℕ) : ℕ :=
  3 * (a*b + a*c + b*c) + 9 * ((a-9) + (b-9) + (c-9))

def colourClassFrontier : List (ℕ × ℕ × ℕ) :=
  [(8,7,0), (9,6,0), (10,5,0), (11,2,2), (11,3,1), (11,4,0),
   (12,2,1), (12,3,0), (13,1,1), (13,2,0), (14,1,0), (15,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem sorted_colour_frontier (a b c : ℕ) (hab : b ≤ a) (hbc : c ≤ b)
    (hsum : a+b+c = 15) (hcap : colourClassLower a b c ≤ 168) :
    (a,b,c) ∈ colourClassFrontier := by
  have h : (List.finRange 16).all (fun a => (List.finRange 16).all fun b =>
      (List.finRange 16).all fun c => decide (b.val ≤ a.val → c.val ≤ b.val →
        a.val+b.val+c.val = 15 → colourClassLower a.val b.val c.val ≤ 168 →
        (a.val,b.val,c.val) ∈ colourClassFrontier)) = true := by rfl
  let a' : Fin 16 := ⟨a, by omega⟩
  let b' : Fin 16 := ⟨b, by omega⟩
  let c' : Fin 16 := ⟨c, by omega⟩
  have ha := List.all_eq_true.mp h a' (List.mem_finRange a')
  have hb := List.all_eq_true.mp ha b' (List.mem_finRange b')
  have hc := of_decide_eq_true (List.all_eq_true.mp hb c' (List.mem_finRange c'))
  exact hc hab hbc hsum hcap

end Det15
