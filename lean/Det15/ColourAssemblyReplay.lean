import Mathlib.Tactic.IntervalCases
import Det15.OneSided
import Det15.ColourAssemblyData

namespace Det15

/-- Order, weight, independence number, determinant of the associated
(5I+T), and integer upper bound on the largest eigenvalue of (T). -/
abbrev ColourAssemblyDatum := ℕ × ℕ × ℕ × ℕ × ℕ

namespace ColourAssemblyDatum

def order (r : ColourAssemblyDatum) : ℕ := r.1

def weight (r : ColourAssemblyDatum) : ℕ := r.2.1

def independence (r : ColourAssemblyDatum) : ℕ := r.2.2.1

def ratio (r : ColourAssemblyDatum) : ℚ := (r.2.2.2.1 : ℚ) / 5^(ColourAssemblyDatum.order r)

def contribution (r : ColourAssemblyDatum) : ℚ := ((ColourAssemblyDatum.order r) : ℚ) / (5 + r.2.2.2.2)

end ColourAssemblyDatum

private def checkAssembly (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℚ → ℚ → Bool
  | 0, m, _, cap, d, cross =>
    m > cap || (15 : ℚ)^a * d * (15 - cross - m/5)^(15-a) < bound
  | fuel+1, m, budget, cap, d, cross =>
    (m > cap || (15 : ℚ)^a * d * (15 - cross - m/5)^(15-a) < bound) &&
    smallColourFrontier.all (fun r =>
      if (ColourAssemblyDatum.order r) ≤ m && (ColourAssemblyDatum.weight r) ≤ budget && (ColourAssemblyDatum.independence r) ≤ cap then
        checkAssembly a fuel (m-(ColourAssemblyDatum.order r)) (budget-(ColourAssemblyDatum.weight r)) (cap-(ColourAssemblyDatum.independence r))
          (d*(ColourAssemblyDatum.ratio r)) (cross+(ColourAssemblyDatum.contribution r))
      else true)

private theorem checkAssembly_sound (a fuel m budget cap : ℕ) (d cross : ℚ)
    (h : checkAssembly a fuel m budget cap d cross = true) (rows : List ColourAssemblyDatum)
    (hmem : ∀ r ∈ rows, r ∈ smallColourFrontier) (i : ℕ)
    (hlen : rows.length ≤ fuel)
    (hm : (rows.map ColourAssemblyDatum.order).sum + i = m)
    (hb : (rows.map ColourAssemblyDatum.weight).sum ≤ budget)
    (hc : (rows.map ColourAssemblyDatum.independence).sum + i ≤ cap) :
    (15 : ℚ)^a * (d * (rows.map ColourAssemblyDatum.ratio).prod) *
      (15 - (cross + (rows.map ColourAssemblyDatum.contribution).sum) - i/5)^(15-a) < bound := by
  induction fuel generalizing rows m budget cap d cross with
  | zero =>
    have he : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    simp only [List.map_nil, List.sum_nil, zero_add] at hm hc
    have hh : (15 : ℚ)^a * d * (15 - cross - m/5)^(15-a) < bound := by
      simpa [checkAssembly, not_lt_of_ge (hm ▸ hc)] using h
    subst m
    simpa using hh
  | succ fuel ih =>
    cases rows with
    | nil =>
      simp only [List.map_nil, List.sum_nil, zero_add] at hm hc
      simp only [checkAssembly, Bool.and_eq_true] at h
      have hh := h.1
      subst m
      simpa [not_lt_of_ge hc] using hh
    | cons r rows =>
      simp only [checkAssembly, Bool.and_eq_true] at h
      have hs := List.all_eq_true.mp h.2
        r (hmem r (by simp))
      simp only [List.map_cons, List.sum_cons] at hm hb hc
      have hr₁ : (ColourAssemblyDatum.order r) ≤ m := by omega
      have hr₂ : (ColourAssemblyDatum.weight r) ≤ budget := by omega
      have hr₃ : (ColourAssemblyDatum.independence r) ≤ cap := by omega
      have hh : checkAssembly a fuel (m-(ColourAssemblyDatum.order r)) (budget-(ColourAssemblyDatum.weight r)) (cap-(ColourAssemblyDatum.independence r))
          (d*(ColourAssemblyDatum.ratio r)) (cross+(ColourAssemblyDatum.contribution r)) = true := by
        simpa [hr₁, hr₂, hr₃] using hs
      have he := ih _ _ _ _ _ hh rows (fun r hr => hmem r (by simp [hr])) (by simpa using hlen)
        (by omega) (by omega) (by omega)
      simpa [List.map_cons, List.prod_cons, List.sum_cons, mul_assoc, add_assoc] using he

private def colourBudget (a : ℕ) : ℕ := (168 - 3*a*(15-a))/9

private def admitFirstThirteen (r : ColourAssemblyDatum) : Bool :=
  if (ColourAssemblyDatum.order r) ≤ 13 && (ColourAssemblyDatum.weight r) ≤ 10 && (ColourAssemblyDatum.independence r) ≤ 9 then
    checkAssembly 13 12 (13-(ColourAssemblyDatum.order r)) (10-(ColourAssemblyDatum.weight r)) (9-(ColourAssemblyDatum.independence r)) (ColourAssemblyDatum.ratio r) (ColourAssemblyDatum.contribution r)
  else true

private theorem frontier_length : smallColourFrontier.length = 91 := by decide +kernel

private def frontierAt (i : Fin 91) : ColourAssemblyDatum :=
  smallColourFrontier[i.val]'(by rw [frontier_length]; exact i.isLt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem thirteen_first_checked (j : Fin 91) : admitFirstThirteen (frontierAt j) = true := by
  fin_cases j <;> decide +kernel

private theorem thirteen_checked : checkAssembly 13 13 13 (colourBudget 13) 9 1 0 = true := by
  rw [checkAssembly, Bool.and_eq_true]
  refine ⟨by decide, ?_⟩
  apply List.all_eq_true.mpr
  intro r hr
  have hstep :
      (if (ColourAssemblyDatum.order r) ≤ 13 && (ColourAssemblyDatum.weight r) ≤ colourBudget 13 && (ColourAssemblyDatum.independence r) ≤ 9 then
        checkAssembly 13 12 (13 - (ColourAssemblyDatum.order r)) (colourBudget 13 - (ColourAssemblyDatum.weight r)) (9 - (ColourAssemblyDatum.independence r))
          ((1 : ℚ) * (ColourAssemblyDatum.ratio r)) ((0 : ℚ) + (ColourAssemblyDatum.contribution r))
      else true) = true := by
    rw [show colourBudget 13 = 10 by decide, one_mul, zero_add]
    change admitFirstThirteen r = true
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    exact thirteen_first_checked ⟨j, by rwa [frontier_length] at hj⟩
  exact hstep

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem smallColourAssembly_check (a : ℕ) (hlo : 11 ≤ a) (hhi : a ≤ 13) :
    checkAssembly a a a (colourBudget a) 9 1 0 = true := by
  interval_cases a
  · decide +kernel
  · decide +kernel
  · exact thirteen_checked

private theorem smallColourFrontier_has_positive_order : ∀ r ∈ smallColourFrontier, 1 ≤ (ColourAssemblyDatum.order r) := by
  have h : smallColourFrontier.all (fun r => 1 ≤ (ColourAssemblyDatum.order r)) = true := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

private theorem frontier_length_le (rows : List ColourAssemblyDatum)
    (hmem : ∀ r ∈ rows, r ∈ smallColourFrontier) :
    rows.length ≤ (rows.map ColourAssemblyDatum.order).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have hr := smallColourFrontier_has_positive_order r (hmem r (by simp))
    have hh := ih (fun r hr => hmem r (by simp [hr]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- The exact rational one-sided determinant certificates for orders 11–13.
An assembly must lie in the supplied numerical frontier and satisfy the vertex,
energy and independence budgets. The frontier's coverage by actual Gram
components is a separate hypothesis. -/
theorem small_colour_frontier_assembly_bound (a : ℕ) (hlo : 11 ≤ a) (hhi : a ≤ 13)
    (rows : List ColourAssemblyDatum) (hmem : ∀ r ∈ rows, r ∈ smallColourFrontier)
    (i : ℕ) (hm : (rows.map ColourAssemblyDatum.order).sum + i = a)
    (hb : (rows.map ColourAssemblyDatum.weight).sum ≤ (168 - 3*a*(15-a))/9)
    (hc : (rows.map ColourAssemblyDatum.independence).sum + i ≤ 9) :
    (15 : ℚ)^a * (rows.map ColourAssemblyDatum.ratio).prod *
      (15 - (rows.map ColourAssemblyDatum.contribution).sum - i/5)^(15-a) < bound := by
  have hn := frontier_length_le rows hmem
  simpa using checkAssembly_sound a a a (colourBudget a) 9 1 0
    (smallColourAssembly_check a hlo hhi) rows hmem i (by omega) hm hb hc


open scoped Matrix ComplexOrder

/-- Apply the numerical frontier to a complex Gram assembled from its
majority blocks. The caller supplies the profile bounds and the spectral
penalty computed from those blocks. -/
theorem small_colour_assembly_excludes_threshold
    {ι n : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (A : ∀ i, Matrix (m i) (m i) ℂ) (B : Matrix (Sigma m) n ℂ) (C : Matrix n n ℂ)
    (hG : (Matrix.fromBlocks (Matrix.blockDiagonal' A) B Bᴴ C).PosDef)
    (hA : ∀ i, (A i).PosDef) (l : ι → ℝ) (hl : ∀ i, 15 ≤ l i)
    (hup : ∀ i, ((l i : ℂ) • 1 - A i).PosSemidef)
    (hd : ∀ j, (C j j).re = 15) (hb : ∀ i j, 3 ≤ Complex.normSq (B i j))
    (a : ℕ) (hlo : 11 ≤ a) (hhi : a ≤ 13) (hn : Fintype.card n = 15-a)
    (hmajority : Fintype.card (Sigma m) = a)
    (rows : List ColourAssemblyDatum) (hmem : ∀ r ∈ rows, r ∈ smallColourFrontier)
    (i : ℕ) (hsize : (rows.map ColourAssemblyDatum.order).sum + i = a)
    (hweight : (rows.map ColourAssemblyDatum.weight).sum ≤ (168 - 3*a*(15-a))/9)
    (hindep : (rows.map ColourAssemblyDatum.independence).sum + i ≤ 9)
    (hprod : (Matrix.blockDiagonal' A).det.re ≤
      (15 : ℝ)^a * (((rows.map ColourAssemblyDatum.ratio).prod : ℚ) : ℝ))
    (hpenalty : (∑ j : Sigma m, (3 : ℝ) / l j.1) =
      (((rows.map ColourAssemblyDatum.contribution).sum + (i : ℚ)/5 : ℚ) : ℝ)) :
    (Matrix.fromBlocks (Matrix.blockDiagonal' A) B Bᴴ C).det.re < (bound : ℝ) := by
  let t := 15 - (((rows.map ColourAssemblyDatum.contribution).sum + (i : ℚ)/5 : ℚ) : ℝ)
  have hn' := small_colour_frontier_assembly_bound a hlo hhi rows hmem i hsize hweight hindep
  have hb' := (Rat.cast_lt (K := ℝ)).mpr hn'
  push_cast at hb'
  have hh := det_le_block_schur A B C hG hA l (fun i => by linarith [hl i]) hup 15 3 hd hb
  rw [hpenalty, hn] at hh
  change _ ≤ (Matrix.blockDiagonal' A).det.re * t^(15-a) at hh
  have ht : 0 ≤ t := by
    have hsingle (j : Sigma m) : (3 : ℝ) / l j.1 ≤ 1/5 :=
      (div_le_iff₀ (show 0 < l j.1 by linarith [hl j.1])).mpr (by linarith [hl j.1])
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Sigma m))) (fun j _ => hsingle j)
    rw [hpenalty, Finset.sum_const, Finset.card_univ, hmajority, nsmul_eq_mul] at hs
    have hhi' : (a : ℝ) ≤ 13 := by exact_mod_cast hhi
    dsimp only [t]
    linarith
  have hbound := hh.trans (mul_le_mul_of_nonneg_right hprod (pow_nonneg ht _))
  exact hbound.trans_lt (by
    dsimp only [t]
    push_cast
    convert hb' using 2
    ring)

end Det15
