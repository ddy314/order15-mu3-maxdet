import Det15.ColourSmall
import Det15.MatchingBranch

namespace Det15

open Finset
open scoped Matrix

/-- Once order thirteen has been excluded on both sides, the colour types
agree: both sides are pure, or both have one minority vertex. -/
theorem competitive_pure_or_single_minority_both (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (hr : ∀ c, (colourFibre H c).card ≠ 13)
    (hc : ∀ c, (colourFibre (adjointExponents H) c).card ≠ 13) :
    (PureRows H ∧ PureRows (adjointExponents H)) ∨
      ((∃ h c, SingleMinority H h c) ∧ (∃ h c, SingleMinority (adjointExponents H) h c)) := by
  have ht' : bound ≤ squaredDet (adjointExponents H) := by rwa [squaredDet_adjointExponents]
  have hcases (K : Exponents 15) (hk : bound ≤ squaredDet K)
      (h : ∀ c, (colourFibre K c).card ≠ 13) :
      (∃ a c, SingleMinority K a c) ∨ PureRows K := by
    rcases competitive_colour_fibre_cases K hk with ⟨c, hsize⟩ | he
    · exact (h c hsize).elim
    · exact he
  rcases hcases H ht hr with hmix | hp <;>
    rcases hcases (adjointExponents H) ht' hc with hmix' | hp'
  · exact Or.inr ⟨hmix, hmix'⟩
  · obtain ⟨h, c, hm⟩ := hmix
    have hh := single_minority_energy_residue H h c hm
    have hdiv := pure_energy_dvd_nine (adjointExponents H) hp'
    rw [energy_adjoint] at hdiv
    omega
  · obtain ⟨h, c, hm⟩ := hmix'
    have hh := single_minority_energy_residue (adjointExponents H) h c hm
    rw [energy_adjoint] at hh
    have hdiv := pure_energy_dvd_nine H hp
    omega
  · exact Or.inl ⟨hp, hp'⟩

/-- A nonsingular union covering at least seven vertices, together with a row
isolate, limits the opposite majority support to at most one isolate. -/
theorem majority_opposite_isolates_le_one_of_full_rank (H : Exponents 15)
    (u r : Finset (Fin 15)) {h h' i₀ : Fin 15}
    (hu₇ : 7 ≤ u.card) (hh : h ∉ u) (hh' : h' ∉ r)
    (hu : ∀ i ∈ u, ∀ k, k ∉ u → k ≠ h → rowGram H i k = 0)
    (hrow : ∀ k, k ≠ i₀ → k ≠ h → rowGram H i₀ k = 0)
    (hcol : ∀ j ∈ r, ∀ k, k ≠ j → k ≠ h' → columnGram H k j = 0)
    (hfull : (((rowGram H).map toComplex).submatrix (fun i : u => i.val) (fun j : u => j.val) -
      (15 : ℂ) • 1).rank = u.card) :
    r.card ≤ 1 := by
  classical
  by_contra! hr
  have hr' : r.Nonempty := card_pos.mp (by omega)
  have hb := hub_isolates_frame_bound H u r hh hh' hr' hu hrow hcol
  dsimp only at hb
  rw [hfull, Nat.sub_self, zero_add, Nat.mul_one] at hb
  have hl := Nat.mul_le_mul (show 8 ≤ u.card + 1 by omega) (show 2 ≤ r.card by omega)
  omega

end Det15
