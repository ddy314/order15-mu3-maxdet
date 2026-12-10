import Det15.ComponentSearch

namespace Det15

private def chunks {α : Type*} : ℕ → List α → List (List α)
  | 0, xs => [xs]
  | k+1, xs => xs.take 2 :: chunks k (xs.drop 2)

private theorem flatten_chunks {α : Type*} (k : ℕ) (xs : List α) :
    (chunks k xs).flatten = xs := by
  induction k generalizing xs with
  | zero => simp [chunks]
  | succ k ih => simp [chunks, ih, List.take_append_drop]

private def budgetFiveChunks := chunks 16 (componentCatalogueWithBudget 5 3)

private def chunkCounts (l : List (ComponentMatrix 3)) : ℕ × ℕ :=
  let five := extendComponentCatalogue 5 (extendComponentCatalogue 5 l)
  (five.length, (extendComponentCatalogue 5 five).length)

private def expectedCounts : List (ℕ × ℕ) :=
  [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
   (192,60), (12,0), (24,0), (0,0), (24,0), (12,0), (0,0), (192,60)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Check each chunk separately to bound the kernel's peak memory use. -/
private theorem checkedCounts : budgetFiveChunks.map chunkCounts = expectedCounts := by
  have h (i : ℕ) (hi : i < 17) :
      (budgetFiveChunks.map chunkCounts)[i]! = expectedCounts[i]! := by
    interval_cases i <;> decide +kernel
  apply List.ext_getElem
  · decide +kernel
  · intro i h₁ h₂
    simpa only [getElem!_pos, h₁, h₂] using h i (show i < 17 from h₂)

private theorem extend_flatten {n : ℕ} (b : ℤ) (l : List (List (ComponentMatrix n))) :
    extendComponentCatalogue b l.flatten = (l.map (extendComponentCatalogue b)).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [extendComponentCatalogue, List.flatten_cons, List.map_cons, List.flatMap_append] at ih ⊢
    rw [ih]

private theorem catalogue_four_in_chunks :
    componentCatalogueWithBudget 5 4 =
      (budgetFiveChunks.map (extendComponentCatalogue 5)).flatten := by
  change extendComponentCatalogue 5 (componentCatalogueWithBudget 5 3) = _
  rw [← flatten_chunks 16 (componentCatalogueWithBudget 5 3)]
  exact extend_flatten _ _

private theorem catalogue_five_in_chunks :
    componentCatalogueWithBudget 5 5 =
      (budgetFiveChunks.map (fun l => extendComponentCatalogue 5 (extendComponentCatalogue 5 l))).flatten := by
  change extendComponentCatalogue 5 (componentCatalogueWithBudget 5 4) = _
  rw [catalogue_four_in_chunks, extend_flatten, List.map_map]
  rfl

private theorem catalogue_six_in_chunks :
    componentCatalogueWithBudget 5 6 =
      (budgetFiveChunks.map (fun l => extendComponentCatalogue 5 (extendComponentCatalogue 5
        (extendComponentCatalogue 5 l)))).flatten := by
  change extendComponentCatalogue 5 (componentCatalogueWithBudget 5 5) = _
  rw [catalogue_five_in_chunks, extend_flatten, List.map_map]
  rfl

theorem componentCatalogue_five_weight_five_count :
    (componentCatalogueWithBudget 5 5).length = 456 := by
  have h := congrArg (fun l : List (ℕ × ℕ) => (l.map Prod.fst).sum) checkedCounts
  rw [List.map_map] at h
  rw [catalogue_five_in_chunks, List.length_flatten, List.map_map]
  exact h

theorem componentCatalogue_six_weight_five_count :
    (componentCatalogueWithBudget 5 6).length = 120 := by
  have h := congrArg (fun l : List (ℕ × ℕ) => (l.map Prod.snd).sum) checkedCounts
  rw [List.map_map] at h
  rw [catalogue_six_in_chunks, List.length_flatten, List.map_map]
  exact h

end Det15
