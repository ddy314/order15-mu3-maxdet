import Det15.FastFanoReplay
import Det15.CapacityReplayData

namespace Det15.OrthogonalCapacity

open private PackedRow.zero PackedRow.one PackedRow.two pack popcount15 popcount15_eq packedTest
  packedAdj packedAdd packedScore tripleTest normalTripleScore balanceProfiles packedRowsFor
  compactCandidates selectedCandidates permittedEdge finishCheck secondCheck sortedMask cellMask sameNext
  from Det15.OrthogonalCapacity

private def fastCount (n : ℕ) : ℕ := popcount15Fast (n % 32768)

private theorem fastCount_eq (n : ℕ) : fastCount n = popcount15 n := by
  rw [fastCount, popcount15Fast_eq _ (Nat.mod_lt _ (by decide)), popcount15_eq]
  congr 1
  funext j
  change (n % 2^15).testBit j.val = n.testBit j.val
  rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]

private def fastTest (u v : PackedPhaseRow) : Bool :=
  fastCount (((PackedRow.zero u) &&& (PackedRow.zero v)) ||| ((PackedRow.one u) &&& (PackedRow.one v)) ||| ((PackedRow.two u) &&& (PackedRow.two v))) == 5 &&
  fastCount (((PackedRow.one u) &&& (PackedRow.zero v)) ||| ((PackedRow.two u) &&& (PackedRow.one v)) ||| ((PackedRow.zero u) &&& (PackedRow.two v))) == 5

private theorem fastTest_eq (u v : PackedPhaseRow) : fastTest u v = packedTest u v := by
  simp only [fastTest, packedTest, fastCount_eq]

private def fastAdj (u v : PackedPhaseRow) : Bool := fastTest u v && fastTest v u

private theorem fastAdj_eq (u v : PackedPhaseRow) : fastAdj u v = packedAdj u v := by
  simp only [fastAdj, packedAdj, fastTest_eq]

private def fastTriple (t : Fin 5) (u v w : PackedPhaseRow) : Bool :=
  let z := packedAdd u (packedAdd v w)
  let a := fastCount (PackedRow.zero z)
  let b := fastCount (PackedRow.one z)
  let c := fastCount (PackedRow.two z)
  a*a + b*b + c*c <= normalTripleScore t

private theorem fastTriple_eq (t : Fin 5) (u v w : PackedPhaseRow) :
    fastTriple t u v w = tripleTest t u v w := by
  simp only [fastTriple, tripleTest, packedScore, fastCount_eq, pow_two]

private def phaseProfile (x y : ℕ) : Phase → ℕ := ![x,y,5-x-y]

private def profileKeys : List (ℕ × ℕ) :=
  (List.range 6).flatMap fun x => (List.range (6-x)).map fun y => (x,y)

private theorem profileKeys_eq :
    profileKeys.map (fun p => phaseProfile p.1 p.2) = balanceProfiles := by
  rfl

private def selectProfile (t : Fin 5) (p : ℕ × ℕ) : List PackedPhaseRow :=
  let a := pack (0 : PhaseRow)
  let b := pack second
  let c := pack (third t)
  (packedRowsFor (phaseProfile p.1 p.2)).filter fun w =>
    fastAdj w c && fastTriple t a b w && fastTriple t a c w && fastTriple t b c w

private theorem selected_eq (t : Fin 5) :
    profileKeys.flatMap (selectProfile t) = selectedCandidates t := by
  simp only [selectedCandidates, compactCandidates, List.filter_filter,
    List.filter_flatMap, ← profileKeys_eq, List.flatMap_map]
  congr 1
  funext p
  simp only [selectProfile, fastAdj_eq, fastTriple_eq]
  congr 1
  funext w
  ac_rfl

private def fastEdge (t : Fin 5) (u v : PackedPhaseRow) : Bool :=
  fastAdj u v &&
    fastTriple t (pack (0 : PhaseRow)) u v &&
    fastTriple t (pack second) u v &&
    fastTriple t (pack (third t)) u v

private theorem fastEdge_eq (t : Fin 5) (u v : PackedPhaseRow) :
    fastEdge t u v = permittedEdge t u v := by
  simp only [fastEdge, permittedEdge, fastAdj_eq, fastTriple_eq]

private def checkLeaf (t : Fin 5) (l : List PackedPhaseRow) : Bool :=
  l.length < 5 || CliqueSearch.noClique (fastEdge t) 5 l

private def checkRoot (t : Fin 5) (pool : List PackedPhaseRow) (first : PackedPhaseRow) : Bool :=
  let neighbors := pool.filter (fastEdge t first)
  let mask := cellMask t &&& sameNext first
  (neighbors.filter (sortedMask mask)).all fun second =>
    checkLeaf t (neighbors.filter (fastEdge t second))

private theorem checkRoot_eq (t : Fin 5) (pool : List PackedPhaseRow) (first : PackedPhaseRow) :
    checkRoot t pool first = secondCheck t first (pool.filter (permittedEdge t first)) := by
  simp only [checkRoot, secondCheck, checkLeaf, finishCheck,
    show fastEdge t = permittedEdge t from funext (fun u => funext (fastEdge_eq t u))]

/-- The replay can use independently generated pools, provided the verifier checks their coverage. -/
private theorem reducedCaseCheck_of_pool (t : Fin 5) (pool : List PackedPhaseRow)
    (hpool : pool = selectedCandidates t)
    (hroots : (pool.filter (sortedMask (cellMask t))).all (checkRoot t pool) = true) :
    reducedCaseCheck t = true := by
  rw [hpool] at hroots
  have he : checkRoot t (selectedCandidates t) =
      fun u => secondCheck t u ((selectedCandidates t).filter (permittedEdge t u)) :=
    funext (checkRoot_eq t (selectedCandidates t))
  simpa only [reducedCaseCheck, he] using hroots


private theorem profileKeys_length : profileKeys.length = 21 := by decide

private def keyAt (i : Fin 21) : ℕ × ℕ :=
  profileKeys[i.val]'(by rw [profileKeys_length]; exact i.isLt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem fourth_profile_checked (i : Fin 21) :
    fourthCapacityPool i.val = selectProfile 4 (keyAt i) := by
  fin_cases i <;> decide +kernel

private def fourthPool : List PackedPhaseRow :=
  (List.finRange 21).flatMap fun i => fourthCapacityPool i.val

private theorem fourthPool_eq : fourthPool = selectedCandidates 4 := by
  rw [← selected_eq]
  have h : (List.finRange 21).map keyAt = profileKeys := by decide +kernel
  conv_rhs => rw [← h, List.flatMap_map]
  exact List.flatMap_congr (fun i _ => fourth_profile_checked i)

private def fourthRoots : List PackedPhaseRow := fourthPool.filter (sortedMask (cellMask 4))

private def fourthChunk (k : ℕ) : Bool :=
  ((fourthRoots.drop (3 * k)).take 3).all (checkRoot 4 fourthPool)


set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fourth_chunks (k : ℕ) (hk : k < 27) : fourthChunk k = true := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 16384 in
private theorem fourth_roots_length : fourthRoots.length = 81 := by decide +kernel

/-- The normalized type indexed by four has no seven-row suffix after the
maximal triple and two stabilizer reductions. -/
theorem reducedCaseCheck_four : reducedCaseCheck 4 = true := by
  apply reducedCaseCheck_of_pool 4 fourthPool fourthPool_eq
  change fourthRoots.all (checkRoot 4 fourthPool) = true
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hr
  have hlen := fourth_roots_length
  have hm : r ∈ (fourthRoots.drop (3 * (i / 3))).take 3 := by
    rw [List.mem_take_iff_getElem]
    refine ⟨i % 3, ?_, ?_⟩
    · rw [List.length_drop]
      omega
    · rw [List.getElem_drop]
      calc
        _ = fourthRoots[i] := by congr 1; exact Nat.div_add_mod i 3
        _ = r := he
  exact List.all_eq_true.mp (fourth_chunks (i / 3) (by omega)) r hm


/-- After the type-four replay, only types one through three are needed for
the upper bound on the size of an orthogonal row family. -/
theorem no_orthogonal_ten_of_reducedCases123
    (h1 : reducedCaseCheck 1 = true) (h2 : reducedCaseCheck 2 = true)
    (h3 : reducedCaseCheck 3 = true)
    (H : Fin 10 → PhaseRow) (hH : Pairwise fun i j => OrthogonalRows (H i) (H j)) :
    False := by
  apply no_orthogonal_ten_of_reducedCaseCheck _ H hH
  intro t ht
  fin_cases t
  · exact (ht rfl).elim
  · exact h1
  · exact h2
  · exact h3
  · exact reducedCaseCheck_four


/-- The original capacity problem now reduces to the first three of the four
nonzero reduced cases. -/
theorem orthogonal_rows_card_le_nine_of_reducedCases123
    (h1 : reducedCaseCheck 1 = true) (h2 : reducedCaseCheck 2 = true)
    (h3 : reducedCaseCheck 3 = true)
    (H : Exponents 15) (s : Finset (Fin 15))
    (horth : (s : Set (Fin 15)).Pairwise (fun i j => rowGram H i j = 0)) : s.card ≤ 9 := by
  by_contra! h
  have hc : Fintype.card (Fin 10) ≤ s.card := by simp; omega
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset hc
  apply no_orthogonal_ten_of_reducedCases123 h1 h2 h3 (fun i j => H (e i) j)
  intro i j hij
  change (∑ k, root (H (e i) k - H (e j) k)) = 0
  rw [← rowGram_apply]
  exact horth (he ⟨i,rfl⟩) (he ⟨j,rfl⟩) (e.injective.ne hij)

end Det15.OrthogonalCapacity
