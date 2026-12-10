import Det15.FanoFactorCertificateCore
import Det15.OrthogonalCapacity

namespace Det15

open OrthogonalCapacity

/-- A row and its two packed forms. The code uses seven base-nine digits. -/
structure PackedFanoChoice where
  code : ℕ
  direct : PackedPhaseRow
  crossed : PackedPhaseRow
  deriving DecidableEq

/-- Construct a literal row certificate from its code and six bit masks. -/
def mkPackedFanoChoice (n a b c d e f : ℕ) : PackedFanoChoice :=
  ⟨n, packedPhaseRowOfMasks a b c, packedPhaseRowOfMasks d e f⟩

/-- Verify that both packed forms come from the encoded row. -/
def PackedFanoChoice.valid (r : PackedFanoChoice) : Bool :=
  let a := decodeFanoRow (fanoRowOfCode r.code)
  decide (r.direct = packPhaseRow (pairedExponentRow a false) ∧
    r.crossed = packPhaseRow (pairedExponentRow a true))

def PackedFanoChoice.compatible (a b : PackedFanoChoice) : Bool :=
  packedOrthogonalityTest a.direct b.direct &&
    packedOrthogonalityTest a.direct b.crossed

private theorem PackedFanoChoice.compatible_of_inner (a b : PackedFanoChoice)
    (ha : a.valid = true) (hb : b.valid = true)
    (h : ∀ c : Bool, pairedInner (decodeFanoRow (fanoRowOfCode a.code))
      (decodeFanoRow (fanoRowOfCode b.code)) c = -1) :
    a.compatible b = true := by
  unfold PackedFanoChoice.valid at ha hb
  obtain ⟨ha₀,_⟩ := of_decide_eq_true ha
  obtain ⟨hb₀,hb₁⟩ := of_decide_eq_true hb
  unfold PackedFanoChoice.compatible
  rw [ha₀,hb₀,hb₁, Bool.and_eq_true]
  refine ⟨(packedOrthogonalityTest_correct _ _).mpr ?_, (packedOrthogonalityTest_correct _ _).mpr ?_⟩
  all_goals
    unfold OrthogonalRows
    rw [pairedExponentRows_inner, h, neg_add_cancel]

/-- A single search step on a prepared row list. -/
def packedFanoExtensions (choices : List PackedFanoChoice)
    (prev : List PackedFanoChoice) : List PackedFanoChoice :=
  choices.filter (fun r => prev.all (r.compatible ·))

/-- Visit the remaining rows of the prepared catalogue, returning row-code tables. -/
def visitPackedFanoRows (choices : Fin 7 → List PackedFanoChoice) :
    List (Fin 7) → List PackedFanoChoice → List (List ℕ)
  | [], prev => [prev.map PackedFanoChoice.code]
  | i :: next, prev =>
    (packedFanoExtensions (choices i) prev).flatMap fun r =>
      visitPackedFanoRows choices next (prev ++ [r])

/-- Explicit data for the packed row catalogues covers the unrestricted row generator. -/
def packedFanoChoiceCheck (choices : List PackedFanoChoice) (i : Fin 7) : Bool :=
  decide (choices.map (fun r => fanoRowOfCode r.code) = fanoRowOptions i) &&
    choices.all PackedFanoChoice.valid

private theorem visitPackedFanoRows_complete
    {B : Fin 7 → Fin 7 → Phase × Phase} (h : FanoPairedBlocks B)
    (choices : Fin 7 → List PackedFanoChoice) (w : Fin 7 → PackedFanoChoice)
    (hw : ∀ i, w i ∈ choices i) (hv : ∀ i, (w i).valid = true)
    (hd : ∀ i, fanoRowOfCode (w i).code = encodeFanoRow (B i))
    (rest prev : List (Fin 7)) (hn : (prev ++ rest).Nodup) :
    (prev ++ rest).map (fun i => (w i).code) ∈ visitPackedFanoRows choices rest (prev.map w) := by
  induction rest generalizing prev with
  | nil => simp [visitPackedFanoRows, Function.comp_def]
  | cons i rest ih =>
    apply List.mem_flatMap.mpr
    refine ⟨w i,List.mem_filter.mpr ⟨hw i,?_⟩,?_⟩
    · apply List.all_eq_true.mpr
      intro b hb
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
      have hik : i ≠ k := fun he => (List.nodup_append.mp hn).2.2 k hk i (by simp) he.symm
      apply PackedFanoChoice.compatible_of_inner _ _ (hv i) (hv k)
      intro c
      rw [hd, hd, funext (decode_encodeFanoRow (B i)), funext (decode_encodeFanoRow (B k))]
      exact h.inner i k hik c
    · have hh := ih (prev ++ [i]) (by simpa [List.append_assoc] using hn)
      simpa [List.append_assoc] using hh

/-- Membership of every valid normalized table in the packed search. -/
theorem FanoPairedBlocks.mem_packed_search {B : Fin 7 → Fin 7 → Phase × Phase}
    (h : FanoPairedBlocks B) (choices : Fin 7 → List PackedFanoChoice)
    (hc : ∀ i, packedFanoChoiceCheck (choices i) i = true) :
    ∃ t ∈ visitPackedFanoRows choices (List.finRange 7) [],
      encodeFanoTable B = t.map fanoRowOfCode := by
  have hw (i : Fin 7) :
      ∃ r ∈ choices i, fanoRowOfCode r.code = encodeFanoRow (B i) ∧ r.valid = true := by
    have hci := hc i
    simp only [packedFanoChoiceCheck, Bool.and_eq_true] at hci
    obtain ⟨he,hv⟩ := hci
    have hmem := h.row_mem i
    rw [← of_decide_eq_true he] at hmem
    obtain ⟨r,hr,hs⟩ := List.mem_map.mp hmem
    exact ⟨r,hr,hs,List.all_eq_true.mp hv r hr⟩
  choose w hw hd hv using hw
  let t := (List.finRange 7).map (fun i => (w i).code)
  refine ⟨t,visitPackedFanoRows_complete h choices w hw hv hd _ [] (List.nodup_finRange 7),?_⟩
  simp only [t, encodeFanoTable, List.map_map]
  exact List.map_congr_left (fun i _ => (hd i).symm)

/-- All final row-code tables are compared with the stored monomial witnesses. -/
def packedFanoCoverageCheck (choices : Fin 7 → List PackedFanoChoice) (data : List FanoFactorWitness) : Bool :=
  (visitPackedFanoRows choices (List.finRange 7) []).all (fun t => data.any (fun w => w.rowCodes == t))

/-- A verified packed replay exhausts all factors of the canonical friendship Gram. -/
theorem friendship_factor_complete_of_packed (choices : Fin 7 → List PackedFanoChoice)
    (data : List FanoFactorWitness) (hchoices : ∀ i, packedFanoChoiceCheck (choices i) i = true)
    (hcover : packedFanoCoverageCheck choices data = true)
    (hvalid : ∀ w ∈ data, w.check = true)
    {H : Exponents 15} (hH : rowGram H = friendshipGram) :
    ∃ r : Fin 9, MonomialEquivalent H (representatives r) := by
  obtain ⟨K,hHK,hK⟩ := friendship_factor_paired hH
  obtain ⟨B,hKB,hB⟩ := hK.exists_fano_paired_blocks
  obtain ⟨t,ht,he⟩ := hB.mem_packed_search choices hchoices
  obtain ⟨w,hw,hw'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcover t ht)
  have ht' : w.rowCodes = t := beq_iff_eq.mp hw'
  have htable : B = decodeFanoTable w.table := by
    rw [FanoFactorWitness.table, ht', ← he]
    exact funext fun i => funext fun j => (decode_encodeFanoTable B i j).symm
  rw [htable] at hKB
  exact ⟨w.representative, fano_monomial_trans (fano_monomial_trans hHK hKB)
    (fano_monomial_symm (w.sound (hvalid w hw)))⟩

end Det15
