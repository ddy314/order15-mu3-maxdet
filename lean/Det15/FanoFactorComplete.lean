import Det15.FastFanoReplay
import Det15.Results

namespace Det15

open Finset

private def witnessChunk (k : ℕ) : List FanoFactorWitness :=
  (fanoFactorWitnesses.drop (15 * k)).take 15

set_option maxRecDepth 8192 in
private theorem mem_witnessChunk_of_mem {w : FanoFactorWitness} (hw : w ∈ fanoFactorWitnesses) :
    ∃ k < 10, w ∈ witnessChunk k := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw
  have hlen : fanoFactorWitnesses.length = 141 := by decide +kernel
  refine ⟨idx / 15, by omega, ?_⟩
  rw [witnessChunk, List.mem_take_iff_getElem]
  refine ⟨idx % 15, ?_, ?_⟩
  · have hdrop : (fanoFactorWitnesses.drop (15 * (idx / 15))).length =
        fanoFactorWitnesses.length - 15 * (idx / 15) := List.length_drop ..
    omega
  · rw [List.getElem_drop]
    congr 1
    omega

private def witnessSlice (chunk offset : ℕ) : List FanoFactorWitness :=
  ((witnessChunk chunk).drop (3 * offset)).take 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witnessSlice_valid (chunk offset : ℕ) (hc : chunk < 10) (ho : offset < 5) :
    (witnessSlice chunk offset).all FanoFactorWitness.check = true := by
  interval_cases chunk <;> interval_cases offset <;> decide +kernel

private theorem witnessChunk_valid (k : ℕ) (hk : k < 10) :
    (witnessChunk k).all FanoFactorWitness.check = true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw
  have hlen : (witnessChunk k).length ≤ 15 := List.length_take_le ..
  have hmem : (witnessChunk k)[idx] ∈ witnessSlice k (idx / 3) := by
    rw [witnessSlice, List.mem_take_iff_getElem]
    refine ⟨idx % 3, ?_, ?_⟩
    · rw [List.length_drop]
      omega
    · rw [List.getElem_drop]
      congr 1
      omega
  exact List.all_eq_true.mp (witnessSlice_valid k (idx / 3) hk (by omega)) _ hmem

private theorem fanoWitnesses_valid :
    ∀ w ∈ fanoFactorWitnesses, w.check = true := by
  intro w hw
  obtain ⟨k, hk, hmem⟩ := mem_witnessChunk_of_mem hw
  exact List.all_eq_true.mp (witnessChunk_valid k hk) w hmem

/-- Every factor of the canonical friendship Gram is monomially equivalent
to one of the nine canonical representatives. -/
theorem friendship_factor_complete {H : Exponents 15} (hH : rowGram H = friendshipGram) :
    ∃ r : Fin 9, MonomialEquivalent H (representatives r) := by
  obtain ⟨K,hHK,hK⟩ := friendship_factor_paired hH
  obtain ⟨B,hKB,hB⟩ := hK.exists_fano_paired_blocks
  obtain ⟨w,hw,he⟩ := fastFanoWitness_for_paired_blocks hB
  have htable : B = decodeFanoTable w.table := by
    rw [he]
    exact funext fun i => funext fun j => (decode_encodeFanoTable B i j).symm
  rw [htable] at hKB
  exact ⟨w.representative, fano_monomial_trans (fano_monomial_trans hHK hKB)
    (fano_monomial_symm (w.sound (fanoWitnesses_valid w hw)))⟩

private theorem monomialEquivalent_conjugate {n : ℕ} {H K : Exponents n}
    (h : MonomialEquivalent H K) :
    MonomialEquivalent (conjugateExponents H) (conjugateExponents K) := by
  obtain ⟨p, q, r, c, he⟩ := h
  refine ⟨p, q, fun i => -r i, fun j => -c j, fun i j => ?_⟩
  simp only [conjugateExponents, he]
  abel

/-- Every order-15 third-root matrix of energy 105 attaining `B` is monomially
equivalent to one of the eighteen explicit representatives. -/
theorem attaining_105_complete (H : Exponents 15) (hq : energy H = 105)
    (ht : squaredDet H = bound) :
    ∃ r : Fin 9 × Bool, MonomialEquivalent H (attainingMatrices r) := by
  obtain ⟨K, b, hK, hHK⟩ := attaining_105_paired H hq ht
  obtain ⟨r, hKr⟩ := friendship_factor_complete hK.row_gram
  cases b
  · exact ⟨(r, false), fano_monomial_trans hHK hKr⟩
  · exact ⟨(r, true), fano_monomial_trans hHK (monomialEquivalent_conjugate hKr)⟩

end Det15
