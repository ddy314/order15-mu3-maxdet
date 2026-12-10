import Det15.FanoFactorSearch

namespace Det15

/-- A candidate table and the pair permutations sending a known representative to it. -/
structure FanoFactorWitness where
  rowCodes : List ℕ
  representative : Fin 9
  rows : Fin 7 → Fin 7
  columns : Fin 7 → Fin 7
  rowSwaps : Fin 7 → Bool
  columnSwaps : Fin 7 → Bool

/-- Decode a row as seven base-nine digits, with a pair of ternary phases in each digit. -/
def fanoRowOfCode (n : ℕ) : FanoRow :=
  (List.finRange 7).map fun j =>
    let d := n / 9^j.val % 9
    (Fin.ofNat 3 (d/3), Fin.ofNat 3 d)

def FanoFactorWitness.table (w : FanoFactorWitness) : List FanoRow := w.rowCodes.map fanoRowOfCode

private def permOK (p : Fin 7 → Fin 7) : Bool :=
  (List.finRange 7).all fun i => (List.finRange 7).all fun j => decide (p i = p j → i = j)

private theorem permOK_injective {p : Fin 7 → Fin 7} (h : permOK p = true) :
    Function.Injective p := by
  intro i j he
  exact (checkEntries (fun _ _ => inferInstance) h i j) he

/-- Check the permutations and every entry, including the hub row and column. -/
def FanoFactorWitness.check (w : FanoFactorWitness) : Bool :=
  permOK w.rows && permOK w.columns &&
  (List.finRange 15).all fun i => (List.finRange 15).all fun j =>
    assembleFriendshipBlocks (decodeFanoTable w.table) i j ==
      representatives w.representative
        (friendshipPairReindex w.rows w.rowSwaps i)
        (friendshipPairReindex w.columns w.columnSwaps j)

theorem FanoFactorWitness.sound (w : FanoFactorWitness) (h : w.check = true) :
    MonomialEquivalent (representatives w.representative)
      (assembleFriendshipBlocks (decodeFanoTable w.table)) := by
  simp only [FanoFactorWitness.check, Bool.and_eq_true] at h
  let p := Equiv.ofBijective w.rows (Finite.injective_iff_bijective.mp (permOK_injective h.1.1))
  let q := Equiv.ofBijective w.columns (Finite.injective_iff_bijective.mp (permOK_injective h.1.2))
  refine ⟨friendshipPairPerm p w.rowSwaps, friendshipPairPerm q w.columnSwaps, 0, 0, fun i j => ?_⟩
  simp only [Pi.zero_apply, add_zero]
  have he := List.all_eq_true.mp (List.all_eq_true.mp h.2 i (List.mem_finRange i)) j (List.mem_finRange j)
  rw [friendshipPairPerm_eq_reindex, friendshipPairPerm_eq_reindex]
  exact beq_iff_eq.mp he

theorem fano_monomial_symm {n : ℕ} {H K : Exponents n}
    (h : MonomialEquivalent H K) : MonomialEquivalent K H := by
  obtain ⟨p,q,r,c,he⟩ := h
  refine ⟨p.symm,q.symm,fun i => -r (p.symm i),fun j => -c (q.symm j),fun i j => ?_⟩
  rw [he, p.apply_symm_apply, q.apply_symm_apply]
  have halg (a b c : Phase) : a = a + b + c + -b + -c := by abel
  exact halg _ _ _

theorem fano_monomial_trans {n : ℕ} {H K L : Exponents n}
    (h : MonomialEquivalent H K) (g : MonomialEquivalent K L) : MonomialEquivalent H L := by
  obtain ⟨p,q,r,c,he⟩ := h
  obtain ⟨p',q',r',c',hg⟩ := g
  refine ⟨p'.trans p,q'.trans q,fun i => r (p' i)+r' i,fun j => c (q' j)+c' j,fun i j => ?_⟩
  rw [hg, he, Equiv.trans_apply, Equiv.trans_apply]
  have halg (a b c d e : Phase) : a + b + c + d + e = a + (b+d) + (c+e) := by abel
  exact halg _ _ _ _ _

/-- A complete checked table certificate gives the nine classes of the canonical Gram. -/
theorem friendship_factor_complete_of_tables (data : List FanoFactorWitness)
    (hcover : ∀ t ∈ fanoTables, ∃ w ∈ data, t = w.table)
    (hvalid : data.all FanoFactorWitness.check = true)
    {H : Exponents 15} (hH : rowGram H = friendshipGram) :
    ∃ r : Fin 9, MonomialEquivalent H (representatives r) := by
  obtain ⟨K,hHK,hK⟩ := friendship_factor_paired hH
  obtain ⟨B,hKB,hB⟩ := hK.exists_fano_paired_blocks
  obtain ⟨w,hw,he⟩ := hcover _ hB.table_mem
  have htable : B = decodeFanoTable w.table := by
    rw [← he]
    exact funext fun i => funext fun j => (decode_encodeFanoTable B i j).symm
  rw [htable] at hKB
  exact ⟨w.representative, fano_monomial_trans (fano_monomial_trans hHK hKB)
    (fano_monomial_symm (w.sound (List.all_eq_true.mp hvalid w hw)))⟩

end Det15
