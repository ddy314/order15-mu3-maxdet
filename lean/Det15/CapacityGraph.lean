import Det15.CapacityBitsets
import Det15.BitsetClique

namespace Det15.OrthogonalCapacity

open Finset

open private selectedCandidates permittedEdge sortedMask cellMask sameNext pack pack_injective
  Suffix Suffix.mk Suffix.orthPair suffix_perm suffix_selected suffix_edge sortedMask_of_sorted sortedMask_of_sorted_refined
  sameCell exists_sortedWithin reducedCaseCheck_sound perm_first_three
  from Det15.OrthogonalCapacity
open private selectProfile selected_eq profileKeys profileKeys_length keyAt from Det15.CapacityReplay

namespace CapacityGraph

/-- Assemble the generator's buckets in the order of the reference enumeration. -/
def pool (profiles : Nat → List PackedPhaseRow) : List PackedPhaseRow :=
  (List.finRange 21).flatMap (fun i => profiles i.val)

theorem pool_eq (t : Fin 5) (profiles : Nat → List PackedPhaseRow)
    (h : ∀ i : Fin 21, profiles i.val = selectProfile t (keyAt i)) :
    pool profiles = selectedCandidates t := by
  rw [← selected_eq]
  have hk : (List.finRange 21).map keyAt = profileKeys := by decide +kernel
  conv_rhs => rw [← hk, List.flatMap_map]
  exact List.flatMap_congr (fun i _ => h i)

def vertexUniverse (n : Nat) : Nat := 2^n - 1

def adjacency (chunks : Nat → Array Nat) (i : Nat) : Nat :=
  ((chunks (i / 32))[i % 32]?).getD 0

def checkVertex (t : Fin 5) (rows : Array PackedPhaseRow) (stripes : CapacityBitset.Stripes)
    (adj : Nat → Nat) (i : Nat) : Bool :=
  match rows[i]? with
  | none => false
  | some r => BitsetClique.difference
      (CapacityBitset.neighbourMask t stripes (vertexUniverse rows.size) r) (adj i) == 0

/-- A batch of adjacency rows of a generated graph. The proof checks every
in-range vertex even when the last batch is short. -/
def checkChunk (t : Fin 5) (rows : Array PackedPhaseRow) (stripes : CapacityBitset.Stripes)
    (adj : Nat → Nat) (chunk : Nat) : Bool :=
  (List.range 32).all fun j =>
    let i := 32 * chunk + j
    if i < rows.size then checkVertex t rows stripes adj i else true

theorem checkVertex_of_chunk (t : Fin 5) (rows : Array PackedPhaseRow)
    (stripes : CapacityBitset.Stripes) (adj : Nat → Nat) (i : Nat) (hi : i < rows.size)
    (h : checkChunk t rows stripes adj (i / 32) = true) :
    checkVertex t rows stripes adj i = true := by
  have hm : i % 32 ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he := List.all_eq_true.mp h (i % 32) hm
  simpa only [Nat.div_add_mod, if_pos hi] using he

theorem checkVertex_sound (t : Fin 5) (rows : List PackedPhaseRow)
    (adj : Nat → Nat) (i j : Nat) (u v : PackedPhaseRow)
    (hi : rows[i]? = some u) (hj : rows[j]? = some v)
    (h : checkVertex t rows.toArray (CapacityBitset.Stripes.ofRows rows) adj i = true)
    (huv : permittedEdge t u v = true) : (adj i).testBit j = true := by
  have hs : j < rows.length := (List.getElem?_eq_some_iff.mp hj).choose
  have hbit : (vertexUniverse rows.length).testBit j = true := by simp [vertexUniverse, hs]
  have he := CapacityBitset.testBit_neighbourMask_of_permitted t rows _ u v j hj hbit huv
  simp only [checkVertex, ← Array.getElem?_toList, hi, List.size_toArray,
    beq_iff_eq] at h
  have hh := congrArg (fun m : Nat => m.testBit j) h
  simpa [BitsetClique.testBit_difference, he] using hh

def sortedRoots (t : Fin 5) (rows : List PackedPhaseRow) : List Nat :=
  (rows.zipIdx.filter (fun p => sortedMask (cellMask t) p.1)).map Prod.snd

private theorem mem_sortedRoots (t : Fin 5) (rows : List PackedPhaseRow) (i : Nat)
    (r : PackedPhaseRow) (hi : rows[i]? = some r) (h : sortedMask (cellMask t) r = true) :
    i ∈ sortedRoots t rows := by
  apply List.mem_map.mpr
  exact ⟨(r,i), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi),h⟩, rfl⟩

private def allVertices (p : Nat → Bool) : Nat → Nat → Bool
  | 0, m => m == 0
  | fuel+1, m =>
    if m = 0 then true else
      let i := m.log2
      p i && allVertices p fuel (BitsetClique.difference m (2^i))

private theorem allVertices_sound (p : Nat → Bool) (fuel m : Nat)
    (h : allVertices p fuel m = true) (i : Nat) (hi : m.testBit i = true) :
    p i = true := by
  induction fuel generalizing m with
  | zero =>
    have hm : m = 0 := by simpa [allVertices] using h
    simp [hm] at hi
  | succ fuel ih =>
    have hm : m ≠ 0 := by rintro rfl; simp at hi
    simp only [allVertices, hm, if_false, Bool.and_eq_true] at h
    by_cases he : i = m.log2
    · simpa only [he] using h.1
    · apply ih _ h.2
      simp [BitsetClique.testBit_difference, hi, Ne.symm he]

def checkRoot (t : Fin 5) (rows : List PackedPhaseRow) (adj : Nat → Nat) (i : Nat) : Bool :=
  match rows[i]? with
  | none => false
  | some u =>
    let seconds := adj i &&& vertexMask (sortedMask (cellMask t &&& sameNext u)) rows
    allVertices (fun j => BitsetClique.noClique adj 5 (adj i &&& adj j)) (seconds.log2 + 1) seconds

/-- Sorted root coverage, edge containment and an exhaustive five-clique replay
exclude the ten-row configuration with the indicated normalized triple. -/
theorem excludes_suffix (t : Fin 5) (rows : List PackedPhaseRow)
    (adj : Nat → Nat) (hrows : rows = selectedCandidates t)
    (hedge : ∀ i < rows.length, checkVertex t rows.toArray (CapacityBitset.Stripes.ofRows rows) adj i = true)
    (hroot : ∀ i ∈ sortedRoots t rows, checkRoot t rows adj i = true)
    (X : Fin 7 → PhaseRow) (hX : Suffix t X) : False := by
  classical
  obtain ⟨p,hp,hpc,hsort⟩ := exists_sortedWithin (sameCell t) (X 0)
  let Y : Fin 7 → PhaseRow := fun i => X i ∘ p
  have hY : Suffix t Y := suffix_perm hX p hp hpc
  obtain ⟨q,hq,hqc,hsortQ⟩ := exists_sortedWithin (fun j => (sameCell t j, Y 0 j)) (Y 1)
  let Z : Fin 7 → PhaseRow := fun i => Y i ∘ q
  have hZ : Suffix t Z := suffix_perm hY q hq (fun j => congrArg Prod.fst (hqc j))
  have hz₀ : Z 0 = Y 0 := funext fun j => congrArg Prod.snd (hqc j)
  have hzsort : sortedMask (cellMask t) (pack (Z 0)) = true := by
    rw [hz₀]
    exact sortedMask_of_sorted t _ hsort
  have hzsortQ : sortedMask (cellMask t &&& sameNext (pack (Z 0))) (pack (Z 1)) = true := by
    rw [hz₀]
    exact sortedMask_of_sorted_refined t _ _ hsortQ
  have hm (k : Fin 7) : ∃ i : Nat, rows[i]? = some (pack (Z k)) := by
    rw [← List.mem_iff_getElem?]
    simpa only [hrows] using suffix_selected hZ k
  choose idx hidx using hm
  have hbound (k : Fin 7) : idx k < rows.length :=
    (List.getElem?_eq_some_iff.mp (hidx k)).choose
  have hinj : Function.Injective idx := by
    intro i j he
    have hrow := hidx i
    rw [he, hidx j, Option.some.injEq] at hrow
    have hrow := pack_injective hrow
    by_contra hn
    have ho := Suffix.orthPair hZ hn
    change OrthogonalRows (Z i) (Z j) at ho
    rw [hrow] at ho
    exact not_orthogonalRows_self _ ho
  have hab (i j : Fin 7) (hne : i ≠ j) : (adj (idx i)).testBit (idx j) = true :=
    checkVertex_sound t rows adj _ _ _ _ (hidx i) (hidx j) (hedge _ (hbound i)) (suffix_edge hZ hne)
  have hcheck := hroot (idx 0) (mem_sortedRoots t rows _ _ (hidx 0) hzsort)
  simp only [checkRoot, hidx] at hcheck
  have hbit : (adj (idx 0) &&&
    vertexMask (sortedMask (cellMask t &&& sameNext (pack (Z 0)))) rows).testBit (idx 1) = true := by
    simp [hab 0 1 (by decide), testBit_vertexMask, hidx, hzsortQ]
  have hn := allVertices_sound _ _ _ hcheck (idx 1) hbit
  let f : Fin 5 ↪ Nat := ⟨fun i => idx (i.addNat 2), fun i j h =>
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val (hinj h)))⟩
  let s := univ.map f
  apply BitsetClique.noClique_sound adj 5 _ hn s (by simp [s])
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    have hn₀ : (0 : Fin 7) ≠ i.addNat 2 := by
      intro e
      have he : 0 = i.val + 2 := congrArg Fin.val e
      omega
    have hn₁ : (1 : Fin 7) ≠ i.addNat 2 := by
      intro e
      have he : 1 = i.val + 2 := congrArg Fin.val e
      omega
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hab 0 (i.addNat 2) hn₀, hab 1 (i.addNat 2) hn₁⟩
  · intro u hu v hv hn
    obtain ⟨i,_,rfl⟩ := mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    exact hab _ _ (fun he => hn (congrArg idx he))

end CapacityGraph

/-- Normalization reduces capacity nine to suffix certificates in types one
through three. It uses the existing kernel certificate for type four. -/
theorem no_orthogonal_ten_of_suffix_checks
    (hcert : ∀ t : Fin 5, t ≠ 0 → t ≠ 4 → ∀ X : Fin 7 → PhaseRow, Suffix t X → False)
    (H : Fin 10 → PhaseRow) (hH : Pairwise fun i j => OrthogonalRows (H i) (H j)) : False := by
  let D : Finset (Fin 10 × Fin 10 × Fin 10) :=
    univ.filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
  let score (p : Fin 10 × Fin 10 × Fin 10) := tripleNorm (H p.1) (H p.2.1) (H p.2.2)
  have hD : D.Nonempty := ⟨(0,1,2),mem_filter.mpr ⟨mem_univ _,by decide⟩⟩
  obtain ⟨⟨a,b,c⟩,habc,hmax⟩ := D.exists_max_image score hD
  obtain ⟨hab,hac,hbc⟩ := (mem_filter.mp habc).2
  obtain ⟨p,hpa,hpb,hpc⟩ := perm_first_three hab hac hbc
  obtain ⟨t,K,hK,h0,h1,h2,hdephase,hinv⟩ :=
    normalize_three_with_invariance (m := 7) (H ∘ p) (fun _ _ e => hH (p.injective.ne e))
  have habcNorm : score (a,b,c) = normalTripleNorm t := by
    rw [← tripleNorm_normal t, ← h0, ← h1, ← h2, hinv]
    simp only [score, Function.comp_apply, hpa, hpb, hpc]
  have hnorm (i j k : Fin 10) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      tripleNorm (K i) (K j) (K k) ≤ normalTripleNorm t := by
    rw [hinv, ← habcNorm]
    exact hmax (p i,p j,p k)
      (mem_filter.mpr ⟨mem_univ _,p.injective.ne hij,p.injective.ne hik,p.injective.ne hjk⟩)
  let X (i : Fin 7) := K (i.addNat 3)
  have hne (i : Fin 7) (k : Fin 10) (hk : k.val < 3) : i.addNat 3 ≠ k := by
    intro e
    have he : i.val + 3 = k.val := congrArg Fin.val e
    omega
  have hne' (i j : Fin 7) (h : i ≠ j) : i.addNat 3 ≠ j.addNat 3 :=
    fun e => h (Fin.ext (Nat.add_right_cancel (congrArg Fin.val e)))
  have h01 : (0 : Fin 10) ≠ 1 := by decide
  have h02 : (0 : Fin 10) ≠ 2 := by decide
  have h12 : (1 : Fin 10) ≠ 2 := by decide
  have hz (i : Fin 7) : OrthogonalRows (X i) 0 := by
    rw [← h0]
    exact hK (hne i 0 (by decide))
  have ho (i : Fin 7) : OrthogonalRows (X i) second := by
    rw [← h1]
    exact hK (hne i 1 (by decide))
  have ht (i : Fin 7) : OrthogonalRows (X i) (third t) := by
    rw [← h2]
    exact hK (hne i 2 (by decide))
  by_cases hx : t = 0
  · subst t
    exact no_common_neighbor_zero (X 0) (hz 0) (ho 0) (ht 0)
  apply (show Suffix t X → False from by
    by_cases hfour : t = 4
    · subst t
      exact reducedCaseCheck_sound reducedCaseCheck_four X
    · exact hcert t hx hfour X)
  refine Suffix.mk hdephase hz ho ht (fun _ _ h => hK (hne' _ _ h)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    simpa only [h0,h1] using hnorm 0 1 (i.addNat 3) h01 (hne i 0 (by decide)).symm
      (hne i 1 (by decide)).symm
  · intro i
    simpa only [h0,h2] using hnorm 0 2 (i.addNat 3) h02 (hne i 0 (by decide)).symm
      (hne i 2 (by decide)).symm
  · intro i
    simpa only [h1,h2] using hnorm 1 2 (i.addNat 3) h12 (hne i 1 (by decide)).symm
      (hne i 2 (by decide)).symm
  · intro i j hij
    simpa only [h0] using hnorm 0 (i.addNat 3) (j.addNat 3) (hne i 0 (by decide)).symm
      (hne j 0 (by decide)).symm (hne' i j hij)
  · intro i j hij
    simpa only [h1] using hnorm 1 (i.addNat 3) (j.addNat 3) (hne i 1 (by decide)).symm
      (hne j 1 (by decide)).symm (hne' i j hij)
  · intro i j hij
    simpa only [h2] using hnorm 2 (i.addNat 3) (j.addNat 3) (hne i 2 (by decide)).symm
      (hne j 2 (by decide)).symm (hne' i j hij)

end Det15.OrthogonalCapacity
