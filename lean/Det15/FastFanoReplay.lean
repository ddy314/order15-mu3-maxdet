import Det15.FanoFactorData

namespace Det15

open Finset

private def pairedByte (n : ℕ) : ℕ := (n &&& 85) + ((n / 2) &&& 85)

private def nibbleByte (n : ℕ) : ℕ :=
  let a := pairedByte n
  (a &&& 51) + ((a / 4) &&& 51)

private def popcountByte (n : ℕ) : ℕ :=
  let b := nibbleByte n
  (b + b / 16) % 16

/-- Count the set bits in a 15-bit mask by adding counts in parallel lanes. -/
def popcount15Fast (n : ℕ) : ℕ :=
  let a := (n &&& 21845) + ((n / 2) &&& 21845)
  let b := (a &&& 13107) + ((a / 4) &&& 13107)
  let c := (b + b / 16) &&& 3855
  (c + c / 256) % 32

private theorem pairedByte_bound : ∀ x : Fin 256, pairedByte x.val < 256 := by decide +kernel

private theorem nibbleByte_bound : ∀ x : Fin 256, nibbleByte x.val ≤ 68 := by decide +kernel

private theorem and_merge {b d k : ℕ} (a c : ℕ) (hb : b < 2^k) (hd : d < 2^k) :
    (2^k * a + b) &&& (2^k * c + d) = 2^k * (a &&& c) + (b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hd,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hd)]
  split <;> rw [Nat.testBit_and]

private theorem and_ignore_high {b d k : ℕ} (a : ℕ) (hb : b < 2^k) (hd : d < 2^k) :
    (2^k * a + b) &&& d = b &&& d := by
  simpa using and_merge a 0 hb hd

private theorem and_merge_byte {b d : ℕ} (a c : ℕ) (hb : b < 256) (hd : d < 256) :
    (256 * a + b) &&& (256 * c + d) = 256 * (a &&& c) + (b &&& d) :=
  and_merge (k := 8) a c hb hd

private theorem popcount_split (n : ℕ) :
    popcount15Fast n = popcountByte (n % 256) + popcountByte (n / 256) := by
  let l := n % 256
  let h := n / 256
  let L := pairedByte l
  let H := pairedByte h
  let B := nibbleByte l
  let C := nibbleByte h
  have hl : l < 256 := Nat.mod_lt _ (by decide)
  have hp : H = pairedByte (h % 256) := by
    have h1 : h &&& 85 = (h % 256) &&& 85 := by
      conv_lhs => rw [← Nat.div_add_mod h 256, show (256 * (h / 256) + h % 256) &&& 85 = (h % 256) &&& 85 from
        and_ignore_high (k := 8) _ (Nat.mod_lt _ (by decide)) (by decide)]
    have hh : h / 2 = 128 * (h / 256) + (h % 256) / 2 := by omega
    have h2 : h / 2 &&& 85 = ((h % 256) / 2) &&& 85 := by
      rw [hh]
      exact and_ignore_high (k := 7) _ (by omega) (by decide)
    exact congrArg₂ (· + ·) h1 h2
  have hL : L < 256 := pairedByte_bound ⟨l,hl⟩
  have hH : H < 256 := hp ▸ pairedByte_bound ⟨h % 256,Nat.mod_lt _ (by decide)⟩
  have hC : C ≤ 68 := by
    have hC' : C = nibbleByte (h % 256) := by simp only [C, nibbleByte, ← hp]; rfl
    rw [hC']
    exact nibbleByte_bound ⟨h % 256,Nat.mod_lt _ (by decide)⟩
  have hB : B ≤ 68 := nibbleByte_bound ⟨l,hl⟩
  have ha : (n &&& 21845) + ((n / 2) &&& 21845) = 256 * H + L := by
    have hn : n = 256 * h + l := (Nat.div_add_mod n 256).symm
    have hn' : n / 2 = 256 * (h / 2) + (128 * (h % 2) + l / 2) := by omega
    have hu : 128 * (h % 2) + l / 2 < 256 := by omega
    nth_rw 1 [hn]
    rw [hn', show 21845 = 256 * 85 + 85 by decide,
      and_merge_byte h 85 hl (by decide), and_merge_byte (h / 2) 85 hu (by decide),
      show (128 * (h % 2) + l / 2) &&& 85 = (l / 2) &&& 85 from
        and_ignore_high (k := 7) _ (by omega) (by decide)]
    dsimp only [H, L, pairedByte]
    omega
  have hb : ((256 * H + L) &&& 13107) + (((256 * H + L) / 4) &&& 13107) =
      256 * C + B := by
    have hs : (256 * H + L) / 4 = 256 * (H / 4) + (64 * (H % 4) + L / 4) := by omega
    have hu : 64 * (H % 4) + L / 4 < 256 := by omega
    rw [hs, show 13107 = 256 * 51 + 51 by decide,
      and_merge_byte H 51 hL (by decide), and_merge_byte (H / 4) 51 hu (by decide),
      show (64 * (H % 4) + L / 4) &&& 51 = (L / 4) &&& 51 from
        and_ignore_high (k := 6) _ (by omega) (by decide)]
    change _ = 256 * ((H &&& 51) + ((H / 4) &&& 51)) + ((L &&& 51) + ((L / 4) &&& 51))
    omega
  have hc : (256 * C + B + (256 * C + B) / 16) &&& 3855 =
      256 * popcountByte h + popcountByte l := by
    have hs : 256 * C + B + (256 * C + B) / 16 =
        256 * (C + C / 16) + (16 * (C % 16) + (B + B / 16)) := by omega
    have hcMod : C % 16 ≤ 4 := by
      have hb' : ∀ x : Fin 256, nibbleByte x.val % 16 ≤ 4 := by decide +kernel
      have hEq : C = nibbleByte (h % 256) := by simp only [C, nibbleByte, ← hp]; rfl
      rw [hEq]
      exact hb' ⟨h % 256,Nat.mod_lt _ (by decide)⟩
    rw [hs, show 3855 = 256 * 15 + 15 by decide,
      and_merge_byte (C + C / 16) 15 (show 16 * (C % 16) + (B + B / 16) < 256 by omega) (by decide)]
    change 256 * ((C + C / 16) &&& 15) +
      ((16 * (C % 16) + (B + B / 16)) &&& 15) =
      256 * ((C + C / 16) % 16) + (B + B / 16) % 16
    simp only [show 15 = 2^4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mul_add_mod]
  unfold popcount15Fast
  dsimp only
  rw [ha, hb, hc]
  have hpL : popcountByte l < 16 := Nat.mod_lt _ (by decide)
  have hpH : popcountByte h < 16 := Nat.mod_lt _ (by decide)
  change ((256 * popcountByte h + popcountByte l) +
      (256 * popcountByte h + popcountByte l) / 256) % 32 = popcountByte l + popcountByte h
  omega

private theorem popcountByte_lower : ∀ n : Fin 256,
    popcountByte n.val = (List.finRange 8).countP (fun j => n.val.testBit j.val) := by
  decide +kernel

private theorem popcountByte_upper : ∀ n : Fin 128,
    popcountByte n.val = (List.finRange 7).countP (fun j => n.val.testBit j.val) := by
  decide +kernel

theorem popcount15Fast_eq (n : ℕ) (hn : n < 32768) :
    popcount15Fast n = (List.finRange 15).countP (fun j => n.testBit j.val) := by
  have hlow : n % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  have hhigh : n / 256 < 128 := by omega
  have hbit (j : ℕ) :
      n.testBit j = if j < 8 then (n % 256).testBit j else (n / 256).testBit (j - 8) := by
    conv_lhs => rw [← Nat.div_add_mod n 256]
    exact Nat.testBit_two_pow_mul_add _ hlow j
  rw [popcount_split, popcountByte_lower ⟨_, hlow⟩, popcountByte_upper ⟨_, hhigh⟩]
  rw [show List.finRange 15 = (List.finRange 8).map (Fin.castLE (by decide : 8 ≤ 15)) ++
      (List.finRange 7).map (Fin.natAdd 8) by
    simpa only [List.ofFn_eq_map, List.map_id_fun, id_eq] using
      (List.ofFn_add (n := 8) (m := 7) (f := id))]
  rw [List.countP_append, List.countP_map, List.countP_map]
  congr 1
  · apply congrArg ((List.finRange 8).countP)
    funext j
    simp [hbit j.val, j.isLt]
  · apply congrArg ((List.finRange 7).countP)
    funext j
    change (n / 256).testBit j.val = n.testBit (8 + j.val)
    rw [hbit, if_neg (by omega), Nat.add_sub_cancel_left]

private structure FastMasks where
  zero : ℕ
  one : ℕ
  two : ℕ
  deriving DecidableEq

private def phaseMask (u : PhaseRow) (p : Phase) : List (Fin 15) → ℕ
  | [] => 0
  | j :: js =>
    let m := phaseMask u p js
    if u j = p then (2 ^ j.val) ||| m else m

private theorem phaseMask_lt (u : PhaseRow) (p : Phase) (js : List (Fin 15)) :
    phaseMask u p js < 2 ^ 15 := by
  induction js with
  | nil => change 0 < 2^15; decide
  | cons j js ih =>
    rw [phaseMask]
    split
    · exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) j.isLt) ih
    · exact ih

private theorem testBit_phaseMask (u : PhaseRow) (p : Phase) (js : List (Fin 15))
    (j : Fin 15) : (phaseMask u p js).testBit j.val = true ↔ j ∈ js ∧ u j = p := by
  induction js with
  | nil => simp [phaseMask]
  | cons i js ih =>
    rw [phaseMask]
    by_cases h : u i = p
    · simp only [h, if_true, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
        decide_eq_true_eq, List.mem_cons]
      by_cases e : i = j
      · subst i
        simp [h]
      · have hv : i.val ≠ j.val := fun he => e (Fin.ext he)
        simp [Ne.symm e, hv]
    · rw [if_neg h, ih, List.mem_cons]
      constructor
      · exact fun ⟨hm,hp⟩ => ⟨Or.inr hm,hp⟩
      · rintro ⟨he | hm,hp⟩
        · exact (h (he ▸ hp)).elim
        · exact ⟨hm,hp⟩

private def encodeMasks (u : PhaseRow) : FastMasks :=
  ⟨phaseMask u 0 (List.finRange 15), phaseMask u 1 (List.finRange 15),
    phaseMask u 2 (List.finRange 15)⟩

private def fastOrthogonal (u v : FastMasks) : Bool :=
  let eqBits := ((u.zero &&& v.zero) ||| (u.one &&& v.one)) ||| (u.two &&& v.two)
  let nextBits := ((u.one &&& v.zero) ||| (u.two &&& v.one)) ||| (u.zero &&& v.two)
  popcount15Fast eqBits == 5 && popcount15Fast nextBits == 5

private theorem countP_finRange {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = (univ.filter fun i => p i = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p),
    List.toFinset_filter]
  congr 1
  ext i
  simp

private theorem fastOrthogonal_of_orthogonal (u v : PhaseRow) (h : OrthogonalRows u v) :
    fastOrthogonal (encodeMasks u) (encodeMasks v) = true := by
  have h0 : ∀ a b : Phase, ((a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) ↔
      a - b = 0 := by decide
  have h1 : ∀ a b : Phase, ((a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 0 ∧ b = 2)) ↔
      a - b = 1 := by decide
  have heq (j : Fin 15) : ((((encodeMasks u).zero &&& (encodeMasks v).zero) |||
      ((encodeMasks u).one &&& (encodeMasks v).one)) ||| ((encodeMasks u).two &&&
        (encodeMasks v).two)).testBit j.val = (u j - v j == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [encodeMasks, Nat.testBit_or, Nat.testBit_and, Bool.and_eq_true, Bool.or_eq_true,
      testBit_phaseMask, List.mem_finRange, true_and, beq_iff_eq, or_assoc]
    exact h0 (u j) (v j)
  have hnext (j : Fin 15) : ((((encodeMasks u).one &&& (encodeMasks v).zero) |||
      ((encodeMasks u).two &&& (encodeMasks v).one)) ||| ((encodeMasks u).zero &&&
        (encodeMasks v).two)).testBit j.val = (u j - v j == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [encodeMasks, Nat.testBit_or, Nat.testBit_and, Bool.and_eq_true, Bool.or_eq_true,
      testBit_phaseMask, List.mem_finRange, true_and, beq_iff_eq, or_assoc]
    exact h1 (u j) (v j)
  have hb (a b : Phase) : phaseMask u a (List.finRange 15) &&&
      phaseMask v b (List.finRange 15) < 2 ^ 15 :=
    Nat.and_lt_two_pow _ (phaseMask_lt _ _ _)
  have heqBound : (((encodeMasks u).zero &&& (encodeMasks v).zero) |||
      ((encodeMasks u).one &&& (encodeMasks v).one) |||
      ((encodeMasks u).two &&& (encodeMasks v).two)) < 32768 :=
    Nat.or_lt_two_pow (Nat.or_lt_two_pow (hb 0 0) (hb 1 1)) (hb 2 2)
  have hnextBound : (((encodeMasks u).one &&& (encodeMasks v).zero) |||
      ((encodeMasks u).two &&& (encodeMasks v).one) |||
      ((encodeMasks u).zero &&& (encodeMasks v).two)) < 32768 :=
    Nat.or_lt_two_pow (Nat.or_lt_two_pow (hb 1 0) (hb 2 1)) (hb 0 2)
  unfold fastOrthogonal
  dsimp only
  rw [popcount15Fast_eq _ heqBound, popcount15Fast_eq _ hnextBound]
  simp only [heq, hnext, countP_finRange, beq_iff_eq, Bool.and_eq_true]
  exact ⟨(OrthogonalCapacity.orthogonalRows_iff_count u v).mp h 0,
    (OrthogonalCapacity.orthogonalRows_iff_count u v).mp h 1⟩

private def cellCode (p : Phase × Phase) : ℕ := 3 * p.1.val + p.2.val

private def rowCode : FanoRow → ℕ
  | [] => 0
  | p :: ps => cellCode p + 9 * rowCode ps

private theorem cellCode_lt (p : Phase × Phase) : cellCode p < 9 := by
  have h₁ := ZMod.val_lt p.1
  have h₂ := ZMod.val_lt p.2
  unfold cellCode
  omega

private theorem rowCode_digit (r : FanoRow) (j : ℕ) (hj : j < r.length) :
    rowCode r / 9 ^ j % 9 = cellCode r[j] := by
  induction r generalizing j with
  | nil => simp at hj
  | cons p ps ih =>
    cases j with
    | zero =>
      simpa [rowCode, Nat.add_comm (cellCode p), Nat.mul_add_mod] using
        Nat.mod_eq_of_lt (cellCode_lt p)
    | succ j =>
      have hlead : (cellCode p + 9 * rowCode ps) / 9 = rowCode ps := by
        rw [Nat.add_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (cellCode_lt p), Nat.add_zero]
      have hj' : j < ps.length := by simpa using hj
      simpa [rowCode, pow_succ', ← Nat.div_div_eq_div_mul, hlead] using ih j hj'

private theorem decode_rowCode (B : Fin 7 → Phase × Phase) :
    fanoRowOfCode (rowCode (encodeFanoRow B)) = encodeFanoRow B := by
  unfold fanoRowOfCode encodeFanoRow
  apply List.map_congr_left
  intro j _
  have hlen : j.val < (encodeFanoRow B).length := by simp [encodeFanoRow]
  have hget : (encodeFanoRow B)[j.val] = B j := by simp [encodeFanoRow]
  have hd := (rowCode_digit _ _ hlen).trans (congrArg cellCode hget)
  change (Fin.ofNat 3 ((rowCode (encodeFanoRow B) / 9^j.val % 9) / 3),
    Fin.ofNat 3 (rowCode (encodeFanoRow B) / 9^j.val % 9)) = (B j : Fin 3 × Fin 3)
  rw [hd]
  obtain ⟨a,b⟩ := B j
  have hcell : ∀ a b : Fin 3,
      (Fin.ofNat 3 (cellCode (a,b) / 3), Fin.ofNat 3 (cellCode (a,b))) = (a,b) := by decide
  exact hcell a b

private structure FastChoice where
  code : ℕ
  direct : FastMasks
  crossed : FastMasks
  deriving DecidableEq

private def cellMask (q : Phase × Phase) (p : Phase) (swap : Bool) : ℕ :=
  let a := (if swap then q.2 else q.1).val == p.val
  let b := (if swap then q.1 else q.2).val == p.val
  a.toNat + 2 * b.toNat

private theorem cellMask_lt (q : Phase × Phase) (p : Phase) (swap : Bool) :
    cellMask q p swap < 4 := by
  unfold cellMask
  generalize ((if swap then q.2 else q.1).val == p.val) = a
  generalize ((if swap then q.1 else q.2).val == p.val) = b
  cases a <;> cases b <;> decide

private theorem testBit_cellMask (q : Phase × Phase) (p : Phase) (swap : Bool) (s : Fin 2) :
    (cellMask q p swap).testBit s.val =
      decide ((if (s = 0) != swap then q.1 else q.2) = p) := by
  obtain ⟨a,b⟩ := q
  have hc : ∀ (a b p : Fin 3) (swap : Bool) (s : Fin 2),
      (cellMask (a,b) p swap).testBit s.val =
        decide ((if (s = 0) != swap then a else b) = p) := by decide +kernel
  exact hc a b p swap s

private def maskWord (p : Phase) (swap : Bool) : FanoRow → ℕ
  | [] => (p.val == 0).toNat
  | q :: qs => 4 * maskWord p swap qs + cellMask q p swap

private theorem maskWord_lt (p : Phase) (swap : Bool) (r : FanoRow) :
    maskWord p swap r < 2 ^ (2 * r.length + 1) := by
  induction r with
  | nil =>
    change (p.val == 0).toNat < 2
    cases (p.val == 0) <;> decide
  | cons q qs ih =>
    have hb := cellMask_lt q p swap
    simp only [maskWord, List.length_cons]
    rw [show 2 * (qs.length + 1) + 1 = (2 * qs.length + 1) + 2 by omega, pow_add]
    omega

private theorem testBit_maskWord_pair (p : Phase) (swap : Bool) (r : FanoRow)
    (j : ℕ) (hj : j < r.length) (s : Fin 2) :
    (maskWord p swap r).testBit (2 * j + s.val) =
      decide ((if (s = 0) != swap then r[j].1 else r[j].2) = p) := by
  induction r generalizing j with
  | nil => simp at hj
  | cons q qs ih =>
    rw [maskWord, Nat.testBit_two_pow_mul_add (i := 2) _ (cellMask_lt _ _ _)]
    have hs := s.isLt
    cases j with
    | zero =>
      rw [if_pos (by omega)]
      simpa only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero] using testBit_cellMask q p swap s
    | succ j =>
      rw [if_neg (by omega), show 2 * (j+1) + s.val - 2 = 2 * j + s.val by omega]
      exact ih j (by simpa using hj)

private theorem testBit_maskWord_hub (p : Phase) (swap : Bool) (r : FanoRow) :
    (maskWord p swap r).testBit (2 * r.length) = decide (0 = p) := by
  induction r with
  | nil =>
    have h : ∀ p : Fin 3, ((p.val == 0).toNat).testBit 0 = decide (0 = p) := by decide
    exact h p
  | cons q qs ih =>
    rw [maskWord, Nat.testBit_two_pow_mul_add (i := 2) _ (cellMask_lt _ _ _)]
    rw [List.length_cons, if_neg (by omega), show 2 * (qs.length + 1) - 2 = 2 * qs.length by omega]
    exact ih

open private pairedIndex from Det15.EqualityCompletion

private theorem leaf_val (i : Fin 7) (s : Fin 2) :
    (friendshipLeaf i s).val = 2 * i.val + s.val := by
  revert i s
  decide +kernel

private theorem maskWord_eq (B : Fin 7 → Phase × Phase) (p : Phase) (swap : Bool) :
    maskWord p swap (encodeFanoRow B) =
      phaseMask (pairedExponentRow B swap) p (List.finRange 15) := by
  have hlen : (encodeFanoRow B).length = 7 := by simp [encodeFanoRow]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 15
  · let j : Fin 15 := ⟨k,hk⟩
    change (maskWord p swap (encodeFanoRow B)).testBit j.val = _
    have hh := pairedIndex.apply_symm_apply j
    cases he : pairedIndex.symm j with
    | inl x =>
      obtain ⟨i,s⟩ := x
      rw [he] at hh
      have hj : friendshipLeaf i s = j := hh
      have hval : j.val = 2 * i.val + s.val := by rw [← hj, leaf_val]
      have hi : i.val < (encodeFanoRow B).length := by rw [hlen]; exact i.isLt
      have hb := testBit_maskWord_pair p swap (encodeFanoRow B) i.val hi s
      have hget : (encodeFanoRow B)[i.val] = B i := by simp [encodeFanoRow]
      rw [hget, ← hval] at hb
      refine hb.trans ?_
      have hbit := testBit_phaseMask (pairedExponentRow B swap) p (List.finRange 15) j
      simp only [List.mem_finRange, true_and, pairedExponentRow, he] at hbit
      exact Bool.eq_iff_iff.mpr (⟨fun h => hbit.mpr (of_decide_eq_true h), fun h => decide_eq_true (hbit.mp h)⟩)
    | inr x =>
      rw [he] at hh
      have hx : ∀ x : Fin 1, (pairedIndex (.inr x)).val = 14 := by decide +kernel
      have hval : j.val = 2 * (encodeFanoRow B).length := by rw [← hh, hx, hlen]
      have hb := testBit_maskWord_hub p swap (encodeFanoRow B)
      rw [← hval] at hb
      refine hb.trans ?_
      have hbit := testBit_phaseMask (pairedExponentRow B swap) p (List.finRange 15) j
      simp only [List.mem_finRange, true_and, pairedExponentRow, he] at hbit
      exact Bool.eq_iff_iff.mpr (⟨fun h => hbit.mpr (of_decide_eq_true h), fun h => decide_eq_true (hbit.mp h)⟩)
  · have hpow : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := maskWord_lt p swap (encodeFanoRow B)
    rw [hlen] at hm
    rw [Nat.testBit_lt_two_pow (hm.trans_le hpow),
      Nat.testBit_lt_two_pow ((phaseMask_lt _ _ _).trans_le hpow)]

private def packWord (r : FanoRow) : FastChoice :=
  ⟨rowCode r, ⟨maskWord 0 false r, maskWord 1 false r, maskWord 2 false r⟩,
    ⟨maskWord 0 true r, maskWord 1 true r, maskWord 2 true r⟩⟩

private theorem packWord_eq (B : Fin 7 → Phase × Phase) :
    packWord (encodeFanoRow B) = ⟨rowCode (encodeFanoRow B),
      encodeMasks (pairedExponentRow B false), encodeMasks (pairedExponentRow B true)⟩ := by
  simp only [packWord, encodeMasks, maskWord_eq]

private def fastCompat (a b : FastChoice) : Bool :=
  fastOrthogonal a.direct b.direct && fastOrthogonal a.direct b.crossed

private theorem fastCompat_of_inner (a b : Fin 7 → Phase × Phase)
    (h : ∀ c, pairedInner a b c = -1) :
    fastCompat (packWord (encodeFanoRow a)) (packWord (encodeFanoRow b)) = true := by
  simp only [fastCompat, packWord_eq, Bool.and_eq_true]
  constructor <;> apply fastOrthogonal_of_orthogonal <;>
    unfold OrthogonalRows <;> rw [pairedExponentRows_inner, h, neg_add_cancel]

private def cellOptions (i j : Fin 7) : List (Phase × Phase) :=
  (List.finRange 3).flatMap (fun a => (List.finRange 3).filterMap (fun b =>
    if ((a.val == b.val) == decide (j ∈ fanoLines i)) &&
        (!decide (j ∈ fanoOrientationPlaces i) || a.val <= b.val) then some (a,b) else none))

private theorem cellOptions_complete {B : Fin 7 → Fin 7 → Phase × Phase}
    (h : FanoPairedBlocks B) (i j : Fin 7) : B i j ∈ cellOptions i j := by
  apply List.mem_flatMap.mpr
  refine ⟨(B i j).1, List.mem_finRange _, List.mem_filterMap.mpr
    ⟨(B i j).2, List.mem_finRange _, ?_⟩⟩
  have he : ((B i j).1.val == (B i j).2.val) = decide (j ∈ fanoLines i) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq, (ZMod.val_injective 3).eq_iff, decide_eq_true_eq] using h.incidence i j
  rw [he]
  by_cases hh : j ∈ fanoOrientationPlaces i <;> simp [hh, h.orientation i j]

private def rowWords (i : Fin 7) : List (Fin 7) → List FanoRow
  | [] => [[]]
  | j :: js =>
    let tails := rowWords i js
    (cellOptions i j).flatMap fun p => tails.map (p :: ·)

private theorem rowWords_complete {B : Fin 7 → Fin 7 → Phase × Phase}
    (h : FanoPairedBlocks B) (i : Fin 7) (js : List (Fin 7)) :
    js.map (B i) ∈ rowWords i js := by
  induction js with
  | nil => simp [rowWords]
  | cons j js ih =>
    exact List.mem_flatMap.mpr ⟨B i j, cellOptions_complete h i j,
      List.mem_map.mpr ⟨js.map (B i), ih, rfl⟩⟩

private def wordCount (p : Phase) : FanoRow → ℕ
  | [] => 0
  | q :: qs => (q.1.val == p.val).toNat + (q.2.val == p.val).toNat + wordCount p qs

private theorem cast_wordCount (B : Fin 7 → Phase × Phase) (p : Phase) :
    (wordCount p (encodeFanoRow B) : ℤ) = blockRowCount B p := by
  have h (js : List (Fin 7)) :
      (wordCount p (js.map B) : ℤ) =
        (js.map fun j => ((if (B j).1 = p then 1 else 0) + (if (B j).2 = p then 1 else 0) : ℤ)).sum := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.map_cons, wordCount, Nat.cast_add, List.sum_cons, ih]
      have hb (q : Phase) : (q.val == p.val) = decide (q = p) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq, (ZMod.val_injective 3).eq_iff]
      rw [hb, hb]
      by_cases h1 : (B j).1 = p <;> by_cases h2 : (B j).2 = p <;>
        simp [Bool.toNat, h1, h2]
  rw [encodeFanoRow, h, blockRowCount, ← List.ofFn_eq_map, Fin.sum_ofFn]

private def balancedWord (r : FanoRow) : Bool :=
  wordCount 0 r == 6 && wordCount 1 r == 4 && wordCount 2 r == 4

private theorem balancedWord_of_blocks {B : Fin 7 → Fin 7 → Phase × Phase}
    (h : FanoPairedBlocks B) (i : Fin 7) : balancedWord (encodeFanoRow (B i)) = true := by
  obtain ⟨h0,h1,h2⟩ := h.counts i
  simp only [balancedWord, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨by exact_mod_cast (cast_wordCount (B i) 0).trans h0,
    by exact_mod_cast (cast_wordCount (B i) 1).trans h1⟩,
    by exact_mod_cast (cast_wordCount (B i) 2).trans h2⟩

private def checkRemaining (ws : List (List ℕ)) :
    ℕ → List ℕ → List (List FastChoice) → Bool
  | 0, chosen, _ => ws.any (· == chosen)
  | steps + 1, chosen, opts :: more => opts.all fun r =>
      checkRemaining ws steps (chosen ++ [r.code])
        (more.map fun rows => rows.filter fun w => fastCompat w r)
  | _ + 1, _, [] => false

private theorem checkRemaining_sound {B : Fin 7 → Fin 7 → Phase × Phase}
    (h : FanoPairedBlocks B) (ws : List (List ℕ))
    (ids : List (Fin 7)) (choices : Fin 7 → List FastChoice) (chosen : List ℕ)
    (hn : ids.Nodup) (hm : ∀ i ∈ ids, packWord (encodeFanoRow (B i)) ∈ choices i)
    (hc : checkRemaining ws ids.length chosen (ids.map choices) = true) :
    chosen ++ ids.map (fun i => rowCode (encodeFanoRow (B i))) ∈ ws := by
  induction ids generalizing choices chosen with
  | nil =>
    simp only [List.map_nil, List.length_nil, checkRemaining] at hc
    obtain ⟨t, ht, he⟩ := List.any_eq_true.mp hc
    simpa [beq_iff_eq.mp he] using ht
  | cons i ids ih =>
    simp only [List.map_cons, List.length_cons, checkRemaining] at hc
    obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hn
    let r := packWord (encodeFanoRow (B i))
    have hr : r ∈ choices i := hm i (by simp)
    have hnext := List.all_eq_true.mp hc r hr
    have hmem (j) (hj : j ∈ ids) :
        packWord (encodeFanoRow (B j)) ∈ (choices j).filter (fun w => fastCompat w r) :=
      List.mem_filter.mpr ⟨hm j (by simp [hj]), fastCompat_of_inner _ _
        (h.inner j i (fun e => hi (e ▸ hj)))⟩
    have hh := ih (fun j => (choices j).filter (fun w => fastCompat w r))
      (chosen ++ [r.code]) hnd hmem (by simpa only [List.map_map, Function.comp_def] using hnext)
    simpa [r, packWord, List.append_assoc] using hh

private def tailRows : List (Fin 7) := [1,2,3,4,5,6]

private def checkRow0 (tails : List (List FastChoice)) (codes : List (List ℕ))
    (r : FastChoice) : Bool :=
  let ws := codes.filter fun t => t.head? == some r.code
  checkRemaining ws 6 [r.code] (tails.map fun rows => rows.filter fun w => fastCompat w r)

open private OrthogonalCapacity.PackedRow.zero OrthogonalCapacity.PackedRow.one
  OrthogonalCapacity.PackedRow.two from Det15.OrthogonalCapacity

private def unpackMasks (u : OrthogonalCapacity.PackedPhaseRow) : FastMasks :=
  ⟨OrthogonalCapacity.PackedRow.zero u, OrthogonalCapacity.PackedRow.one u,
    OrthogonalCapacity.PackedRow.two u⟩

private def preparedFast (i : Fin 7) : List FastChoice :=
  (fanoPreparedChoices i).map fun r => ⟨r.code, unpackMasks r.direct, unpackMasks r.crossed⟩

private def rowBranch (i : Fin 7) (p : Phase × Phase) : List FastChoice :=
  (((rowWords i tailRows).map (p :: ·)).filter balancedWord).map packWord

private def inBranch (p : Phase × Phase) (r : FastChoice) : Bool :=
  r.code % 9 == cellCode p

private def branchCheck (i : Fin 7) (p : Phase × Phase) : Prop :=
  p ∈ cellOptions i 0 → (preparedFast i).filter (inBranch p) = rowBranch i p

private instance (i : Fin 7) (p : Phase × Phase) : Decidable (branchCheck i p) := by
  unfold branchCheck
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem preparedBranch_ok (i : Fin 7) (a b : Fin 3) : branchCheck i (a,b) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> decide +kernel

private theorem genRow_complete {B : Fin 7 → Fin 7 → Phase × Phase}
    (h : FanoPairedBlocks B) (i : Fin 7) : packWord (encodeFanoRow (B i)) ∈ preparedFast i := by
  let p := B i 0
  have hp := cellOptions_complete h i 0
  have he := preparedBranch_ok i p.1 p.2 hp
  have hbranch : packWord (encodeFanoRow (B i)) ∈ rowBranch i p := by
    apply List.mem_map.mpr
    refine ⟨_, List.mem_filter.mpr ⟨?_, balancedWord_of_blocks h i⟩, rfl⟩
    apply List.mem_map.mpr
    refine ⟨_, rowWords_complete h i tailRows, ?_⟩
    rw [encodeFanoRow, show List.finRange 7 = 0 :: tailRows by decide, List.map_cons]
  rw [← he] at hbranch
  exact List.mem_of_mem_filter hbranch

private def checkSlice (k : ℕ) : Bool :=
  let tails := tailRows.map preparedFast
  let codes := fanoFactorWitnesses.map FanoFactorWitness.rowCodes
  (((preparedFast 0).drop k).take 1).all (checkRow0 tails codes)

private theorem checkRow0_sound {B : Fin 7 → Fin 7 → Phase × Phase}
    (h : FanoPairedBlocks B)
    (hc : checkRow0 (tailRows.map preparedFast) (fanoFactorWitnesses.map FanoFactorWitness.rowCodes)
      (packWord (encodeFanoRow (B 0))) = true) :
    (List.finRange 7).map (fun i => rowCode (encodeFanoRow (B i))) ∈
      fanoFactorWitnesses.map FanoFactorWitness.rowCodes := by
  let r := packWord (encodeFanoRow (B 0))
  let choices := fun i => (preparedFast i).filter (fun w => fastCompat w r)
  have htail : tailRows.Nodup := by decide
  have hmem (i) (hi : i ∈ tailRows) : packWord (encodeFanoRow (B i)) ∈ choices i := by
    have hz : (0 : Fin 7) ∉ tailRows := by decide
    exact List.mem_filter.mpr ⟨genRow_complete h i, fastCompat_of_inner _ _
      (h.inner i 0 (fun he => hz (he ▸ hi)))⟩
  have hresult := checkRemaining_sound h _ tailRows choices [r.code] htail hmem
    (by change checkRemaining _ 6 _ _ = true
        simpa only [checkRow0, List.map_map, Function.comp_def, r, choices] using hc)
  rw [show List.finRange 7 = 0 :: tailRows by decide]
  exact List.mem_of_mem_filter hresult

private def checkChunk (k : ℕ) : Prop :=
  ∀ pos : Fin 10, checkSlice (10 * k + pos.val) = true

-- Verify each position separately to bound the size of a kernel reduction.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem chunk_ok_0 : checkChunk 0 := by
  intro pos
  fin_cases pos <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem chunk_ok_1 : checkChunk 1 := by
  intro pos
  fin_cases pos <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem chunk_ok_2 : checkChunk 2 := by
  intro pos
  fin_cases pos <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem chunk_ok_3 : checkChunk 3 := by
  intro pos
  fin_cases pos <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem chunk_ok_4 : checkChunk 4 := by
  intro pos
  fin_cases pos <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem chunk_ok_5 : checkChunk 5 := by
  intro pos
  fin_cases pos <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem chunk_ok_6 : checkChunk 6 := by
  intro pos
  fin_cases pos <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem chunk_ok_7 : checkChunk 7 := by
  intro pos
  fin_cases pos <;> decide +kernel

private theorem checkChunk_ok (k : ℕ) (hk : k < 8) : checkChunk k := by
  interval_cases k
  · exact chunk_ok_0
  · exact chunk_ok_1
  · exact chunk_ok_2
  · exact chunk_ok_3
  · exact chunk_ok_4
  · exact chunk_ok_5
  · exact chunk_ok_6
  · exact chunk_ok_7

private theorem checkSlice_ok (k : ℕ) (hk : k < 80) : checkSlice k = true := by
  have h := checkChunk_ok (k / 10) (by omega) ⟨k % 10, by omega⟩
  change checkSlice (10 * (k / 10) + k % 10) = true at h
  rwa [Nat.div_add_mod] at h

/-- Every normalized Fano-paired table is represented in the verified witness list. -/
theorem fastFanoWitness_for_paired_blocks {B : Fin 7 → Fin 7 → Phase × Phase}
    (h : FanoPairedBlocks B) :
    ∃ w ∈ fanoFactorWitnesses, w.table = encodeFanoTable B := by
  let r := packWord (encodeFanoRow (B 0))
  obtain ⟨idx,hidx,he⟩ := List.mem_iff_getElem.mp (genRow_complete h 0)
  have hlen : (preparedFast 0).length = 79 := by decide
  have hk : idx < 80 := by omega
  have hmem : r ∈ ((preparedFast 0).drop idx).take 1 := by
    rw [List.mem_take_iff_getElem]
    refine ⟨0, ?_, ?_⟩
    · rw [List.length_drop]
      omega
    · simpa using he
  have hc := List.all_eq_true.mp (checkSlice_ok idx hk) r hmem
  obtain ⟨w,hw,hcodes⟩ := List.mem_map.mp (checkRow0_sound h hc)
  refine ⟨w,hw,?_⟩
  rw [FanoFactorWitness.table, hcodes]
  simp only [List.map_map, Function.comp_def, decode_rowCode, encodeFanoTable]

end Det15
