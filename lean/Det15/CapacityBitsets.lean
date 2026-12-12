import Det15.CapacityReplay

namespace Det15.OrthogonalCapacity

/-- Encode a list predicate as an unbounded bitset. The head occupies bit zero. -/
def vertexMask {α : Type*} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (vertexMask p xs <<< 1) ||| (p x).toNat

theorem testBit_vertexMask {α : Type*} (p : α → Bool) (xs : List α) (j : Nat) :
    (vertexMask p xs).testBit j = ((xs[j]?).map p).getD false := by
  induction xs generalizing j with
  | nil => simp [vertexMask]
  | cons x xs ih =>
    cases j with
    | zero => cases h : p x <;> simp [vertexMask, h]
    | succ j =>
      simpa [vertexMask, Nat.testBit_bool_toNat, Nat.succ_eq_add_one] using ih j

namespace CapacityBitset

open private PackedRow.zero PackedRow.one PackedRow.two packedAdj packedAdd
  packedScore tripleTest normalTripleScore permittedEdge pack PackedRow.ext
  from Det15.OrthogonalCapacity
open private fastCount_eq fastTest fastTest_eq fastTriple fastTriple_eq from Det15.CapacityReplay

/-- Four bit planes, with one counter per vertex. -/
structure Counts where
  low : Nat
  second : Nat
  third : Nat
  high : Nat

def Counts.read (c : Counts) (i : Nat) : Nat :=
  (c.low.testBit i).toNat + 2 * (c.second.testBit i).toNat +
    4 * (c.third.testBit i).toNat + 8 * (c.high.testBit i).toNat

def Counts.increment (c : Counts) (m : Nat) : Counts :=
  let carry₁ := c.low &&& m
  let carry₂ := c.second &&& carry₁
  let carry₃ := c.third &&& carry₂
  ⟨c.low ^^^ m, c.second ^^^ carry₁, c.third ^^^ carry₂, c.high ^^^ carry₃⟩

private theorem addBit_correct (a b c d m : Bool) :
    (a ^^ m).toNat + 2 * (b ^^ (a && m)).toNat +
      4 * (c ^^ (b && (a && m))).toNat + 8 * (d ^^ (c && (b && (a && m)))).toNat =
      (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + m.toNat) % 16 := by
  revert a b c d m
  decide

theorem Counts.read_increment (c : Counts) (m i : Nat) :
    (c.increment m).read i = (c.read i + (m.testBit i).toNat) % 16 := by
  simp only [Counts.increment, Counts.read, Nat.testBit_xor, Nat.testBit_and]
  exact addBit_correct _ _ _ _ _

def count (masks : List Nat) : Counts :=
  masks.foldr (fun m c => c.increment m) ⟨0, 0, 0, 0⟩

theorem read_count (masks : List Nat) (i : Nat) :
    (count masks).read i = (masks.countP (·.testBit i)) % 16 := by
  induction masks with
  | nil => simp [count, Counts.read]
  | cons m masks ih =>
    simp only [count, List.foldr_cons, Counts.read_increment]
    change ((count masks).read i + _) % 16 = _
    rw [ih, List.countP_cons]
    cases m.testBit i <;> simp [Nat.mod_add_mod]

private def matchBit (vertices plane : Nat) (value : Bool) : Nat :=
  if value then plane else vertices ^^^ plane

def Counts.equalTo (c : Counts) (vertices target : Nat) : Nat :=
  vertices &&& matchBit vertices c.low (target.testBit 0) &&&
    matchBit vertices c.second (target.testBit 1) &&&
    matchBit vertices c.third (target.testBit 2) &&&
    matchBit vertices c.high (target.testBit 3)

private theorem testBit_matchBit (u m j : Nat) (v : Bool) (hu : u.testBit j = true) :
    (matchBit u m v).testBit j = (m.testBit j == v) := by
  simp only [matchBit]
  cases v <;> simp [hu]

private theorem eq_nibble {u v : Nat} (hu : u < 16) (hv : v < 16)
    (h₀ : u.testBit 0 = v.testBit 0) (h₁ : u.testBit 1 = v.testBit 1)
    (h₂ : u.testBit 2 = v.testBit 2) (h₃ : u.testBit 3 = v.testBit 3) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 4
  · interval_cases i <;> assumption
  · rw [Nat.testBit_lt_two_pow (show u < 2^i from hu.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 4 ≤ i by omega))),
      Nat.testBit_lt_two_pow (show v < 2^i from hv.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 4 ≤ i by omega)))]

private theorem nibble_read_bits (a b c d : Bool) :
    let n := a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat
    n < 16 ∧ n.testBit 0 = a ∧ n.testBit 1 = b ∧ n.testBit 2 = c ∧ n.testBit 3 = d := by
  revert a b c d
  decide

theorem Counts.testBit_equalTo (c : Counts) (u target i : Nat) (ht : target < 16) :
    (c.equalTo u target).testBit i = (u.testBit i && (c.read i == target)) := by
  simp only [Counts.equalTo, Nat.testBit_and]
  by_cases hu : u.testBit i = true
  · obtain ⟨hn, h₀, h₁, h₂, h₃⟩ : c.read i < 16 ∧ (c.read i).testBit 0 = c.low.testBit i ∧
        (c.read i).testBit 1 = c.second.testBit i ∧ (c.read i).testBit 2 = c.third.testBit i ∧
        (c.read i).testBit 3 = c.high.testBit i := nibble_read_bits _ _ _ _
    rw [hu]
    simp only [Bool.true_and, testBit_matchBit _ _ _ _ hu, ← h₀, ← h₁, ← h₂, ← h₃]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ => eq_nibble hn ht ha hb hc hd,
      fun h => h ▸ ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩⟩
  · simp [Bool.eq_false_iff.mpr hu]

theorem testBit_count_equalTo (masks : List Nat) (u target i : Nat)
    (hlen : masks.length < 16) (ht : target < 16) :
    ((count masks).equalTo u target).testBit i =
      (u.testBit i && (masks.countP (·.testBit i) == target)) := by
  rw [Counts.testBit_equalTo _ _ _ _ ht, read_count,
    Nat.mod_eq_of_lt (List.countP_le_length.trans_lt hlen)]

private def comparePlane (plane lower : Nat) (threshold : Bool) : Nat :=
  if threshold then plane &&& lower else plane ||| lower

def Counts.atLeast (c : Counts) (vertices target : Nat) : Nat :=
  vertices &&& comparePlane c.high
    (comparePlane c.third (comparePlane c.second (comparePlane c.low vertices (target.testBit 0))
      (target.testBit 1)) (target.testBit 2)) (target.testBit 3)

private theorem compareBits_correct (a b c d : Bool) (n : Fin 16) :
    (if n.val.testBit 3 then d && (if n.val.testBit 2 then c && (if n.val.testBit 1 then b &&
      (if n.val.testBit 0 then a else true) else b || (if n.val.testBit 0 then a else true))
      else c || (if n.val.testBit 1 then b && (if n.val.testBit 0 then a else true)
        else b || (if n.val.testBit 0 then a else true)))
      else d || (if n.val.testBit 2 then c && (if n.val.testBit 1 then b &&
        (if n.val.testBit 0 then a else true) else b || (if n.val.testBit 0 then a else true))
        else c || (if n.val.testBit 1 then b && (if n.val.testBit 0 then a else true)
          else b || (if n.val.testBit 0 then a else true)))) =
    decide (n.val ≤ a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat) := by
  revert a b c d n
  decide

private theorem testBit_comparePlane (m r i : Nat) (b : Bool) :
    (comparePlane m r b).testBit i =
      (if b then m.testBit i && r.testBit i else m.testBit i || r.testBit i) := by
  cases b <;> simp [comparePlane]

theorem Counts.testBit_atLeast (c : Counts) (u target i : Nat) (ht : target < 16) :
    (c.atLeast u target).testBit i = (u.testBit i && decide (target ≤ c.read i)) := by
  simp only [Counts.atLeast, Nat.testBit_and, testBit_comparePlane]
  cases hi : u.testBit i
  · simp
  · simp only [Bool.true_and, Bool.or_true, Bool.and_true]
    exact compareBits_correct _ _ _ _ ⟨target, ht⟩

/-- For each column, the bitsets of vertices with phases zero, one and two. -/
structure Stripes where
  zero : Fin 15 → Nat
  one : Fin 15 → Nat
  two : Fin 15 → Nat

def Stripes.ofRows (rows : List PackedPhaseRow) : Stripes :=
  ⟨fun j => vertexMask (fun u => (PackedRow.zero u).testBit j.val) rows,
   fun j => vertexMask (fun u => (PackedRow.one u).testBit j.val) rows,
   fun j => vertexMask (fun u => (PackedRow.two u).testBit j.val) rows⟩

/-- A column of a Boolean mask obtained by taking the union of three specified
phase predicates. -/
private def Stripes.select (s : Stripes) (a b c : Nat) (j : Fin 15) : Nat :=
  (if a.testBit j.val then s.zero j else 0) |||
  (if b.testBit j.val then s.one j else 0) |||
  (if c.testBit j.val then s.two j else 0)

private theorem Stripes.testBit_select (rows : List PackedPhaseRow) (i : Nat)
    (v : PackedPhaseRow) (hv : rows[i]? = some v) (a b c : Nat) (j : Fin 15) :
    ((Stripes.ofRows rows).select a b c j).testBit i =
      ((a &&& (PackedRow.zero v)) ||| (b &&& (PackedRow.one v)) ||| (c &&& (PackedRow.two v))).testBit j.val := by
  simp only [Stripes.select, Stripes.ofRows, Nat.testBit_or, Nat.testBit_and]
  split <;> split <;> split <;>
    simp_all [testBit_vertexMask]

private def phaseCount (s : Stripes) (a b c : Nat) : Counts :=
  count ((List.finRange 15).map (s.select a b c))

private theorem read_phaseCount (rows : List PackedPhaseRow) (i : Nat)
    (v : PackedPhaseRow) (hv : rows[i]? = some v) (a b c : Nat) :
    (phaseCount (Stripes.ofRows rows) a b c).read i =
      popcount15Fast (((a &&& (PackedRow.zero v)) ||| (b &&& (PackedRow.one v)) ||| (c &&& (PackedRow.two v))) % 32768) := by
  rw [phaseCount, read_count, List.countP_map]
  rw [Nat.mod_eq_of_lt (List.countP_le_length.trans_lt (by decide : (List.finRange 15).length < 16)),
    popcount15Fast_eq _ (Nat.mod_lt _ (by decide))]
  congr 1
  funext j
  change ((Stripes.ofRows rows).select a b c j).testBit i =
    (Nat.testBit (_ % (2^15)) j.val)
  rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and,
    Stripes.testBit_select rows i v hv]

/-- The union of the allowed difference-count profiles in both directions. -/
def orthogonalMask (s : Stripes) (vertices : Nat) (u : PackedPhaseRow) : Nat :=
  (phaseCount s (PackedRow.zero u) (PackedRow.one u) (PackedRow.two u)).equalTo vertices 5 &&&
  (phaseCount s (PackedRow.one u) (PackedRow.two u) (PackedRow.zero u)).equalTo vertices 5 &&&
  (phaseCount s (PackedRow.two u) (PackedRow.zero u) (PackedRow.one u)).equalTo vertices 5

theorem testBit_orthogonalMask (rows : List PackedPhaseRow) (vertices : Nat)
    (u v : PackedPhaseRow) (i : Nat) (hv : rows[i]? = some v) (hi : vertices.testBit i = true) :
    (orthogonalMask (Stripes.ofRows rows) vertices u).testBit i = packedAdj u v := by
  rw [orthogonalMask, Nat.testBit_and, Nat.testBit_and]
  simp only [Counts.testBit_equalTo _ _ _ _ (by decide : (5 : Nat) < 16), hi, Bool.true_and,
    read_phaseCount rows i v hv]
  unfold packedAdj
  rw [← fastTest_eq, ← fastTest_eq]
  simp only [fastTest]
  ac_rfl

private def maxViolation (t : Fin 5) : List (Nat × Nat × Nat) :=
  match t.val with
  | 1 => [(13, 0, 0)]
  | 2 => [(11, 0, 0), (10, 5, 0)]
  | 3 => [(10, 0, 0), (9, 4, 2), (9, 5, 0), (8, 6, 0)]
  | _ => []

private def unionMask (xs : List Nat) : Nat := xs.foldr (· ||| ·) 0

private theorem testBit_unionMask (xs : List Nat) (i : Nat) :
    (unionMask xs).testBit i = xs.any (fun x => x.testBit i) := by
  induction xs with
  | nil => simp [unionMask]
  | cons x xs ih => simp [unionMask] at ih ⊢; rw [ih]

private def profileMask (a b c : Counts) (vertices : Nat) (lo : Nat × Nat × Nat) : Nat :=
  a.atLeast vertices lo.1 &&& b.atLeast vertices lo.2.1 &&& c.atLeast vertices lo.2.2

private def permutations (p : Nat × Nat × Nat) : List (Nat × Nat × Nat) :=
  let (a,b,c) := p
  [(a,b,c), (a,c,b), (b,a,c), (b,c,a), (c,a,b), (c,b,a)]

private def forbiddenProfiles (t : Fin 5) : List (Nat × Nat × Nat) :=
  (maxViolation t).flatMap permutations

private theorem forbiddenProfiles_valid (t : Fin 5) (p : Nat × Nat × Nat)
    (hp : p ∈ forbiddenProfiles t) :
    p.1 < 16 ∧ p.2.1 < 16 ∧ p.2.2 < 16 ∧
      normalTripleScore t < p.1*p.1 + p.2.1*p.2.1 + p.2.2*p.2.2 := by
  have h : ∀ t : Fin 5, (forbiddenProfiles t).all (fun p =>
      decide (p.1 < 16 ∧ p.2.1 < 16 ∧ p.2.2 < 16 ∧
        normalTripleScore t < p.1*p.1 + p.2.1*p.2.1 + p.2.2*p.2.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (h t) p hp)

/-- Exclude incompatible sums of a fixed pair and a candidate, in parallel.
Every forbidden count profile violates the normalized triple cut. -/
def scoreMask (t : Fin 5) (s : Stripes) (vertices : Nat) (u : PackedPhaseRow) : Nat :=
  let a := phaseCount s (PackedRow.zero u) (PackedRow.two u) (PackedRow.one u)
  let b := phaseCount s (PackedRow.one u) (PackedRow.zero u) (PackedRow.two u)
  let c := phaseCount s (PackedRow.two u) (PackedRow.one u) (PackedRow.zero u)
  vertices ^^^ unionMask ((forbiddenProfiles t).map (profileMask a b c vertices))

theorem testBit_scoreMask_of_le (t : Fin 5) (rows : List PackedPhaseRow) (vertices : Nat)
    (u v : PackedPhaseRow) (i : Nat) (hv : rows[i]? = some v) (hi : vertices.testBit i = true)
    (h : packedScore (packedAdd u v) ≤ normalTripleScore t) :
    (scoreMask t (Stripes.ofRows rows) vertices u).testBit i = true := by
  simp only [scoreMask, Nat.testBit_xor, hi, Bool.true_bne, Bool.not_eq_true',
    testBit_unionMask, List.any_eq_false]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨ha, hb, hc, hcut⟩ := forbiddenProfiles_valid t q hq
  simp only [profileMask, Nat.testBit_and, Counts.testBit_atLeast _ _ _ _ ha,
    Counts.testBit_atLeast _ _ _ _ hb, Counts.testBit_atLeast _ _ _ _ hc, hi, Bool.true_and,
    read_phaseCount rows i v hv]
  intro hbad
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
  have ha := Nat.mul_le_mul hbad.1.1 hbad.1.1
  have hb := Nat.mul_le_mul hbad.1.2 hbad.1.2
  have hc := Nat.mul_le_mul hbad.2 hbad.2
  have hh := Nat.add_le_add (Nat.add_le_add ha hb) hc
  simp only [packedScore, packedAdd, ← fastCount_eq, pow_two] at h
  apply (not_le_of_gt hcut) (hh.trans _)
  convert h using 1 <;> ac_rfl

private theorem packedAdd_assoc (u v w : PackedPhaseRow) :
    packedAdd (packedAdd u v) w = packedAdd u (packedAdd v w) := by
  apply PackedRow.ext <;> apply Nat.eq_of_testBit_eq <;> intro j <;>
    simp only [packedAdd, Nat.testBit_or, Nat.testBit_and] <;> grind

/-- Compute a superset of the permitted neighbours of a fixed row. The graph
uses the orthogonality conditions and the three maximal-triple constraints. -/
def neighbourMask (t : Fin 5) (s : Stripes) (vertices : Nat) (u : PackedPhaseRow) : Nat :=
  orthogonalMask s vertices u &&&
  scoreMask t s vertices (packedAdd (pack (0 : PhaseRow)) u) &&&
  scoreMask t s vertices (packedAdd (pack second) u) &&&
  scoreMask t s vertices (packedAdd (pack (third t)) u)

theorem testBit_neighbourMask_of_permitted (t : Fin 5) (rows : List PackedPhaseRow)
    (vertices : Nat) (u v : PackedPhaseRow) (i : Nat) (hv : rows[i]? = some v)
    (hi : vertices.testBit i = true) (h : permittedEdge t u v = true) :
    (neighbourMask t (Stripes.ofRows rows) vertices u).testBit i = true := by
  simp only [permittedEdge, tripleTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ho, h₀⟩, h₁⟩, h₂⟩ := h
  simp only [neighbourMask, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨⟨⟨(testBit_orthogonalMask rows vertices u v i hv hi).trans ho, ?_⟩, ?_⟩, ?_⟩ <;>
    apply testBit_scoreMask_of_le t rows vertices _ v i hv hi <;>
    rw [packedAdd_assoc] <;> assumption

end CapacityBitset

end Det15.OrthogonalCapacity
