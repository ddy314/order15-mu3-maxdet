import Det15.ComponentQuotient

namespace Det15

open Finset
open scoped Matrix

/-- Connected-order unit trees. At each step a new vertex is attached by one
unit edge, whose label is switched to one. -/
def unitTreeCatalogue : (n : ℕ) → List (ComponentMatrix n)
  | 0 => [fun i => Fin.elim0 i]
  | 1 => [fun _ _ => 5]
  | n + 2 => (unitTreeCatalogue (n+1)).flatMap fun A =>
      (List.finRange (n+1)).map fun k => borderComponent A (fun i => if i = k then 1 else 0)

private theorem edgeAlphabet_norm_one_mem_sixthRoots {z : Eisenstein}
    (h : z ∈ edgeAlphabet) (hunit : z.norm = 1) : z ∈ sixthRoots := by
  have hcheck : edgeAlphabet.all (fun z => decide (z.norm = 1 → z ∈ sixthRoots)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hcheck z h) hunit

/-- A connected-order matrix with the minimum number of units of weight
belongs to the unit-tree enumeration after switching. -/
theorem unitTreeCatalogue_complete_ordered {n : ℕ} (A : ComponentMatrix n)
    (hd : ∀ i, A i i = 5) (hs : ∀ i j, A j i = star (A i j))
    (hl : ∀ i j, i < j → A i j ∈ edgeAlphabet)
    (ho : ∀ j, 0 < j.val → ∃ i, i < j ∧ A i j ≠ 0)
    (hw : componentWeight A = (n : ℤ)-1) :
    ∃ s : Fin n → Eisenstein, (∀ i, s i ∈ sixthRoots) ∧ switchComponent A s ∈ unitTreeCatalogue n := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    apply List.mem_singleton.mpr
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      have hunit : (1 : Eisenstein) ∈ sixthRoots := by decide
      refine ⟨fun _ => 1, fun _ => hunit, ?_⟩
      apply List.mem_singleton.mpr
      apply Matrix.ext
      intro i j
      have he : i = j := Fin.ext (by omega)
      subst j
      simp [switchComponent, hd]
    | succ n =>
      let N := n+1
      let P := dropLast A
      let l := Fin.last N
      let x (i : Fin N) := A i.castSucc l
      have hpord (j : Fin N) (hj : 0 < j.val) : ∃ i, i < j ∧ P i j ≠ 0 := by
        obtain ⟨i,hi,hz⟩ := ho j.castSucc hj
        let k : Fin N := ⟨i.val, lt_trans hi j.isLt⟩
        have he : k.castSucc = i := rfl
        exact ⟨k,hi, by simpa only [P, dropLast, Matrix.submatrix_apply, he] using hz⟩
      obtain ⟨k,hkl,hk0⟩ := ho l (by simp [l, N])
      let k' : Fin N := ⟨k.val, hkl⟩
      have hke : k'.castSucc = k := rfl
      have hk : x k' ≠ 0 := by rwa [show x k' = A k l from congrArg (fun i => A i l) hke]
      have hnpos : 0 < (x k').norm :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun h => hk (norm_eq_zero.mp h)))
      have hsums : componentWeight P + ∑ i : Fin N, (x i).norm = (N : ℤ) := by
        calc
          _ = componentWeight A := (componentWeight_succ A).symm
          _ = _ := by rw [hw]; push_cast; simp [N]
      have hmin := component_order_le_weight_add_one P hpord
      have ht := sum_erase_add (s := univ) (fun i : Fin N => (x i).norm) (mem_univ k')
      have ht_pos : 0 ≤ ∑ i ∈ univ.erase k', (x i).norm := sum_nonneg (fun _ _ => norm_nonneg _)
      have hP : componentWeight P = (N : ℤ)-1 := by omega
      have hunit : (x k').norm = 1 := by omega
      have hzero (i : Fin N) (hi : i ≠ k') : x i = 0 := by
        have hsumzero : ∑ i ∈ univ.erase k', (x i).norm = 0 := by omega
        exact norm_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg (x i))).mp
          hsumzero i (mem_erase.mpr ⟨hi,mem_univ _⟩))
      obtain ⟨s,hs',hmem⟩ := ih P (fun i => hd _) (fun i j => hs _ _)
        (fun i j h => hl _ _ h) hpord hP
      let y (i : Fin N) := star (s i) * x i
      have hx : x k' ∈ sixthRoots := edgeAlphabet_norm_one_mem_sixthRoots (hl _ _ (Fin.castSucc_lt_last _)) hunit
      have hy : y k' ∈ sixthRoots := sixthRoots_mul (sixthRoots_star (hs' k')) hx
      let v := star (y k')
      have hv : v ∈ sixthRoots := sixthRoots_star hy
      let t : Fin (N+1) → Eisenstein := Fin.snoc (α := fun _ => Eisenstein) s v
      have ht' (i : Fin (N+1)) : t i ∈ sixthRoots := by
        cases i using Fin.lastCases with
        | last => simpa [t] using hv
        | cast i => simpa [t] using hs' i
      have he (i : Fin N) : y i * v = if i = k' then 1 else 0 := by
        by_cases hi : i = k'
        · subst i
          simp [v, mul_comm (y k') (star (y k')), sixthRoots_star_mul hy]
        · simp [hi, y, hzero i hi]
      have hswitch : borderComponent (switchComponent P s) (fun i => y i * v) =
          switchComponent A t := by
        have htLast : t (Fin.last (n + 1)) = v := by
          change t (Fin.last N) = v
          simp [t]
        have htCast (i : Fin N) : t i.castSucc = s i := by simp [t]
        apply Matrix.ext
        intro i j
        cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
          simp only [borderComponent, switchComponent, htLast, htCast, y, x, l, Fin.lastCases_last,
            Fin.lastCases_castSucc, Fin.snoc_last, Fin.snoc_castSucc, P, dropLast, Matrix.submatrix_apply]
        · rw [hd]
          calc
            5 = 5 * (star v * v) := by rw [sixthRoots_star_mul hv, mul_one]
            _ = _ := by ring
        · rw [hs]
          simp only [star_mul, star_star]
          ring
        · rfl
      refine ⟨t,ht',?_⟩
      rw [← hswitch, show (fun i => y i * v) = _ from funext he, unitTreeCatalogue]
      exact List.mem_flatMap.mpr ⟨_,hmem,List.mem_map.mpr ⟨k',List.mem_finRange _,rfl⟩⟩

/-- Every connected minimal-weight component of a competitive Gram is covered
by the small unit-tree catalogue. -/
theorem gram_component_in_unitTreeCatalogue {n : ℕ} (H : Exponents 15)
    (h : bound ≤ squaredDet H) (f : Fin n ↪ Fin 15) (A : ComponentMatrix n)
    (hd : ∀ i, A i i = 5) (hs : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hc : ∀ i j, rowColour H (f i) = rowColour H (f j))
    (hconn : (componentSupport A hs).Connected) (hw : componentWeight A = (n : ℤ)-1) :
    ∃ B ∈ unitTreeCatalogue n, ComponentEquivalent A B := by
  obtain ⟨p,hp⟩ := exists_connected_order _ hconn
  let M := A.submatrix p p
  let g := p.toEmbedding.trans f
  have hscale' : (rowGram H).submatrix g g = (3 : Eisenstein) • M :=
    congrArg (fun N : ComponentMatrix n => N.submatrix p p) hscale
  obtain ⟨s,hs',hmem⟩ := unitTreeCatalogue_complete_ordered M (fun i => hd (p i))
    (fun i j => hs (p i) (p j)) (componentLabels_of_edge_test H h g M
      (fun i => hd (p i)) (fun i j => hs (p i) (p j)) hscale'
      (fun i j => hc (p i) (p j)))
    (fun j hj => by obtain ⟨i,hi,he⟩ := hp j hj; exact ⟨i,hi,he.2⟩)
    ((componentWeight_perm A (Matrix.ext fun i j => (hs j i).symm) p).trans hw)
  exact ⟨switchComponent M s,hmem,p,s,hs',rfl⟩

end Det15
