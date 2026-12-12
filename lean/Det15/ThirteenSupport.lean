import Det15.PredecessorBound
import Det15.ComponentAssembly
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Finset.Sort

namespace Det15

open Finset
open scoped Matrix

private theorem colour_component_count_from_predecessors {n m : Nat} (H : Exponents 15)
    (c : Phase) (hc : (colourFibre H c).card = n)
    {k : Nat} (size : Fin k → Nat) (e : (Σ i, Fin (size i)) ≃ (colourFibre H c : Finset (Fin 15)))
    (hsize : ∀ i, 0 < size i)
    (hconn : ∀ c, ∃ p : Equiv.Perm (Fin (size c)), ∀ j, 0 < j.val →
      ∃ i, i < j ∧ rowGram H (e ⟨c, p i⟩).val (e ⟨c, p j⟩).val ≠ 0)
    (cert : ∀ (f : Fin n ≃ (colourFibre H c : Finset (Fin 15))) (S : Finset (Fin n)),
      m ≤ S.card → (∀ j ∈ S, ∃ i, i < j ∧ rowGram H (f i).val (f j).val ≠ 0) → False) :
    n+1-m ≤ k := by
  classical
  choose p hp using hconn
  let E := Lex (Σ i : Fin k, Fin (size i))
  have hE : Fintype.card E = n := by
    let s := colourFibre H c
    calc
      Fintype.card E = Fintype.card s :=
        Fintype.card_congr ((ofLex : E ≃ Σ i, Fin (size i)).trans e)
      _ = n := (Fintype.card_coe _).trans hc
  let o : Fin n ≃o E := Fintype.orderIsoFinOfCardEq E hE
  let f := o.toEquiv.trans ((ofLex : E ≃ Σ i, Fin (size i)).trans
    ((Equiv.sigmaCongrRight p).trans e))
  let b : Fin k ↪ Fin n :=
    ⟨fun i => o.symm (toLex ⟨i, ⟨0, hsize i⟩⟩), fun i j h =>
      congrArg Sigma.fst (o.symm.injective h)⟩
  let heads := univ.map b
  let s := (univ : Finset (Fin n)) \ heads
  by_contra! hk
  have hs : m ≤ s.card := by
    simp [s, heads, card_sdiff_of_subset (subset_univ _)]
    omega
  apply cert f s hs
  intro j hj
  have hn := (mem_sdiff.mp hj).2
  obtain ⟨i, j', he⟩ : ∃ (i : Fin k) (j' : Fin (size i)), o j = toLex ⟨i,j'⟩ := by
    exact ⟨(ofLex (o j)).1, (ofLex (o j)).2, rfl⟩
  have hj' : 0 < j'.val := by
    by_contra! he'
    have hz : j' = ⟨0, hsize i⟩ := Fin.ext (show j'.val = 0 by omega)
    have hb : b i = j := by
      change o.symm (toLex ⟨i, ⟨0, hsize i⟩⟩) = j
      rw [← hz, ← he, OrderIso.symm_apply_apply]
    exact hn (mem_map.mpr ⟨i, mem_univ _, hb⟩)
  obtain ⟨i', hlt, hzero⟩ := hp i j' hj'
  let x := o.symm (toLex ⟨i,i'⟩)
  have hox : o x = toLex ⟨i,i'⟩ := o.apply_symm_apply _
  have hlex : (toLex ⟨i,i'⟩ : E) < toLex ⟨i,j'⟩ := Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, hlt⟩)
  refine ⟨x, o.lt_iff_lt.mp (by rwa [hox, he]), ?_⟩
  have hf (z : Fin n) (a : Σ i, Fin (size i)) (hz : o z = toLex a) :
      f z = e ⟨a.1, p a.1 a.2⟩ := by
    change e ((Equiv.sigmaCongrRight p) (ofLex (o z))) = _
    rw [hz]
    rfl
  rwa [hf x ⟨i,i'⟩ hox, hf j ⟨i,j'⟩ he]

/-- A majority-component partition at order thirteen must have at least nine
blocks. Every connected block loses one factor (24/25) for each vertex
after its first vertex in a connected order. -/
theorem competitive_thirteen_component_count (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (c : Phase) (hc : (colourFibre H c).card = 13)
    {k : Nat} (size : Fin k → Nat) (e : (Σ i, Fin (size i)) ≃ (colourFibre H c : Finset (Fin 15)))
    (hsize : ∀ i, 0 < size i)
    (hconn : ∀ c, ∃ p : Equiv.Perm (Fin (size c)), ∀ j, 0 < j.val →
      ∃ i, i < j ∧ rowGram H (e ⟨c, p i⟩).val (e ⟨c, p j⟩).val ≠ 0) :
    9 ≤ k := by
  exact colour_component_count_from_predecessors H c hc size e hsize hconn
    (competitive_colour_thirteen_forbids_five_predecessors H ht c hc)

private theorem partition_cliques_of_bound {α : Type*} [DecidableEq α]
    (z : α → α → Prop) (hsym : ∀ {a b}, z a b → z b a) {k : Nat} (size : Fin k → Nat)
    (e : (Σ i, Fin (size i)) ↪ α) (hpos : ∀ i, 0 < size i)
    (hoff : ∀ a b : Σ i, Fin (size i), a.1 ≠ b.1 → z (e a) (e b))
    (hlow : 9 ≤ k)
    (hcap : ∀ t : Finset α, (∀ i ∈ t, ∀ j ∈ t, i ≠ j → z i j) → t.card ≤ 9) :
    k = 9 ∧ ∀ (i : Fin k) (a b : Fin (size i)), a ≠ b → ¬ z (e ⟨i,a⟩) (e ⟨i,b⟩) := by
  let root : Fin k ↪ α :=
    ⟨fun i => e ⟨i, ⟨0, hpos i⟩⟩, fun i j h =>
      congrArg Sigma.fst (e.injective h)⟩
  let roots := univ.map root
  have hhigh : k ≤ 9 := by
    have hh := hcap roots (by
      intro a ha b hb hab
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := mem_map.mp hb
      exact hoff _ _ (fun he => hab (congrArg root he)))
    simpa [roots] using hh
  have hk : k = 9 := by omega
  refine ⟨hk, ?_⟩
  intro i a b hab hz
  let u := e ⟨i,a⟩
  let v := e ⟨i,b⟩
  let O : Finset α := (univ.erase i).map root
  have huv : u ≠ v := by
    intro he
    have hp := e.injective he
    exact hab (eq_of_heq (Sigma.mk.inj_iff.mp hp).2)
  have houtside (j : Fin (size i)) : e ⟨i,j⟩ ∉ O := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_map.mp h
    exact (mem_erase.mp hx).1 (congrArg Sigma.fst (e.injective he))
  have hvs : v ∉ O := houtside b
  have hus : u ∉ insert v O := fun hu => (mem_insert.mp hu).elim huv (houtside a)
  let T := insert u (insert v O)
  have hcard : T.card = 10 := by
    rw [show T = insert u (insert v O) by rfl, card_insert_of_notMem hus,
      card_insert_of_notMem hvs, show O = (univ.erase i).map root by rfl, card_map,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk]
  have hpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → z x y := by
    intro x hx y hy hne
    simp only [T, mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact (hne rfl).elim
    · exact hz
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
      exact hoff _ _ (mem_erase.mp hj).1.symm
    · exact hsym hz
    · exact (hne rfl).elim
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
      exact hoff _ _ (mem_erase.mp hj).1.symm
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact hoff _ _ (mem_erase.mp hj).1
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact hoff _ _ (mem_erase.mp hj).1
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      obtain ⟨l,_,rfl⟩ := mem_map.mp hy
      exact hoff _ _ (fun h => hne (congrArg root h))
  have hh := hcap T hpair
  omega

private theorem exists_colour_support_partition {n : Nat} (H : Exponents 15) (c : Phase)
    (hc : (colourFibre H c).card = n) :
    ∃ (k : Nat) (size : Fin k → Nat) (e : (Σ i, Fin (size i)) ≃ (colourFibre H c : Finset (Fin 15))),
      (∀ i, 0 < size i) ∧
      (∀ a b : Σ i, Fin (size i), a.1 ≠ b.1 → rowGram H (e a).val (e b).val = 0) ∧
      (∀ i, ∃ p : Equiv.Perm (Fin (size i)), ∀ j, 0 < j.val →
        ∃ a, a < j ∧ rowGram H (e ⟨i,p a⟩).val (e ⟨i,p j⟩).val ≠ 0) := by
  classical
  let s := colourFibre H c
  have hsc : Fintype.card s = n := (Fintype.card_coe s).trans hc
  let q : Fin n ≃ s := (finCongr hsc.symm).trans (Fintype.equivFin s).symm
  let A : ComponentMatrix n := (rowGram H).submatrix (fun i => (q i).val) (fun i => (q i).val)
  have hstar : ∀ i j, A j i = star (A i j) := fun i j => (rowGram_star_apply H _ _).symm
  obtain ⟨k,size,p,_,hzero,hconn⟩ := exists_component_partition A hstar
  let e := p.trans q
  have hpos (i : Fin k) : 0 < size i := by
    have hn : Nonempty (Fin (size i)) := (hconn i).nonempty
    exact Fin.pos_iff_nonempty.mpr hn
  refine ⟨k, size, e, hpos, ?_, ?_⟩
  · intro a b h
    simpa only [A, Matrix.submatrix_apply, e, Equiv.trans_apply] using hzero a b h
  · intro i
    obtain ⟨r,hr⟩ := exists_connected_order (n := size i) _ (hconn i)
    refine ⟨r,fun j hj => (hr j hj).imp ?_⟩
    intro a ha
    refine ⟨ha.1, ?_⟩
    have hh := ha.2.2
    simpa only [A, Matrix.submatrix_apply, e, Equiv.trans_apply] using hh


/-- Under the capacity-nine hypothesis, the thirteen-row majority support
has exactly nine components, and each of those components is complete. -/
theorem competitive_thirteen_complete_components (H : Exponents 15) (ht : bound ≤ squaredDet H)
    (c : Phase) (hc : (colourFibre H c).card = 13)
    (hcap : ∀ t : Finset (Fin 15),
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → rowGram H i j = 0) → t.card ≤ 9) :
    ∃ (k : Nat) (size : Fin k → Nat) (e : (Σ i, Fin (size i)) ≃ (colourFibre H c : Finset (Fin 15))),
      k = 9 ∧ (∀ i, 0 < size i) ∧
      (∀ a b : Σ i, Fin (size i), a.1 ≠ b.1 → rowGram H (e a).val (e b).val = 0) ∧
      ∀ (i : Fin k) (a b : Fin (size i)), a ≠ b →
        rowGram H (e ⟨i,a⟩).val (e ⟨i,b⟩).val ≠ 0 := by
  obtain ⟨k,size,e,hpos,hoff,hconn⟩ := exists_colour_support_partition H c hc
  have hlow := competitive_thirteen_component_count H ht c hc size e hpos hconn
  let f : (Σ i, Fin (size i)) ↪ Fin 15 :=
    e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hsym {a b : Fin 15} (hz : rowGram H a b = 0) : rowGram H b a = 0 := by
    exact (rowGram_star_apply H a b).symm.trans (by rw [hz, star_zero])
  have h := partition_cliques_of_bound (fun x y => rowGram H x y = 0) hsym
    size f hpos hoff hlow hcap
  exact ⟨k, size, e, h.1, hpos, hoff, h.2⟩

end Det15
