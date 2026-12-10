import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Logic.Equiv.Fin.Basic

namespace Det15

/-- Every finite connected graph admits an ordering in which each vertex after
the first has a neighbour among the earlier vertices. -/
theorem exists_connected_order {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    ∃ p : Equiv.Perm (Fin n), ∀ j, 0 < j.val → ∃ i, i < j ∧ G.Adj (p i) (p j) := by
  classical
  induction n with
  | zero => exact ⟨Equiv.refl _, fun j => Fin.elim0 j⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨Equiv.refl _, fun j hj => ?_⟩
      omega
    | succ n =>
      obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
      let e : Fin (n + 1) ≃ {w : Fin (n + 2) | w ∈ ({v}ᶜ : Set (Fin (n+2)))} :=
        finSuccAboveEquiv v
      let D := (G.induce ({v}ᶜ : Set (Fin (n+2)))).comap e
      have hD : D.Connected := (SimpleGraph.Iso.comap e _).connected_iff.mpr hv
      obtain ⟨q, hq⟩ := ih D hD
      let p : Equiv.Perm (Fin (n+2)) :=
        (finSuccEquiv' (Fin.last (n+1))).trans ((Equiv.optionCongr q).trans (finSuccEquiv' v).symm)
      have hl : p (Fin.last (n+1)) = v := by simp [p]
      have hc (i : Fin (n+1)) : p i.castSucc = v.succAbove (q i) := by
        simp [p, finSuccEquiv'_last_apply_castSucc]
      refine ⟨p, fun j => Fin.lastCases ?_ (fun t ht => ?_) j⟩
      · intro _
        obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
        have hwv : w ≠ v := fun h => hw.ne h.symm
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hwv
        refine ⟨(q.symm k).castSucc, Fin.castSucc_lt_last _, ?_⟩
        rw [hl, hc, q.apply_symm_apply, hk]
        exact hw.symm
      · obtain ⟨i, hit, hadj⟩ := hq t ht
        refine ⟨i.castSucc, hit, ?_⟩
        rw [hc, hc]
        exact hadj

end Det15
