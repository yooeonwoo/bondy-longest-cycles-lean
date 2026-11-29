/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.Defs

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

/-- Collect the counts on the two intervals of the cycle and the vertices
outside them. The two distinguished ending vertices contribute the two
exceptions to the attachment count. -/
theorem three_vertex_degree_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (U W K : Finset V) (A : V → Prop) [DecidablePred A]
    (x y z a b : V) (hz : z ∈ K) (dis : Disjoint U W) (hK : Disjoint (U ∪ W) K)
    (hx : ∀ t ∈ K, ¬G.Adj x t) (hy : ∀ t ∈ K, ¬G.Adj y t)
    (ho : ∀ t, t ∉ U → t ∉ W → t ∉ K → G.Adj x t → ¬G.Adj y t)
    (hclosed : ∀ t, G.Adj z t → t ∈ K ∨ (t ∈ U ∪ W ∧ A t))
    (hU : (U.filter (G.Adj x)).card + (U.filter (G.Adj y)).card + ((U.erase b).filter A).card ≤ U.card)
    (hW : (W.filter (G.Adj x)).card + (W.filter (G.Adj y)).card + ((W.erase a).filter A).card ≤ W.card) :
    G.degree x + G.degree y + G.degree z ≤ Fintype.card V + 1 := by
  let O := (U ∪ W ∪ K)ᶜ
  have out (t : V) : t ∈ O ↔ t ∉ U ∧ t ∉ W ∧ t ∉ K := by simp [O]
  have degree (v : V) (hn : ∀ t ∈ K, ¬G.Adj v t) : G.degree v ≤
      (U.filter (G.Adj v)).card + (W.filter (G.Adj v)).card + (O.filter (G.Adj v)).card := by
    have sub : G.neighborFinset v ⊆ U.filter (G.Adj v) ∪ W.filter (G.Adj v) ∪ O.filter (G.Adj v) := by
      intro t ht
      have adj := (G.mem_neighborFinset _ _).mp ht
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hu : t ∈ U
      · exact Or.inl (Or.inl ⟨hu, adj⟩)
      by_cases hw : t ∈ W
      · exact Or.inl (Or.inr ⟨hw, adj⟩)
      exact Or.inr ⟨(out _).mpr ⟨hu, hw, fun h => hn t h adj⟩, adj⟩
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have degZ : G.degree z ≤ (K.card - 1) + (U.filter A).card + (W.filter A).card := by
    have sub : G.neighborFinset z ⊆ K.erase z ∪ U.filter A ∪ W.filter A := by
      intro t ht
      have adj := (G.mem_neighborFinset _ _).mp ht
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      rcases hclosed t adj with hh | ⟨h, hh⟩
      · exact Or.inl (Or.inl ⟨adj.ne.symm, hh⟩)
      · rcases Finset.mem_union.mp h with h | h
        · exact Or.inl (Or.inr ⟨h, hh⟩)
        · exact Or.inr ⟨h, hh⟩
    rw [← Finset.card_erase_of_mem hz]
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have outside : (O.filter (G.Adj x)).card + (O.filter (G.Adj y)).card ≤ O.card := by
    have dd : Disjoint (O.filter (G.Adj x)) (O.filter (G.Adj y)) := Finset.disjoint_left.mpr (by
      intro t ht ht'
      obtain ⟨h, ex⟩ := Finset.mem_filter.mp ht
      obtain ⟨u, w, k⟩ := (out t).mp h
      exact ho t u w k ex (Finset.mem_filter.mp ht').2)
    rw [← Finset.card_union_of_disjoint dd]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have erase (F : Finset V) (v : V) : (F.filter A).card ≤ ((F.erase v).filter A).card + 1 := by
    apply (Finset.card_le_card (t := insert v ((F.erase v).filter A)) ?_).trans (Finset.card_insert_le ..)
    intro t ht
    by_cases e : t = v
    · simp [e]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨e, (Finset.mem_filter.mp ht).1⟩, (Finset.mem_filter.mp ht).2⟩)
  have tot := Finset.card_add_card_compl (U ∪ W ∪ K)
  rw [Finset.card_union_of_disjoint hK, Finset.card_union_of_disjoint dis] at tot
  have htot : U.card + W.card + K.card + O.card = Fintype.card V := tot
  have nz := Finset.card_pos.mpr (show K.Nonempty from ⟨_, hz⟩)
  have e₁ := erase U b
  have e₂ := erase W a
  have dx := degree x hx
  have dy := degree y hy
  omega

end BondyLongestCycles
