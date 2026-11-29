/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.Defs

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

variable {V : Type*} {G : SimpleGraph V}

/-- Reverse the first segment and keep the last segment of a simple path.
Two endpoint chords close a cycle visiting exactly these retained vertices. -/
theorem close_two_pieces (A B : List V) (ha : A ≠ []) (hb : B ≠ [])
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj) (hn : (A ++ B).Nodup)
    (hs : G.Adj (A.head ha) (B.head hb)) (ht : G.Adj (B.getLast hb) (A.getLast ha))
    (hl : 3 ≤ A.length + B.length) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = A.length + B.length := by
  let L := A.reverse ++ B
  have hL : L ≠ [] := by simp [L, hb]
  have hrev : A.reverse.IsChain G.Adj := List.isChain_reverse.mpr (hA.imp fun _ _ h => h.symm)
  have chain : L.IsChain G.Adj := by
    apply hrev.append hB
    intro x hx y hy
    have hx' : A.head ha = x := by simpa [List.getLast?_reverse, List.head?_eq_some_head ha] using hx
    have hy' : B.head hb = y := by simpa [List.head?_eq_some_head hb] using hy
    exact hx' ▸ hy' ▸ hs
  let q := Walk.ofSupport L hL chain
  have hq : q.IsPath := Walk.IsPath.mk' (by
    simpa [q] using ((List.reverse_perm A).append_right B).nodup_iff.mpr hn)
  have hjoin : G.Adj (L.getLast hL) (L.head hL) := by
    simpa [L, List.getLast_append_of_ne_nil _ hb,
      List.head_append_of_ne_nil (show A.reverse ≠ [] by simpa using ha)] using ht
  have hlen : q.length + 1 = A.length + B.length := by
    simp only [q, Walk.length_ofSupport, L, List.length_append, List.length_reverse]
    omega
  refine ⟨_, .cons hjoin q, (Walk.cons_isCycle_iff q hjoin).mpr ⟨hq, ?_⟩, by simpa using hlen⟩
  intro h
  have := hq.length_eq_one_of_mem_edges (by simpa only [Sym2.eq_swap] using h)
  omega

theorem cycle_skipping_positions {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hij : i < j) (hj : j ≤ p.length) (ha : G.Adj u (p.getVert j))
    (hb : G.Adj v (p.getVert i)) (hl : 3 ≤ i + 1 + (p.length - j + 1)) :
    ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ w.length = i + 1 + (p.length - j + 1) := by
  let l := p.take i
  let r := p.drop j
  have lengths : l.support.length + r.support.length = i + 1 + (p.length - j + 1) := by
    simp [l, r, Walk.length_support, Walk.take_length, inf_eq_left.mpr (hij.le.trans hj)]
    omega
  have sub : (l.support ++ r.support).Sublist p.support := by
    simp only [l, r, Walk.support_take, Walk.drop_support_eq_support_drop_min, inf_eq_left.mpr hj]
    have q := (List.take_sublist_take_left (l := p.support) hij).append_right (p.support.drop j)
    simpa using q
  rw [← lengths] at hl ⊢
  apply close_two_pieces l.support r.support l.support_ne_nil r.support_ne_nil
    l.isChain_adj_support r.isChain_adj_support (hp.support_nodup.sublist sub) _ _ hl
  · simpa only [Walk.head_support] using ha
  · simpa only [Walk.getLast_support] using hb

end BondyLongestCycles
