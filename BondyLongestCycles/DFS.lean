/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles.DFS

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Circumference convention in the paper's DFS degree estimates. -/
noncomputable def paperCircumference (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  max 2 G.circumference

omit [Fintype V] [DecidableEq V] in
theorem paperCircumference_of_acyclic (h : G.IsAcyclic) : paperCircumference G = 2 := by
  have hempty : G.cycleLengths = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro n ⟨v, c, hc, rfl⟩
    exact h c hc
  simp [paperCircumference, SimpleGraph.circumference, hempty]

omit [DecidableEq V] in
theorem cycle_length_le {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    c.length ≤ G.circumference := by
  apply le_csSup (s := G.cycleLengths)
  · refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨w, q, hq, rfl⟩
    simpa [Walk.length_support] using hq.support_nodup.length_le_card
  · exact ⟨v, c, hc, rfl⟩

omit [DecidableEq V] in
theorem paperCircumference_of_cycle {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    paperCircumference G = G.circumference :=
  max_eq_right ((by omega : 2 ≤ 3).trans (hc.three_le_length.trans (cycle_length_le hc)))

omit [DecidableEq V] in
/-- In a path, a chord from its first vertex to position `i ≥ 2` closes a cycle
of length `i + 1`. This also bounds the position in a forest. -/
theorem index_lt_paperCircumference {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i : ℕ} (hi : i ≤ p.length) (ha : G.Adj u (p.getVert i)) :
    i < paperCircumference G := by
  by_cases h : 2 ≤ i
  · let q := p.take i
    have hq : q.IsPath := hp.take i
    have he : q.length = i := by simp [q, Walk.take_length, inf_eq_left.mpr hi]
    have hc : (Walk.cons ha.symm q).IsCycle := by
      apply (Walk.cons_isCycle_iff q ha.symm).mpr
      refine ⟨hq, fun hd => ?_⟩
      have := hq.length_eq_one_of_mem_edges (by simpa only [Sym2.eq_swap] using hd)
      omega
    have le := cycle_length_le hc
    simp only [Walk.length_cons, he] at le
    exact lt_of_lt_of_le (by omega : i < G.circumference) (le_max_right _ _)
  · exact lt_of_lt_of_le (by omega : i < 2) (le_max_left _ _)

/-- The first vertex has at most `c(G) − 1` neighbors on a simple path
starting there, with the paper's forest convention. -/
theorem endpoint_neighbors_bound {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (p.support.toFinset.filter (G.Adj u)).card ≤ paperCircumference G - 1 := by
  let q := p.take (paperCircumference G - 1)
  have sub : p.support.toFinset.filter (G.Adj u) ⊆ q.support.tail.toFinset := by
    intro z hz
    obtain ⟨hz, hadj⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hz)
    have bound := index_lt_paperCircumference hp hi hadj
    have hle : i ≤ paperCircumference G - 1 := by omega
    have m := q.getVert_mem_support i
    have he : q.getVert i = p.getVert i := by simp [q, Walk.take_getVert, inf_eq_right.mpr hle]
    rw [he, q.mem_support_iff] at m
    exact List.mem_toFinset.mpr (m.resolve_left hadj.ne.symm)
  apply (Finset.card_le_card sub).trans
  rw [List.toFinset_card_of_nodup (hp.take _).support_nodup.tail]
  simp [Walk.length_support, Walk.take_length]

omit [DecidableEq V] in
/-- In a tree, the degree estimate in the second clause of the DFS lemma is
an equality for a Hamilton path, for which all vertices are selected. -/
theorem hamiltonian_tree_degree_sum (h : G.IsTree) {p : ℕ} (hp : p = Fintype.card V) :
    ∑ v, G.degree v = (2 * paperCircumference G - 2) * (p - 1) := by
  rw [paperCircumference_of_acyclic h.isAcyclic, hp, G.sum_degrees_eq_twice_card_edges,
    ← h.card_edgeFinset]
  simp

/-- For an interior vertex, apply the endpoint estimate separately toward each end. -/
theorem neighbors_on_path_bound {u v z : V} {p : G.Walk u v}
    (hp : p.IsPath) (hz : z ∈ p.support) :
    (p.support.toFinset.filter (G.Adj z)).card ≤ 2 * (paperCircumference G - 1) := by
  obtain ⟨s, t, hs, ht, rfl⟩ := hp.mem_support_iff_exists_append.mp hz
  let left := s.reverse.support.toFinset.filter (G.Adj z)
  let right := t.support.toFinset.filter (G.Adj z)
  have hl : left.card ≤ paperCircumference G - 1 := endpoint_neighbors_bound hs.reverse
  have hr : right.card ≤ paperCircumference G - 1 := endpoint_neighbors_bound ht
  have incl : (s.append t).support.toFinset.filter (G.Adj z) ⊆ left ∪ right := by
    intro x hx
    simp only [Finset.mem_filter, List.mem_toFinset, Walk.mem_support_append_iff] at hx
    rcases hx with ⟨h | h, hzx⟩
    · exact Finset.mem_union_left _ (by simp [left, h, hzx])
    · exact Finset.mem_union_right _ (by simp [right, h, hzx])
  have hle := (Finset.card_le_card incl).trans (Finset.card_union_le left right)
  omega

/-- Estimate (b) in the degree-sum lemma. The two endpoints receive one
allowance each and every remaining selected vertex receives two. -/
theorem degree_sum_on_path {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hne : u ≠ v)
    {s : Finset V} (hs : s ⊆ p.support.toFinset) (hu : u ∈ s) (hv : v ∈ s) :
    ∑ z ∈ s, (p.support.toFinset.filter (G.Adj z)).card ≤
      (2 * s.card - 2) * (paperCircumference G - 1) := by
  let d := fun z => (p.support.toFinset.filter (G.Adj z)).card
  let b := paperCircumference G - 1
  let t := (s.erase u).erase v
  have hu' : d u ≤ b := endpoint_neighbors_bound hp
  have hv' : d v ≤ b := by simpa [d, b] using endpoint_neighbors_bound hp.reverse
  have hvi : v ∈ s.erase u := Finset.mem_erase.mpr ⟨hne.symm, hv⟩
  have ht : t.card + 2 = s.card := by
    have h1 := Finset.card_erase_add_one hu
    have h2 := Finset.card_erase_add_one hvi
    change ((s.erase u).erase v).card + 2 = s.card
    omega
  have hsum : (∑ z ∈ t, d z) ≤ t.card * (2 * b) := by
    calc
      _ ≤ ∑ _z ∈ t, 2 * b := by
        apply Finset.sum_le_sum
        intro z hz
        have hzs := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        exact neighbors_on_path_bound hp (List.mem_toFinset.mp (hs hzs))
      _ = _ := by simp
  change ∑ z ∈ s, d z ≤ _
  rw [← Finset.add_sum_erase s d hu, ← Finset.add_sum_erase (s.erase u) d hvi]
  change d u + (d v + ∑ z ∈ t, d z) ≤ (2 * s.card - 2) * b
  calc
    _ ≤ b + (b + t.card * (2 * b)) := by omega
    _ = _ := by rw [← ht]; simp [Nat.mul_add, Nat.add_mul]; ring

end BondyLongestCycles.DFS
