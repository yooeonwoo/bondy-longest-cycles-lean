/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.DFS
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

/-- Path separation lemma in index coordinates. The two sets of marked positions on a path
may overlap, and `Nat.dist` counts the edges between the chosen positions. -/
theorem separated_path_positions (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, A.card + B.card ≤ 2 * Nat.dist a b + 2 := by
  have span (S : Finset ℕ) (hs : S.Nonempty) : S.card ≤ S.max' hs + 1 - S.min' hs := by
    have sub : S ⊆ Finset.Icc (S.min' hs) (S.max' hs) :=
      fun x hx => Finset.mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
    simpa using Finset.card_le_card sub
  have ha := span A hA
  have hb := span B hB
  have ha' := A.min'_le _ (A.max'_mem hA)
  have hb' := B.min'_le _ (B.max'_mem hB)
  by_cases h : A.card + B.card ≤ 2 * Nat.dist (A.min' hA) (B.max' hB) + 2
  · exact ⟨_, A.min'_mem hA, _, B.max'_mem hB, h⟩
  · refine ⟨_, A.max'_mem hA, _, B.min'_mem hB, ?_⟩
    simp only [Nat.dist] at h ⊢
    omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Replacing one arc of a longest cycle by an external path cannot increase its length.
The arc and its complementary path are given as a decomposition of the closed walk. -/
theorem external_path_le_arc {x y : V} {s : G.Walk x y} {t : G.Walk y x}
    (hc : (s.append t).IsCycle) (hl : (s.append t).length = G.circumference) (hxy : x ≠ y)
    {q : G.Walk x y} (hq : q.IsPath) (hn : 1 < q.length)
    (outside : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∉ (s.append t).support) :
    q.length ≤ s.length := by
  have ht := hc.isPath_of_append_right (Walk.not_nil_of_ne hxy)
  have dis : q.support.tail.Disjoint t.support.tail := by
    rw [List.disjoint_left]
    intro z hz hzt
    have nx : z ≠ x := by
      rintro rfl
      have hnd := hq.support_nodup
      rw [← q.cons_tail_support, List.nodup_cons] at hnd
      exact hnd.1 hz
    have ny : z ≠ y := by
      rintro rfl
      have hnd := ht.support_nodup
      rw [← t.cons_tail_support, List.nodup_cons] at hnd
      exact hnd.1 hzt
    exact outside z (List.mem_of_mem_tail hz) nx ny
      ((Walk.mem_support_append_iff s t).mpr (Or.inr (List.mem_of_mem_tail hzt)))
  have hnew := DFS.cycle_length_le (hq.isCycle_append ht dis (Or.inl hn))
  simp only [Walk.length_append] at hnew hl
  omega

/-- For a longest cycle rooted at one endpoint, both arcs between the endpoints
are at least as long as any path through vertices outside the cycle. -/
theorem external_path_le_both_arcs {x y : V} (c : G.Walk x x) (hc : c.IsCycle)
    (hl : c.length = G.circumference) (hy : y ∈ c.support) (hxy : x ≠ y)
    (q : G.Walk x y) (hq : q.IsPath) (hn : 1 < q.length)
    (outside : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∉ c.support) :
    q.length ≤ (c.takeUntil y hy).length ∧ q.length ≤ (c.dropUntil y hy).length := by
  let s := c.takeUntil y hy
  let t := c.dropUntil y hy
  have hst : s.append t = c := c.take_spec hy
  have hr : t.append s = c.rotate y hy := rfl
  constructor
  · apply external_path_le_arc (q := q) (s := s) (t := t) (hst ▸ hc) (hst ▸ hl) hxy hq hn
    simpa [hst] using outside
  · rw [← Walk.length_reverse q]
    apply external_path_le_arc (q := q.reverse) (s := t) (t := s) (hr ▸ hc.rotate hy)
      (by simpa [hr] using hl) hxy.symm hq.reverse (by simpa using hn)
    intro z hqz hzy hzx hts
    exact outside z (by simpa using hqz) hzx hzy ((c.mem_support_rotate_iff y hy).mp (hr ▸ hts))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem forward_subpath {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), q.IsPath ∧ q.support ⊆ p.support ∧
      q.length = j - i := by
  let seg := (p.drop i).take (j - i)
  have he : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  refine ⟨seg.copy rfl he, ?_, ?_, ?_⟩
  · simpa [seg] using (hp.drop i).take (j - i)
  · simp only [Walk.support_copy, seg, Walk.support_take, Walk.drop_support_eq_support_drop_min]
    exact fun _ hz => List.drop_subset _ _ (List.take_subset _ _ hz)
  · simp [seg, Walk.take_length, inf_eq_left.mpr (show j - i ≤ p.length - i by omega)]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem subpath_between_positions {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), q.IsPath ∧ q.support ⊆ p.support ∧
      q.length = Nat.dist i j := by
  rcases le_total i j with h | h
  · simpa [Nat.dist_eq_sub_of_le h] using forward_subpath hp h hj
  · obtain ⟨q, hq, hs, hl⟩ := forward_subpath hp h hi
    exact ⟨q.reverse, hq.reverse, by simpa using hs, by simp [hl, Nat.dist_eq_sub_of_le_right h]⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem path_between_on_support {u v w z : V} {p : G.Walk u v} (hp : p.IsPath)
    (hw : w ∈ p.support) (hz : z ∈ p.support) :
    ∃ q : G.Walk w z, q.IsPath ∧ q.support ⊆ p.support := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  obtain ⟨q, hq, hs, -⟩ := subpath_between_positions hp hi hj
  exact ⟨q, hq, hs⟩

omit [DecidableEq V] in
/-- Two cycle vertices attached to a common external path force a lower bound
on the intervening arc from the two sets of attachment positions. -/
theorem arc_length_of_attachment_positions {x y u v : V} {s : G.Walk x y} {t : G.Walk y x}
    {p : G.Walk u v} (hp : p.IsPath) (hd : p.support.Disjoint (s.append t).support)
    (hc : (s.append t).IsCycle) (hl : (s.append t).length = G.circumference) (hxy : x ≠ y)
    {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    (h₁ : ∀ i ∈ A, i ≤ p.length ∧ G.Adj x (p.getVert i))
    (h₂ : ∀ j ∈ B, j ≤ p.length ∧ G.Adj y (p.getVert j)) :
    A.card + B.card + 2 ≤ 2 * s.length := by
  obtain ⟨i, hi, j, hj, hdist⟩ := separated_path_positions A B hA hB
  obtain ⟨q, hq, hsub, hlen⟩ := subpath_between_positions hp (h₁ i hi).1 (h₂ j hj).1
  have hx : x ∈ (s.append t).support := (s.append t).start_mem_support
  have hy : y ∈ (s.append t).support := (Walk.mem_support_append_iff s t).mpr (Or.inl s.end_mem_support)
  let e := (q.cons (h₁ i hi).2).concat (h₂ j hj).2.symm
  have hxq : x ∉ q.support := fun h => hd (hsub h) hx
  have hyq : y ∉ q.support := fun h => hd (hsub h) hy
  have he : e.IsPath := (hq.cons hxq).concat (by simp [hxy.symm, hyq]) _
  have hel : e.length = q.length + 2 := by simp [e]
  have hle := external_path_le_arc (s := s) (t := t) hc hl hxy he (by omega) (by
    intro z hz hzx hzy hc'
    have hm : z ∈ q.support := by simpa [e, Walk.support_concat, hzx, hzy] using hz
    exact hd (hsub hm) hc')
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem swap_cycle {x y : V} {p : G.Walk x y} {q : G.Walk y x}
    (hc : (p.append q).IsCycle) : (q.append p).IsCycle := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · constructor
    simpa only [Walk.edges_append, List.nodup_append_comm (l₁ := q.edges)] using hc.edges_nodup
  · intro h
    have hqp := Walk.nil_append_iff.mp (Walk.eq_nil_iff_nil.mp h)
    exact hc.not_nil (Walk.nil_append_iff.mpr hqp.symm)
  · simpa only [Walk.tail_support_append, List.nodup_append_comm (l₁ := q.support.tail)]
      using hc.support_nodup

omit [DecidableEq V] in
/-- The arc estimate in numerical cycle coordinates, including an arc ending
at the original base vertex. -/
theorem attachment_gap {x u v : V} (c : G.Walk x x) (hc : c.IsCycle)
    (hl : c.length = G.circumference) {p : G.Walk u v} (hp : p.IsPath)
    (hd : p.support.Disjoint c.support) {i j : ℕ} (hij : i < j) (hj : j ≤ c.length)
    (hxy : c.getVert i ≠ c.getVert j) {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    (h₁ : ∀ n ∈ A, n ≤ p.length ∧ G.Adj (c.getVert i) (p.getVert n))
    (h₂ : ∀ n ∈ B, n ≤ p.length ∧ G.Adj (c.getVert j) (p.getVert n)) :
    A.card + B.card + 2 ≤ 2 * (j - i) := by
  let left := c.take i
  let rest := c.drop i
  let mid := rest.take (j - i)
  let right := rest.drop (j - i)
  have prefixEq : left.append rest = c := c.append_take_drop_eq i
  have midEq : mid.append right = rest := rest.append_take_drop_eq _
  have hrot : (mid.append (right.append left)).IsCycle := by
    rw [Walk.append_assoc, midEq]
    apply swap_cycle
    simpa only [prefixEq] using hc
  have hlen : (mid.append (right.append left)).length = G.circumference := by
    rw [Walk.append_assoc, midEq]
    have := congrArg Walk.length prefixEq
    simp only [Walk.length_append] at this ⊢
    omega
  have hdis : p.support.Disjoint (mid.append (right.append left)).support := by
    rw [Walk.append_assoc, midEq]
    apply List.disjoint_left.mpr
    intro z hz hm
    apply hd hz
    rw [← prefixEq, Walk.mem_support_append_iff]
    exact ((Walk.mem_support_append_iff rest left).mp hm).symm
  have eqj : rest.getVert (j - i) = c.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij.le]
  have he := arc_length_of_attachment_positions hp hdis hrot hlen (by simpa [eqj] using hxy)
    hA hB h₁ (by simpa [eqj] using h₂)
  have hm : mid.length = j - i := by
    simp [mid, rest, Walk.take_length, inf_eq_left.mpr (show j - i ≤ c.length - i by omega)]
  rwa [hm] at he

end BondyLongestCycles
