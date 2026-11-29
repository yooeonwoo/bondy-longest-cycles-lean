/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.LocalCycle

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles.DFS

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Follow a branch off a path in a forest to a leaf. The chosen linking path
meets the original path only at its first vertex. -/
theorem forest_branch_leaf (haf : G.IsAcyclic) {a b w : V} {p : G.Walk a b}
    (hp : p.IsPath) (hw : w ∈ p.support) (hbranch : ∃ x, G.Adj w x ∧ x ∉ p.support) :
    ∃ (z : V) (q : G.Walk w z), q.IsPath ∧ q.support.tail.Disjoint p.support ∧ G.degree z ≤ 1 := by
  classical
  let good : Set ℕ := {n | 0 < n ∧ ∃ (z : V) (q : G.Walk w z),
    q.IsPath ∧ q.support.tail.Disjoint p.support ∧ q.length = n}
  have finite : good.Finite := (Set.finite_le_nat (Fintype.card V)).subset (by
    rintro n ⟨_, z, q, hq, _, rfl⟩
    exact hq.length_lt.le)
  obtain ⟨x, hx, hxn⟩ := hbranch
  have hstart : 1 ∈ good := by
    refine ⟨by decide, x, hx.toWalk, hx.isPath_toWalk, ?_, rfl⟩
    simpa [SimpleGraph.Adj.toWalk] using hxn
  obtain ⟨m, ⟨hm, z, q, hq, hdis, rfl⟩, hmax⟩ := finite.exists_maximal ⟨1, hstart⟩
  have hz : z ∉ p.support := hdis (q.end_mem_tail_support (Walk.not_nil_iff_lt_length.mpr hm))
  have neighbor (y : V) (hy : G.Adj z y) : y ∈ q.support := by
    by_contra hn
    have hqy := hq.concat hn hy
    by_cases hpy : y ∈ p.support
    · obtain ⟨s, hs, hsub⟩ := path_between_on_support hp hw hpy
      have ee := (haf.subsingleton_path w y).elim (⟨q.concat hy, hqy⟩ : G.Path w y) ⟨s, hs⟩
      have eqq : q.concat hy = s := congrArg Subtype.val ee
      have hzs : z ∈ (q.concat hy).support := by simp [Walk.support_concat]
      rw [eqq] at hzs
      exact hz (hsub hzs)
    · have hdis' : (q.concat hy).support.tail.Disjoint p.support := by
        rw [Walk.support_concat, List.tail_append_of_ne_nil q.support_ne_nil]
        simpa using And.intro hdis hpy
      have hnew : q.length + 1 ∈ good := ⟨by omega, _, _, hqy, hdis', by simp⟩
      have := hmax hnew
      omega
  have he : q.reverse.support.toFinset.filter (G.Adj z) = G.neighborFinset z := by
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset, Walk.support_reverse, List.mem_reverse,
      mem_neighborFinset]
    exact ⟨And.right, fun h => ⟨neighbor y h, h⟩⟩
  have deg := endpoint_neighbors_bound hq.reverse
  rw [he, card_neighborFinset_eq_degree, paperCircumference_of_acyclic haf] at deg
  exact ⟨z, q, hq, hdis, deg⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Branches that start at distinct vertices of one path in a forest cannot meet
again outside the path. -/
theorem forest_branches_disjoint (haf : G.IsAcyclic) {a b u v x y : V}
    {p : G.Walk a b} (hp : p.IsPath) {s : G.Walk u x} {t : G.Walk v y}
    (hs : s.IsPath) (ht : t.IsPath) (hu : u ∈ p.support) (hv : v ∈ p.support) (huv : u ≠ v)
    (hso : s.support.tail.Disjoint p.support) (hto : t.support.tail.Disjoint p.support) :
    s.support.Disjoint t.support := by
  classical
  rw [List.disjoint_left]
  intro z hzs hzt
  obtain ⟨r, hr, hsub⟩ := path_between_on_support hp hu hv
  let sz := s.takeUntil z hzs
  let tz := t.takeUntil z hzt
  have htz : tz.support.tail ⊆ t.support.tail := by
    obtain ⟨l, he⟩ := t.support_takeUntil_prefix_support hzt
    change tz.support ++ l = t.support at he
    rw [← he, List.tail_append_of_ne_nil tz.support_ne_nil]
    exact fun _ hm => List.mem_append_left _ hm
  have hrt : (r.append tz).IsPath := by
    apply Walk.IsPath.mk'
    rw [Walk.support_append, List.nodup_append']
    exact ⟨hr.support_nodup, (ht.takeUntil hzt).support_nodup.tail,
      List.disjoint_left.mpr fun i hi h => hto (htz h) (hsub hi)⟩
  have eq := (haf.subsingleton_path u z).elim (⟨r.append tz, hrt⟩ : G.Path u z) ⟨sz, hs.takeUntil hzs⟩
  have he : r.append tz = sz := congrArg Subtype.val eq
  have hv' : v ∈ (r.append tz).support := (Walk.mem_support_append_iff _ _).mpr (Or.inl r.end_mem_support)
  have hsv' : v ∈ sz.support := by rwa [← he]
  have hsv : v ∈ s.support := s.support_takeUntil_subset_support hzs hsv'
  exact hso ((s.mem_support_iff.mp hsv).resolve_left huv.symm) hv

/-- An endpoint of a longest path in a forest has degree at most one. -/
theorem forest_endpoint_degree (haf : G.IsAcyclic) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : V) (s : G.Walk x y), s.IsPath → s.length ≤ p.length) : G.degree a ≤ 1 := by
  have sub : G.neighborFinset a ⊆ p.support.toFinset.filter (G.Adj a) := by
    intro z hz
    have hadj := (G.mem_neighborFinset _ _).mp hz
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hadj⟩
    by_contra hn
    have := hmax _ _ (.cons hadj.symm p) (hp.cons hn)
    simp at this
  have h := (Finset.card_le_card sub).trans (endpoint_neighbors_bound hp)
  simpa [paperCircumference_of_acyclic haf] using h

/-- The forest case of the DFS estimate, with its disjoint linking paths.
Every branching path vertex can be represented by a leaf in one of its off-path
branches; the other path vertices represent themselves. -/
theorem forest_degree_representatives (haf : G.IsAcyclic) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (hmax : ∀ (x y : V) (s : G.Walk x y), s.IsPath → s.length ≤ p.length) :
    ∃ (f : V → V) (q : ∀ w, G.Walk w (f w)),
      (∀ w ∈ p.support, (q w).IsPath ∧ (q w).support.tail.Disjoint p.support) ∧
      (∀ i ∈ p.support, ∀ j ∈ p.support, i ≠ j → (q i).support.Disjoint (q j).support) ∧
      ∑ w ∈ p.support.toFinset, G.degree (f w) ≤ (2 * paperCircumference G - 2) * p.length := by
  classical
  by_cases hn : p.Nil
  · cases hn
    refine ⟨id, fun _ => .nil, by simp, by simp, ?_⟩
    have hnz : G.IsIsolated a := by
      intro y hy
      have := hmax a y hy.toWalk hy.isPath_toWalk
      simp at this
    simp [(G.degree_eq_zero a).mpr hnz]
  have hne : a ≠ b := fun h => hn (hp.nil_iff_eq.mpr h)
  let d := fun w => (p.support.toFinset.filter (G.Adj w)).card
  have chooseRoot (w : V) : ∃ (z : V) (q : G.Walk w z),
      q.IsPath ∧ q.support.tail.Disjoint p.support ∧ (w ∈ p.support → G.degree z ≤ d w) := by
    by_cases hw : w ∈ p.support
    · by_cases hbranch : ∃ x, G.Adj w x ∧ x ∉ p.support
      · obtain ⟨z, q, hq, ho, hz⟩ := forest_branch_leaf haf hp hw hbranch
        obtain ⟨y, hy, hwy⟩ := adj_of_mem_walk_support p hn hw
        have hpos : 0 < d w := Finset.card_pos.mpr
          ⟨y, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, hwy⟩⟩
        exact ⟨z, q, hq, ho, fun _ => hz.trans hpos⟩
      · refine ⟨w, .nil, Walk.IsPath.nil, by simp, fun _ => ?_⟩
        apply Finset.card_le_card
        intro y hy
        have hwy := (G.mem_neighborFinset _ _).mp hy
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (by
          by_contra h
          exact hbranch ⟨y, hwy, h⟩), hwy⟩
    · exact ⟨w, .nil, Walk.IsPath.nil, by simp, fun h => (hw h).elim⟩
  choose f q hpath htail hdeg using chooseRoot
  refine ⟨f, q, fun w _ => ⟨hpath w, htail w⟩, ?_, ?_⟩
  · intro i hi j hj hij
    exact forest_branches_disjoint haf hp (hpath i) (hpath j) hi hj hij (htail i) (htail j)
  · have hsum := degree_sum_on_path hp hne (s := p.support.toFinset) (fun _ h => h)
      (List.mem_toFinset.mpr p.start_mem_support) (List.mem_toFinset.mpr p.end_mem_support)
    have hrep : (∑ w ∈ p.support.toFinset, G.degree (f w)) ≤ ∑ w ∈ p.support.toFinset, d w :=
      Finset.sum_le_sum fun w hw => hdeg w (List.mem_toFinset.mp hw)
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hsum
    rw [paperCircumference_of_acyclic haf] at hsum ⊢
    change (∑ z ∈ p.support.toFinset, d z) ≤ _ at hsum
    omega

end BondyLongestCycles.DFS
