/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.DegreeBounds
public import BondyLongestCycles.DFS
import Mathlib.Tactic.Linarith

@[expose] public section

open SimpleGraph Arxiv.«2606.03696»
open scoped Classical

namespace BondyLongestCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Removing all neighbors would isolate a vertex, so vertex connectivity is
at most the minimum degree. -/
theorem connectivity_le_min_degree {k : ℕ} (hG : G.IsKConnected k) : k ≤ G.minDegree := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hG.1)
  apply G.le_minDegree_of_forall_le_degree
  intro u
  by_contra! h
  let S := G.neighborFinset u
  have hS : S.card < k := h
  have conn := hG.2 S hS
  have hlt : (insert u S).card < (Finset.univ : Finset V).card := by
    have := Finset.card_insert_le u S
    rw [Finset.card_univ]
    have := hG.1
    omega
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hu : u ∈ ((S : Set V)ᶜ) := G.notMem_neighborFinset_self u
  have hv' : v ∈ ((S : Set V)ᶜ) := fun h => hv (Finset.mem_insert_of_mem h)
  have hne : (⟨u, hu⟩ : ((S : Set V)ᶜ : Set V)) ≠ ⟨v, hv'⟩ := by
    intro e
    have eq : u = v := congrArg Subtype.val e
    exact hv (eq ▸ Finset.mem_insert_self _ _)
  obtain ⟨q⟩ := conn.preconnected ⟨u, hu⟩ ⟨v, hv'⟩
  have eq := q.adj_snd (Walk.not_nil_of_ne hne)
  exact q.snd.property ((G.mem_neighborFinset _ _).mpr eq)

/-- A longest cycle has enough vertices to be the terminal set of a
`k`-fan from any vertex of a `k`-connected graph. -/
theorem longest_cycle_order_gt_connectivity {a : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hl : c.length = G.circumference) {k : ℕ} (hG : G.IsKConnected k) : k < c.length := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have sub : G.neighborFinset u ⊆ p.support.toFinset.filter (G.Adj u) := by
    intro x hx
    have adj := (G.mem_neighborFinset _ _).mp hx
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, adj⟩
    by_contra h
    have := hmax _ _ (.cons adj.symm p) (hp.cons h)
    simp at this
  have bound := (Finset.card_le_card sub).trans (DFS.endpoint_neighbors_bound hp)
  rw [card_neighborFinset_eq_degree, DFS.paperCircumference_of_cycle hc, ← hl] at bound
  have := connectivity_le_min_degree hG
  have := G.minDegree_le_degree u
  have := hc.three_le_length
  omega

omit [DecidableRel G.Adj] in
/-- The cycle and its exterior partition the vertices; the duplicated base
vertex in the cycle support contributes only once. -/
theorem card_off_cycle {a : V} (c : G.Walk a a) (hc : c.IsCycle) :
    Fintype.card (offWalk c) + c.length = Fintype.card V := by
  classical
  have eq : c.support.toFinset = c.support.tail.toFinset := by
    ext x
    simp only [List.mem_toFinset, c.mem_support_iff]
    exact ⟨fun h => h.elim (fun h => h ▸ c.end_mem_tail_support hc.not_nil) id, Or.inr⟩
  have hs : c.support.toFinset.card = c.length := by
    rw [eq, List.toFinset_card_of_nodup hc.support_nodup]
    simp
  have e : (Finset.univ.filter (fun v : V => v ∈ offWalk c)) = c.support.toFinsetᶜ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, List.mem_toFinset]
    rfl
  rw [Fintype.card_subtype, e, Finset.card_compl, hs]
  have bound := hc.support_nodup.length_le_card
  simp at bound
  omega

/-- The local Jung lower bound, combined with the degree hypothesis in
Bondy's theorem, leaves at most `δ − k` vertices outside the cycle. -/
theorem exterior_order_of_jung {a : V} {k : ℕ} (hG : G.IsKConnected k)
    (c : G.Walk a a) (hc : c.IsCycle)
    (hd : ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree)
    (hjung : k * (G.minDegree - k + 2) ≤ c.length) :
    Fintype.card (offWalk c) ≤ G.minDegree - k := by
  have hkδ := connectivity_le_min_degree hG
  have deg : (Fintype.card V : ℝ) + k * (k - 1) ≤ G.minDegree * (k + 1) :=
    (div_le_iff₀ (by positivity)).mp hd
  have hc' := card_off_cycle c hc
  have cast : ((G.minDegree - k : ℕ) : ℝ) = (G.minDegree : ℝ) - k := Nat.cast_sub hkδ
  have hJ : (k : ℝ) * ((G.minDegree : ℝ) - k + 2) ≤ c.length := by
    rw [← cast]
    exact_mod_cast hjung
  have hcard : (Fintype.card (offWalk c) : ℝ) + c.length = Fintype.card V := by exact_mod_cast hc'
  have e : (Fintype.card (offWalk c) : ℝ) ≤ ((G.minDegree - k : ℕ) : ℝ) := by
    rw [cast]
    linarith
  exact_mod_cast e

/-- Every exterior vertex then has at least `k+1` distinct neighbors on the
cycle. These direct edges give its locally disjoint attachment paths. -/
theorem cycle_neighbors_of_exterior_order {a : V} (c : G.Walk a a) {k : ℕ} (hkδ : k ≤ G.minDegree)
    (h : Fintype.card (offWalk c) ≤ G.minDegree - k) (x : offWalk c) :
    k + 1 ≤ (c.support.toFinset.filter (G.Adj x.val)).card := by
  classical
  let F := c.support.toFinsetᶜ
  have he : F.card = Fintype.card (offWalk c) := by
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext v
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, List.mem_toFinset]
    rfl
  have hx : x.val ∈ F := by
    change x.val ∈ c.support.toFinsetᶜ
    rw [Finset.mem_compl, List.mem_toFinset]
    exact x.property
  have sub : G.neighborFinset x.val ⊆
      c.support.toFinset.filter (G.Adj x.val) ∪ F.erase x.val := by
    intro y hy
    have hy' := (G.mem_neighborFinset _ _).mp hy
    by_cases mem : y ∈ c.support
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem, hy'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy'.ne.symm, by simpa [F] using mem⟩)
  have hd := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hx, he] at hd
  have pos := Finset.card_pos.mpr (show F.Nonempty from ⟨_, hx⟩)
  have := G.minDegree_le_degree x.val
  omega

/-- The direct neighbors on the cycle supply the extra attachment required
when passing from the local Jung estimate at `k` to the small-path estimate at `k+1`. -/
theorem extra_attachment_fan {a : V} {k : ℕ} (hG : G.IsKConnected k)
    (c : G.Walk a a) (hc : c.IsCycle)
    (hd : ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree)
    (hjung : k * (G.minDegree - k + 2) ≤ c.length) (x : offWalk c) :
    ∃ s : Finset V, s.card = k + 1 ∧ s ⊆ c.support.toFinset ∧
      ∃ p : (y : s) → G.Walk x.val y.val, (∀ y, (p y).IsPath) ∧
        ∀ i j, i ≠ j → ∀ z ∈ (p i).support, z ∈ (p j).support → z = x.val := by
  classical
  have h := cycle_neighbors_of_exterior_order c (connectivity_le_min_degree hG)
    (exterior_order_of_jung hG c hc hd hjung) x
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq h
  have ha (y : s) : G.Adj x.val y.val := (Finset.mem_filter.mp (hs y.property)).2
  refine ⟨s, hcard, fun _ hy => (Finset.mem_filter.mp (hs hy)).1,
    fun y => (ha y).toWalk, fun y => (ha y).isPath_toWalk, ?_⟩
  intro i j hne z hz hz'
  by_contra hzx
  have eqi : z = i.val := by simpa [SimpleGraph.Adj.toWalk, hzx] using hz
  have eqj : z = j.val := by simpa [SimpleGraph.Adj.toWalk, hzx] using hz'
  exact hne (Subtype.ext (eqi.symm.trans eqj))

/-- The last counting step in the deduction of the explicit order bound. -/
theorem off_path_bound_of_long_cycle {a : V} {k : ℕ} (hG : G.IsKConnected k)
    (c : G.Walk a a) (hc : c.IsCycle)
    (hd : ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree)
    (hl : (k + 1) * (G.minDegree - k + 1) ≤ c.length)
    {u v : offWalk c} (p : (G.induce (offWalk c)).Walk u v) (hp : p.IsPath) :
    p.support.length + 1 ≤ k := by
  have deg := (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp hd
  have hkδ := connectivity_le_min_degree hG
  have cast := Nat.cast_sub (R := ℝ) hkδ
  have hlen : ((k : ℝ) + 1) * ((G.minDegree : ℝ) - k + 1) ≤ c.length := by
    rw [← cast]
    exact_mod_cast hl
  have hcard : (Fintype.card (offWalk c) : ℝ) + c.length = Fintype.card V := by
    exact_mod_cast card_off_cycle c hc
  have hc' : (Fintype.card (offWalk c) : ℝ) + 1 ≤ k := by linarith
  have hn : Fintype.card (offWalk c) + 1 ≤ k := by exact_mod_cast hc'
  exact (Nat.succ_le_succ hp.support_nodup.length_le_card).trans hn

end BondyLongestCycles
