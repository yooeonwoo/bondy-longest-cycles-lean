/-
Copyright 2026 The Formal Conjectures Authors (statement).
Copyright 2026 Eonwoo Yoo (proof). Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.PathCrossing
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two sets of marked darts on a path overlap if their total count exceeds its length. -/
private theorem exists_common_mark {α : Type*} (L : List α) (f g : α → Bool)
    (h : L.length < L.countP f + L.countP g) : ∃ d ∈ L, f d ∧ g d := by
  induction L with
  | nil => simp at h
  | cons a l ih =>
    by_cases hf : f a <;> by_cases hg : g a
    · exact ⟨a, by simp, hf, hg⟩
    all_goals
      simp [hf, hg] at h
      obtain ⟨d, hd, hfd, hgd⟩ := ih (by omega)
      exact ⟨d, by simp [hd], hfd, hgd⟩

private theorem degree_count_of_neighbors_on_path {u v x : V} (p : G.Walk u v)
    (hp : p.IsPath) (hx : ∀ y, G.Adj x y → y ∈ p.support) :
    G.degree x = p.support.countP (fun y => decide (G.Adj x y)) := by
  have eq : p.support.toFinset.filter (G.Adj x) = G.neighborFinset x := by
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset, mem_neighborFinset]
    exact ⟨And.right, fun h => ⟨hx y h, h⟩⟩
  rw [← hp.support_nodup.card_eq_countP (P := G.Adj x), eq, card_neighborFinset_eq_degree]

private theorem crossed_dart_of_longest_path {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hmax : ∀ (x y : V) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hd : p.length < G.degree u + G.degree v) :
    ∃ d ∈ p.darts, G.Adj u d.snd ∧ G.Adj v d.fst := by
  have hu : ∀ y, G.Adj u y → y ∈ p.support := by
    intro y hy
    by_contra h
    have := hmax _ _ (.cons hy.symm p) (hp.cons h)
    simp at this
  have hv : ∀ y, G.Adj v y → y ∈ p.support := by
    intro y hy
    by_contra h
    have hn : y ∉ p.reverse.support := by simpa using h
    have := hmax _ _ (.cons hy.symm p.reverse) (hp.reverse.cons hn)
    simp at this
  rw [degree_count_of_neighbors_on_path p hp hu, degree_count_of_neighbors_on_path p hp hv] at hd
  have h₁ : p.support.countP (fun y => decide (G.Adj u y)) =
      p.darts.countP (fun d => decide (G.Adj u d.snd)) := by
    conv_lhs => rw [← p.cons_map_snd_darts]
    simp [List.countP_map, Function.comp_def]
  have h₂ : p.support.countP (fun y => decide (G.Adj v y)) =
      p.darts.countP (fun d => decide (G.Adj v d.fst)) := by
    conv_lhs => rw [← p.map_fst_darts_append]
    simp [List.countP_map, Function.comp_def]
  rw [h₁, h₂] at hd
  have marks := exists_common_mark p.darts (fun d => decide (G.Adj u d.snd))
    (fun d => decide (G.Adj v d.fst)) (by simpa using hd)
  simpa using marks

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem close_crossed_path {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hl : 2 ≤ p.length) (d : G.Dart) (hd : d ∈ p.darts)
    (hs : G.Adj u d.snd) (ht : G.Adj v d.fst) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = p.length + 1 := by
  obtain ⟨l, r, hsplit⟩ := Walk.mem_darts_iff_fst_snd_infix_support.mp hd
  let A := l ++ [d.fst]
  let B := d.snd :: r
  have ha : A ≠ [] := by simp [A]
  have hb : B ≠ [] := by simp [B]
  have hab : A ++ B = p.support := by simpa [A, B, List.append_assoc] using hsplit
  have hu : A.head ha = u := by
    have e := congrArg List.head? hab
    simpa [List.head?_append, List.head?_eq_some_head ha, List.head?_eq_some_head p.support_ne_nil] using e
  have hv : B.getLast hb = v := by
    have e := congrArg List.getLast? hab
    simpa [List.getLast?_append, List.getLast?_eq_some_getLast hb,
      List.getLast?_eq_some_getLast p.support_ne_nil] using e
  have hc : (A ++ B).IsChain G.Adj := hab ▸ p.isChain_adj_support
  have hsize : A.length + B.length = p.length + 1 := by
    simpa using congrArg List.length hab
  rw [← hsize]
  apply close_two_pieces A B ha hb hc.left_of_append hc.right_of_append
    (hab ▸ hp.support_nodup) _ _ (by omega)
  · simpa [hu, B] using hs
  · simpa [hv, A] using ht

omit [Fintype V] [DecidableRel G.Adj] in
private theorem spanning_of_max_path_cycle {x : V} (c : G.Walk x x) (hc : c.IsCycle)
    (hg : G.Connected)
    (hmax : ∀ (u v : V) (p : G.Walk u v), p.IsPath → p.length < c.length) :
    c.IsHamiltonianCycle := by
  refine ⟨hc, hc.isPath_tail.isHamiltonian_of_mem ?_⟩
  intro w
  by_contra hw
  have hw' : w ∉ c.support := by
    rw [← Walk.cons_support_tail hc.not_nil, List.mem_cons]
    rintro (rfl | h)
    · exact hw c.tail.end_mem_support
    · exact hw h
  obtain ⟨p⟩ := hg.preconnected x w
  obtain ⟨d, _, h₁, h₂⟩ := p.exists_boundary_dart {v | v ∈ c.support} c.start_mem_support hw'
  let r := c.rotate d.fst h₁
  have hr : r.IsCycle := hc.rotate h₁
  have hn : d.snd ∉ r.tail.support := by
    intro hm
    apply h₂
    apply (c.mem_support_rotate_iff d.fst h₁).mp
    change d.snd ∈ r.support
    rw [← Walk.cons_support_tail hr.not_nil]
    exact List.mem_cons_of_mem _ hm
  have hp := hr.isPath_tail.concat hn d.adj
  have hlt := hmax _ _ _ hp
  have hlen := Walk.length_tail_add_one hr.not_nil
  simp only [Walk.length_concat] at hlt
  have hrot : r.length = c.length := Walk.length_rotate ..
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem cycle_length_le_order {a : V} (c : G.Walk a a) (hc : c.IsCycle) :
    c.length ≤ Fintype.card V := by
  simpa [Walk.length_support] using hc.support_nodup.length_le_card

/-- Pósa endpoint bound for a nonspanning longest path in a connected graph.
The crossed chords would close the path into a cycle, which connectedness forces to span. -/
theorem longest_path_endpoint_degree_sum {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hmax : ∀ (i j : V) (q : G.Walk i j), q.IsPath → q.length ≤ p.length)
    (hg : G.Connected) (htwo : 2 ≤ p.length) (hoff : ∃ w, w ∉ p.support) :
    G.degree u + G.degree v ≤ p.length := by
  by_contra! h
  obtain ⟨d, hd, hs, ht⟩ := crossed_dart_of_longest_path p hp hmax h
  obtain ⟨x, c, hc, hlen⟩ := close_crossed_path p hp htwo d hd hs ht
  have hham := spanning_of_max_path_cycle c hc hg (fun i j q hq => by
    have := hmax i j q hq
    omega)
  have hlen' := hham.length_eq
  have hpath := Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp, by omega⟩
  obtain ⟨w, hw⟩ := hoff
  exact hw (hpath.mem_support w)

/-- Every longest cycle in a connected graph of minimum degree at least half its order is spanning. -/
theorem longest_cycle_dirac {a : V} (C : G.Walk a a) (hC : C.IsCycle)
    (hlong : C.length = G.circumference) (hg : G.Connected)
    (hd : Fintype.card V ≤ 2 * G.minDegree) : C.IsHamiltonianCycle := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have htwo : 2 ≤ p.length := by
    have := hmax _ _ _ hC.isPath_tail
    have := hC.three_le_length
    have := Walk.length_tail_add_one hC.not_nil
    omega
  have du := G.minDegree_le_degree u
  have dv := G.minDegree_le_degree v
  have plen := hp.length_lt
  obtain ⟨d, hdp, hs, ht⟩ := crossed_dart_of_longest_path p hp hmax (by omega)
  obtain ⟨x, c, hc, hlen⟩ := close_crossed_path p hp htwo d hdp hs ht
  have hham := spanning_of_max_path_cycle c hc hg (fun i j q hq => by
    have := hmax i j q hq
    omega)
  have hbdd : BddAbove G.cycleLengths := by
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨b, t, h, rfl⟩
    exact cycle_length_le_order t h
  have hle : c.length ≤ G.circumference := le_csSup hbdd ⟨x, c, hc, rfl⟩
  exact Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨hC, le_antisymm (cycle_length_le_order _ hC) (by simpa [← hlong, hham.length_eq] using hle)⟩

end BondyLongestCycles

namespace Arxiv.«2606.03696»

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bondy_conjecture.variants.one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 1) (hd : ((Fintype.card V : ℝ)) / 2 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 1 := by
  have hg : G.Connected := by
    apply G.induceUnivIso.connected_iff.mp
    have h := hG.2 ∅ (by simp)
    have he : ((∅ : Finset V) : Set V)ᶜ = Set.univ := by ext z; simp
    rw [he] at h
    exact h
  have hdeg : (Fintype.card V : ℝ) ≤ 2 * (G.minDegree : ℝ) := by linarith
  have hham := BondyLongestCycles.longest_cycle_dirac C hC hlong hg (by exact_mod_cast hdeg)
  have : IsEmpty (offWalk C) := ⟨fun x => x.property (hham.mem_support x.val)⟩
  let : Fintype (offWalk C) := Fintype.ofIsEmpty
  simpa using Nat.succ_le_succ hP.support_nodup.length_le_card

end Arxiv.«2606.03696»
