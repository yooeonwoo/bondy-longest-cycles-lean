/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.ExteriorEar
public import BondyLongestCycles.LocalCycle

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex has an attachment to the specified exterior component. -/
def Attached (G : SimpleGraph V) (K : Set V) (v : V) : Prop :=
  ∃ z ∈ K, G.Adj v z

theorem ear_between_neighbors {K : Set V} (conn : (G.induce K).Connected)
    {a b x y : V} (hab : a ≠ b) (ha : a ∉ K) (hb : b ∉ K)
    (hx : x ∈ K) (hy : y ∈ K) (ex : G.Adj a x) (ey : G.Adj b y) :
    ∃ q : G.Walk a b, q.IsPath ∧ 2 ≤ q.length ∧ (x ≠ y → 3 ≤ q.length) ∧
      ∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ K := by
  let f := SimpleGraph.Embedding.induce (G := G) K
  obtain ⟨p, hp⟩ := conn.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  let r : G.Walk x y := p.map f.toHom
  have hr : r.IsPath := hp.map f.injective
  have hs {z : V} (hz : z ∈ r.support) : z ∈ K := by
    change z ∈ (p.map f.toHom).support at hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨z, _, rfl⟩ := hz
    exact z.property
  let q := (r.cons ex).concat ey.symm
  have hbn : b ∉ r.support := fun h => hb (hs h)
  have hq : q.IsPath := (hr.cons (fun h => ha (hs h))).concat (by simp [hab.symm, hbn]) _
  have hlen : q.length = r.length + 2 := by simp [q]
  refine ⟨q, hq, by omega, ?_, ?_⟩
  · intro hn
    have hp := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := r) hn)
    omega
  · intro z hz hza hzb
    exact hs (by simpa [q, Walk.support_concat, hza, hzb] using hz)

private theorem cycle_darts_unique {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    {d e : G.Dart} (hd : d ∈ c.darts) (he : e ∈ c.darts) (hf : d.fst = e.fst) : d = e :=
  List.inj_on_of_nodup_map (by simpa only [c.map_fst_darts] using hc.nodup_dropLast_support :
    (c.darts.map (·.fst)).Nodup) hd he hf

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem endpoints_not_adjacent_of_long_path {a u v : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hl : c.length = G.circumference) (p : G.Walk u v) (hp : p.IsPath)
    (hlen : c.length ≤ p.length) : ¬ G.Adj u v := by
  intro h
  have hw : (p.cons h.symm).IsCycle := by
    apply (Walk.cons_isCycle_iff p h.symm).mpr
    refine ⟨hp, fun he => ?_⟩
    have e := hp.length_eq_one_of_mem_edges (by simpa only [Sym2.eq_swap] using he)
    have := hc.three_le_length
    omega
  have le := DFS.cycle_length_le hw
  simp only [Walk.length_cons] at le
  omega

/-- Two successive vertices of a longest cycle cannot both have neighbors in
the same exterior component. -/
theorem successor_not_attached {a : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hl : c.length = G.circumference) {K : Set V} (conn : (G.induce K).Connected)
    (dis : ∀ z ∈ K, z ∉ c.support) {d : G.Dart} (hd : d ∈ c.darts)
    (h₁ : Attached G K d.fst) : ¬ Attached G K d.snd := by
  rintro ⟨y, hy, ha⟩
  obtain ⟨x, hx, hb⟩ := h₁
  have hfst := c.dart_fst_mem_support_of_mem_darts hd
  have hsnd := c.dart_snd_mem_support_of_mem_darts hd
  let r := c.rotate d.fst hfst
  have hr : r.IsCycle := hc.rotate hfst
  have he : r.firstDart hr.not_nil = d := by
    apply cycle_darts_unique hc (d := r.firstDart hr.not_nil) _ hd rfl
    exact (c.rotate_darts _ hfst).perm.mem_iff.mp (r.firstDart_mem_darts hr.not_nil)
  have hed : r.getVert 1 = d.snd := congrArg (·.snd) he
  obtain ⟨q, hq, hlen, _, ho⟩ := ear_between_neighbors conn d.adj.ne
    (fun h => dis _ h hfst) (fun h => dis _ h hsnd) hx hy hb ha
  let e := q.copy rfl hed.symm
  have hs : (r.take 1).append (r.drop 1) = r := r.append_take_drop_eq _
  have hrl : r.length = c.length := Walk.length_rotate ..
  have he' : e.IsPath := by simpa [e] using hq
  have ne : d.fst ≠ r.getVert 1 := by simp [hed]
  have el : e.length = q.length := Walk.length_copy ..
  have hbound := external_path_le_arc (s := r.take 1) (t := r.drop 1)
    (by simpa only [hs] using hr) (by simpa only [hs, hrl] using hl) ne
    he' (by omega) (by
      intro z hz h₁ h₂ hm
      rw [hs] at hm
      have inz := ho z (by simpa [e] using hz) h₁ (by simpa only [hed] using h₂)
      exact dis z inz ((c.mem_support_rotate_iff _ hfst).mp hm))
  rw [Walk.take_length] at hbound
  omega

/-- Successors of attachments of a connected exterior region form an independent
set on a longest cycle. -/
theorem attachment_successors_not_adjacent {a : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hl : c.length = G.circumference) {K : Set V} (conn : (G.induce K).Connected)
    (dis : ∀ z ∈ K, z ∉ c.support) {d f : G.Dart} (hd : d ∈ c.darts) (hf : f ∈ c.darts)
    (h₁ : Attached G K d.fst) (h₂ : Attached G K f.fst) : ¬ G.Adj d.snd f.snd := by
  by_cases h : d.fst = f.fst
  · obtain rfl := cycle_darts_unique hc hd hf h
    simp
  obtain ⟨x, hx, ex⟩ := h₁
  obtain ⟨y, hy, ey⟩ := h₂
  have hdv := c.dart_fst_mem_support_of_mem_darts hd
  have hfv := c.dart_fst_mem_support_of_mem_darts hf
  obtain ⟨e, he, hel, _, ho⟩ := ear_between_neighbors conn (Ne.symm h) (fun h => dis _ h hfv)
    (fun h => dis _ h hdv) hy hx ey ex
  let r := c.rotate d.fst hdv
  have hr : r.IsCycle := hc.rotate hdv
  have hf' : f.fst ∈ r.support := (c.mem_support_rotate_iff _ hdv).mpr hfv
  let s := r.takeUntil f.fst hf'
  let t := r.dropUntil f.fst hf'
  have hst : s.append t = r := r.take_spec _
  have hrc : (s.append t).IsCycle := by simpa only [hst] using hr
  have sf : s.snd = d.snd := by
    have hn : ¬s.Nil := Walk.not_nil_of_ne h
    have hm : s.firstDart hn ∈ r.darts := by
      rw [← hst, Walk.darts_append]
      exact List.mem_append_left _ (s.firstDart_mem_darts hn)
    exact congrArg (·.snd) (cycle_darts_unique hc ((c.rotate_darts _ hdv).perm.mem_iff.mp hm) hd rfl)
  have tf : t.snd = f.snd := by
    have hn : ¬t.Nil := Walk.not_nil_of_ne (Ne.symm h)
    have hm : t.firstDart hn ∈ r.darts := by
      rw [← hst, Walk.darts_append]
      exact List.mem_append_right _ (t.firstDart_mem_darts hn)
    exact congrArg (·.snd) (cycle_darts_unique hc ((c.rotate_darts _ hdv).perm.mem_iff.mp hm) hf rfl)
  have hpath := path_through_ear s t e hrc h he (by
    intro z hz hza hzb hm
    rw [hst] at hm
    exact dis _ (ho _ hz hzb hza) ((c.mem_support_rotate_iff _ hdv).mp hm))
  have len := congrArg Walk.length hst
  have l₁ := Walk.length_tail_add_one (p := s) (Walk.not_nil_of_ne h)
  have l₂ := Walk.length_tail_add_one (p := t) (Walk.not_nil_of_ne (Ne.symm h))
  have hrl : r.length = c.length := Walk.length_rotate ..
  have hnot := endpoints_not_adjacent_of_long_path c hc hl _ hpath (by
    simp only [Walk.length_append, Walk.length_reverse] at *
    omega)
  simpa only [sf, tf] using hnot

end BondyLongestCycles
