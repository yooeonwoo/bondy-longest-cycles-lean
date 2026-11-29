/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.Defs

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

variable {V : Type*} {G : SimpleGraph V}

/-- Stop a simple path when it first enters the specified set. -/
private theorem first_entry {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (S : Set V) (hv : v ∈ S) :
    ∃ (b : V) (_ : b ∈ S) (q : G.Walk u b), q.IsPath ∧ q.support ⊆ p.support ∧
      ∀ z ∈ q.support.dropLast, z ∉ S := by
  classical
  induction p with
  | nil => exact ⟨_, hv, .nil, Walk.IsPath.nil, fun _ h => h, by simp⟩
  | @cons x y v h p ih =>
    by_cases hx : x ∈ S
    · refine ⟨x, hx, .nil, Walk.IsPath.nil, ?_, by simp⟩
      simp
    obtain ⟨b, hb, q, hq, hsub, hrest⟩ := ih hp.of_cons hv
    have hnot := ((Walk.cons_isPath_iff h p).mp hp).2
    refine ⟨b, hb, .cons h q, hq.cons (fun hm => hnot (hsub hm)), ?_, ?_⟩
    · simpa only [Walk.support_cons] using List.cons_subset_cons x hsub
    · simpa only [Walk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil,
        List.forall_mem_cons] using And.intro hx hrest

private theorem append_simple {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath) (h : p.support.dropLast.Disjoint q.support) :
    (p.append q).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append_eq_support_dropLast_append]
  exact List.nodup_append'.mpr ⟨hp.support_nodup.sublist (List.dropLast_sublist _), hq.support_nodup, h⟩

/-- A path outside a cycle with fewer than `k` edges extends, in a `k`-connected graph,
to a path that contains the cycle's vertices and the outside path's vertices. -/
theorem extend_off_cycle_path [Fintype V] [DecidableEq V] {k : ℕ} (hG : G.IsKConnected k)
    {a u v : V} (c : G.Walk a a) (hc : c.IsCycle) (p : G.Walk u v) (hp : p.IsPath)
    (hd : p.support.Disjoint c.support) (hk : p.length < k) :
    ∃ (x y : V) (q : G.Walk x y), q.IsPath ∧ c.length + p.length < q.length + 1 := by
  classical
  let F := p.support.tail.toFinset
  have hF : F.card < k := by
    simpa [F, List.toFinset_card_of_nodup hp.support_nodup.tail] using hk
  have hu : u ∉ F := by
    have hn := hp.support_nodup
    rw [← p.cons_tail_support] at hn
    simpa [F] using (List.nodup_cons.mp hn).1
  have ha : a ∉ F := by
    intro h
    have hm : a ∈ p.support.tail := by simpa [F] using h
    exact hd (List.mem_of_mem_tail hm) c.start_mem_support
  let e := SimpleGraph.Embedding.induce (G := G) ((F : Set V)ᶜ)
  obtain ⟨w, hw⟩ := (hG.2 F hF).exists_isPath ⟨u, hu⟩ ⟨a, ha⟩
  let w' : G.Walk u a := w.map e.toHom
  have hw' : w'.IsPath := hw.map e.injective
  have havoid (z : V) (hz : z ∈ w'.support) : z ∉ F := by
    change z ∈ (w.map e.toHom).support at hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨z, _, rfl⟩ := hz
    exact z.property
  obtain ⟨b, hb, q, hq, hsub, hfirst⟩ := first_entry w' hw' {z | z ∈ c.support} c.end_mem_support
  let r := c.rotate b hb
  have hr : r.IsCycle := hc.rotate hb
  have hrsub {z : V} (hz : z ∈ r.dropLast.support) : z ∈ c.support := by
    apply (c.mem_support_rotate_iff b hb).mp
    exact List.mem_of_mem_dropLast (r.support_dropLast hr.not_nil ▸ hz)
  have hqr : (q.append r.dropLast).IsPath := by
    apply append_simple hq hr.isPath_dropLast
    exact List.disjoint_left.mpr fun z hz hz' => hfirst z hz (hrsub hz')
  have hfull : (p.reverse.append (q.append r.dropLast)).IsPath := by
    apply append_simple hp.reverse hqr
    rw [List.disjoint_left]
    intro z hz hm
    have ht : z ∈ p.support.tail := by simpa [Walk.support_reverse] using hz
    rw [Walk.support_append_eq_support_dropLast_append, List.mem_append] at hm
    rcases hm with hm | hm
    · exact havoid z (hsub (List.mem_of_mem_dropLast hm)) (by simpa [F] using ht)
    · exact hd (List.mem_of_mem_tail ht) (hrsub hm)
  refine ⟨_, _, _, hfull, ?_⟩
  have hpositive : 0 < q.length := by
    by_contra! h
    have eq : u = b := (Walk.length_eq_zero_iff.mp (by omega : q.length = 0)).eq
    exact hd p.start_mem_support (eq ▸ hb)
  have hrlen := Walk.length_dropLast_add_one hr.not_nil
  have hrot : r.length = c.length := Walk.length_rotate ..
  simp only [Walk.length_append, Walk.length_reverse]
  omega

/-- Reduce the off-cycle bound to a bound on the difference between the orders
of a longest path and a longest cycle, as in Ozeki--Tsugaki--Yamashita. -/
theorem off_cycle_bound_of_relative_length [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (hG : G.IsKConnected k) {a : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hrel : ∀ (x y : V) (q : G.Walk x y), q.IsPath → q.support.length < c.length + k)
    {u v : Arxiv.«2606.03696».offWalk c}
    (p : (G.induce (Arxiv.«2606.03696».offWalk c)).Walk u v) (hp : p.IsPath) :
    p.support.length + 1 ≤ k := by
  by_contra! h
  have hplen := p.length_support
  let e := SimpleGraph.Embedding.induce (G := G) (Arxiv.«2606.03696».offWalk c)
  let r := (p.take (k - 1)).map e.toHom
  have hr : r.IsPath := (hp.take _).map e.injective
  have hrlen : r.length = k - 1 := by
    simp [r, Walk.take_length, inf_eq_left.mpr (by omega : k - 1 ≤ p.length)]
  have hdis : r.support.Disjoint c.support := by
    rw [List.disjoint_left]
    intro z hz
    change z ∈ ((p.take _).map e.toHom).support at hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨t, _, rfl⟩ := hz
    exact t.property
  obtain ⟨x, y, q, hq, hlen⟩ := extend_off_cycle_path hG c hc r hr hdis (by omega)
  have hb := hrel x y q hq
  rw [Walk.length_support] at hb
  omega

end BondyLongestCycles
