/-
Copyright 2026 The Formal Conjectures Authors (statement).
Copyright 2026 Eonwoo Yoo (proof). Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.NashDegree
import Mathlib.Tactic.Linarith

@[expose] public section

open SimpleGraph

namespace Arxiv.«2606.03696»

open BondyLongestCycles

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bondy_conjecture.variants.two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 2) (hd : ((Fintype.card V : ℝ) + 2) / 3 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 2 := by
  classical
  by_contra! bad
  have hn : ¬P.Nil := by intro h; cases h; simp at bad
  let H := G.induce (offWalk C)
  let K := {w : V | ∃ h : w ∈ offWalk C, H.Reachable u ⟨w, h⟩}
  have hu : u.val ∈ K := ⟨u.property, Reachable.refl _⟩
  have Hconn : (G.induce K).Connected := by
    apply ((G.induce K).connected_iff_exists_forall_reachable).mpr
    refine ⟨⟨u.val, hu⟩, ?_⟩
    intro w
    obtain ⟨hw, ⟨p⟩⟩ := w.property
    let f := SimpleGraph.Embedding.induce (G := G) (offWalk C)
    let q := p.map f.toHom
    have hsub : ∀ z ∈ q.support, z ∈ K := by
      intro z hz
      rw [show q.support = p.support.map f.toHom from Walk.support_map .., List.mem_map] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact ⟨t.property, ⟨p.takeUntil t ht⟩⟩
    exact ⟨q.induce K hsub⟩
  have Hdis (z : V) (hz : z ∈ K) : z ∉ C.support := hz.choose
  have Hclosed (w : V) (hw : w ∈ K) (z : V) (h : G.Adj w z) : z ∈ K ∨ z ∈ C.support := by
    by_cases hc : z ∈ C.support
    · exact Or.inr hc
    · obtain ⟨h', hr⟩ := hw
      have e : H.Adj ⟨w,h'⟩ ⟨z,hc⟩ := h
      exact Or.inl ⟨hc, hr.trans e.reachable⟩
  have hK : K.Nontrivial := by
    have e := P.adj_snd hn
    refine ⟨u.val, hu, P.snd.val, ⟨P.snd.property, e.reachable⟩, ?_⟩
    exact fun he => e.ne (Subtype.ext he)
  let B := {w | w ∈ C.support}
  have hB : B.Nontrivial :=
    ⟨a, C.start_mem_support, C.snd, C.getVert_mem_support 1, (C.adj_snd hC.not_nil).ne⟩
  obtain ⟨x, hx, i, hi, y, hy, j, hj, hxy, hij, ex, ey⟩ :=
    two_distinct_attachments hG hK hB (Set.disjoint_left.mpr Hdis)
      (fun w hw z ez hn => (Hclosed w hw z ez).resolve_left hn)
  let r := C.rotate i hi
  have hr : r.IsCycle := hC.rotate hi
  have hrlen : r.length = C.length := Walk.length_rotate ..
  have hjr : j ∈ r.support := (C.mem_support_rotate_iff i hi).mpr hj
  let s := r.takeUntil j hjr
  let t := r.dropUntil j hjr
  have hst : s.append t = r := r.take_spec _
  have hdis (w : V) (hw : w ∈ K) : w ∉ (s.append t).support := fun h =>
    Hdis w hw ((C.mem_support_rotate_iff i hi).mp (show w ∈ r.support by rwa [← hst]))
  have closed (w : V) (hw : w ∈ K) (z : V) (ha : G.Adj w z) : z ∈ K ∨ z ∈ (s.append t).support := by
    rw [hst]
    exact (Hclosed w hw z ha).imp_right ((C.mem_support_rotate_iff i hi).mpr)
  have ha : i ∉ K := fun h => Hdis _ h hi
  have hb : j ∉ K := fun h => Hdis _ h hj
  obtain ⟨e, he, _, hsize, hmem⟩ := ear_between_neighbors Hconn hij.symm hb ha hy hx ey.symm ex.symm
  have bound := degree_sum_of_exterior_ear s t (by simpa only [hst] using hr)
    (by simpa only [hst, hrlen] using hlong) hij Hconn hdis closed hx ⟨x, hx, ex.symm⟩
    ⟨y, hy, ey.symm⟩ e he (hsize hxy.symm) (fun w hw h₁ h₂ => hmem w hw h₂ h₁)
  have deg : Fintype.card V + 2 ≤ 3 * G.minDegree := by
    exact_mod_cast (show (Fintype.card V : ℝ) + 2 ≤ 3 * G.minDegree by linarith)
  have h1 := G.minDegree_le_degree s.snd
  have h2 := G.minDegree_le_degree t.snd
  have h3 := G.minDegree_le_degree x
  omega

end Arxiv.«2606.03696»
