/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.NashIntervals
public import BondyLongestCycles.ThreeDegreeSum

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A path through the exterior component with at least two internal vertices
produces three vertices of degree sum at most `n+1`. The first two are the cycle
successors of its endpoints, and the third is any vertex of the component. -/
theorem degree_sum_of_exterior_ear {a b z : V} (s : G.Walk a b) (t : G.Walk b a)
    (hc : (s.append t).IsCycle) (hl : (s.append t).length = G.circumference) (hab : a ≠ b)
    {K : Set V} (conn : (G.induce K).Connected) (dis : ∀ w ∈ K, w ∉ (s.append t).support)
    (closed : ∀ w ∈ K, ∀ v, G.Adj w v → v ∈ K ∨ v ∈ (s.append t).support) (hz : z ∈ K)
    (ha : Attached G K a) (hb : Attached G K b)
    (e : G.Walk b a) (he : e.IsPath) (hlen : 3 ≤ e.length)
    (intK : ∀ w ∈ e.support, w ≠ a → w ≠ b → w ∈ K) :
    G.degree s.snd + G.degree t.snd + G.degree z ≤ Fintype.card V + 1 := by
  classical
  let c := s.append t
  let U := s.tail
  let W := t.tail
  let q := U.append (e.append W.reverse)
  have sn := Walk.not_nil_of_ne (p := s) hab
  have tn := Walk.not_nil_of_ne (p := t) hab.symm
  let d := s.firstDart sn
  let f := t.firstDart tn
  have dc : d ∈ c.darts := by simp [c, d, Walk.darts_append]
  have fc : f ∈ c.darts := by simp [c, f, Walk.darts_append]
  have hq : q.IsPath := path_through_ear s t e hc hab he (fun w h h₁ h₂ => dis w (intK _ h h₁ h₂))
  have lU := Walk.length_tail_add_one sn
  have lW := Walk.length_tail_add_one tn
  have qlen : q.length = U.length + (e.length + W.length) := by
    simp only [q, Walk.length_append, Walk.length_reverse]
  have long : c.length < q.length := by
    change U.length + 1 = s.length at lU
    change W.length + 1 = t.length at lW
    change (s.append t).length < q.length
    rw [Walk.length_append]
    omega
  have rev : q.reverse = W.append (e.reverse.append U.reverse) := by
    simp only [q, Walk.reverse_append, Walk.reverse_reverse, Walk.append_assoc]
  have incU (g : G.Dart) (hg : g ∈ U.darts) : g ∈ c.darts := by
    change g ∈ s.tail.darts at hg
    rw [Walk.darts_tail] at hg
    exact (Walk.darts_append ..) ▸ List.mem_append_left _ (List.mem_of_mem_tail hg)
  have incW (g : G.Dart) (hg : g ∈ W.darts) : g ∈ c.darts := by
    change g ∈ t.tail.darts at hg
    rw [Walk.darts_tail] at hg
    exact (Walk.darts_append ..) ▸ List.mem_append_right _ (List.mem_of_mem_tail hg)
  have leU : U.length ≤ q.length := by omega
  have leW : W.length ≤ q.reverse.length := by rw [Walk.length_reverse]; omega
  have preU (i : ℕ) (hi : i ≤ U.length) : q.getVert i = U.getVert i := by
    rw [show q = U.append (e.append W.reverse) from rfl, Walk.getVert_append', ite_eq_left hi]
  have preW (i : ℕ) (hi : i ≤ W.length) : q.reverse.getVert i = W.getVert i := by
    rw [rev, Walk.getVert_append', ite_eq_left hi]
  have hrev : c.length < q.reverse.length := by rw [Walk.length_reverse]; exact long
  have boundU := arc_neighborhood_count c hc hl conn dis dc fc ha hb U q hq long leU preU incU
  have boundW := arc_neighborhood_count c hc hl conn dis fc dc hb ha W q.reverse hq.reverse hrev leW preW incW
  simp only [d, f, Walk.firstDart] at boundU boundW
  have nod := hc.support_nodup
  rw [Walk.tail_support_append] at nod
  have nod' : (U.support ++ W.support).Nodup := by
    simpa only [U, W, s.support_tail_of_not_nil sn, t.support_tail_of_not_nil tn] using nod
  have hU := List.nodup_append'.mp nod'
  have both (w : V) : w ∈ c.support ↔ w ∈ U.support ∨ w ∈ W.support := by
    rw [c.mem_support_iff, show c.support.tail = U.support ++ W.support by
      simp only [c, U, W, Walk.tail_support_append, s.support_tail_of_not_nil sn, t.support_tail_of_not_nil tn],
      List.mem_append]
    constructor
    · rintro (rfl | h)
      · exact Or.inr W.end_mem_support
      · exact h
    · exact Or.inr
  apply three_vertex_degree_sum U.support.toFinset W.support.toFinset K.toFinset (Attached G K)
    s.snd t.snd z a b (by simpa using hz)
  · exact Finset.disjoint_left.mpr (fun _ h h' => hU.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h'))
  · apply Finset.disjoint_left.mpr
    intro w h hk
    exact dis w (Set.mem_toFinset.mp hk) ((both w).mpr (by simpa using h))
  · exact fun w hw h => successor_not_attached c hc hl conn dis dc ha ⟨w, Set.mem_toFinset.mp hw, h⟩
  · exact fun w hw h => successor_not_attached c hc hl conn dis fc hb ⟨w, Set.mem_toFinset.mp hw, h⟩
  · intro w hu hw hk ex ey
    have hqn : w ∉ q.support := by
      intro hm
      rcases (Walk.mem_support_append_iff _ _).mp hm with hm | hm
      · exact hu (List.mem_toFinset.mpr hm)
      rcases (Walk.mem_support_append_iff e W.reverse).mp hm with hm | hm
      · have na : w ≠ a := fun h => hw (by rw [h]; exact List.mem_toFinset.mpr W.end_mem_support)
        have nb : w ≠ b := fun h => hu (by rw [h]; exact List.mem_toFinset.mpr U.end_mem_support)
        exact hk (Set.mem_toFinset.mpr (intK _ hm na nb))
      · exact hw (List.mem_toFinset.mpr (by simpa only [Walk.support_reverse, List.mem_reverse] using hm))
    have hp := hq.concat hqn ey
    exact endpoints_not_adjacent_of_long_path c hc hl _ hp (by rw [Walk.length_concat]; omega) ex
  · intro w ew
    rcases closed z hz w ew with h | h
    · exact Or.inl (Set.mem_toFinset.mpr h)
    · exact Or.inr ⟨by simpa using (both w).mp h, z, hz, ew.symm⟩
  · simpa only [List.toFinset_card_of_nodup hU.1] using boundU
  · rw [Nat.add_comm (W.support.toFinset.filter (G.Adj s.snd)).card, List.toFinset_card_of_nodup hU.2.1]
    exact boundW

end BondyLongestCycles
