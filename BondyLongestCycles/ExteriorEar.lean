/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.PathCrossing
public import BondyLongestCycles.DFS
public import BondyLongestCycles.NashCounting

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

variable {V : Type*} {G : SimpleGraph V}

/-- Append paths whose only common vertex is the endpoint at which they meet. -/
private theorem glue_paths {a b c : V} {s : G.Walk a b} {t : G.Walk b c}
    (hs : s.IsPath) (ht : t.IsPath) (h : ∀ z ∈ s.support, z ∈ t.support → z = b) :
    (s.append t).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append, List.nodup_append']
  refine ⟨hs.support_nodup, ht.support_nodup.tail, List.disjoint_left.mpr ?_⟩
  intro z hz hzt
  obtain rfl := h z hz (List.mem_of_mem_tail hzt)
  have hn := ht.support_nodup
  rw [← t.cons_tail_support, List.nodup_cons] at hn
  exact hn.1 hzt

/-- Split a cycle at the ends of an exterior ear. The tail of each arc starts at
the successor of the split vertex. Joining these two tails through the ear
yields a path containing all the cycle vertices. -/
theorem path_through_ear {a b : V} (s : G.Walk a b) (t : G.Walk b a) (e : G.Walk b a)
    (hc : (s.append t).IsCycle) (hab : a ≠ b) (he : e.IsPath)
    (hout : ∀ z ∈ e.support, z ≠ a → z ≠ b → z ∉ (s.append t).support) :
    (s.tail.append (e.append t.tail.reverse)).IsPath := by
  have hs := hc.isPath_of_append_left (Walk.not_nil_of_ne hab.symm)
  have ht := hc.isPath_of_append_right (Walk.not_nil_of_ne hab)
  have hd := hc.support_nodup
  rw [Walk.tail_support_append, List.nodup_append'] at hd
  have ssub {z : V} (h : z ∈ s.tail.support) : z ∈ s.support.tail := s.support_tail_of_not_nil
    (Walk.not_nil_of_ne hab) ▸ h
  have tsub {z : V} (h : z ∈ t.tail.support) : z ∈ t.support.tail := t.support_tail_of_not_nil
    (Walk.not_nil_of_ne hab.symm) ▸ h
  have hdis : s.tail.support.Disjoint t.tail.support :=
    List.disjoint_left.mpr fun _ h h' => hd.2.2 (ssub h) (tsub h')
  have hbn : b ∉ t.tail.support := hdis s.tail.end_mem_support
  have han : a ∉ s.tail.support := fun h => hdis h t.tail.end_mem_support
  have htr : t.tail.reverse.IsPath := (ht.drop 1).reverse
  have het : (e.append t.tail.reverse).IsPath := by
    apply glue_paths he htr
    intro z hz ht'
    have hzt : z ∈ t.tail.support := by simpa only [Walk.support_reverse, List.mem_reverse] using ht'
    by_contra h
    exact hout z hz h (fun h => hbn (h ▸ hzt)) ((s.mem_support_append_iff t).mpr
      (Or.inr (List.mem_of_mem_tail (tsub hzt))))
  apply glue_paths (hs.drop 1) het
  intro z hz hzt
  rcases (e.mem_support_append_iff _).mp hzt with hze | hzr
  · by_contra h
    exact hout z hze (fun h => han (h ▸ hz)) h ((s.mem_support_append_iff t).mpr
      (Or.inl (List.mem_of_mem_tail (ssub hz))))
  · exact (hdis hz (by simpa only [Walk.support_reverse, List.mem_reverse] using hzr)).elim

/-- The two endpoint neighborhoods cannot cross at distance one or two on a
path containing at least two vertices more than a longest cycle. -/
theorem no_short_crossing [Fintype V] [DecidableRel G.Adj] {u v a : V}
    (c : G.Walk a a) (hc : c.IsCycle) (hl : c.length = G.circumference)
    (p : G.Walk u v) (hp : p.IsPath) (hsize : c.length < p.length)
    {i j : ℕ} (hij : i < j) (hdist : j ≤ i + 2) (hj : j ≤ p.length) :
    G.Adj v (p.getVert i) → ¬ G.Adj u (p.getVert j) := by
  intro ht hs
  have h3 := hc.three_le_length
  obtain ⟨_, w, hw, he⟩ := cycle_skipping_positions hp hij hj hs ht (by omega)
  have bound := DFS.cycle_length_le hw
  omega

/-- Two-connectivity forces a matching of size two from a nontrivial
exterior component to the cycle: no single vertex can cover all attachment edges. -/
theorem two_distinct_attachments [Fintype V] [DecidableEq V] (hg : G.IsKConnected 2)
    {A B : Set V} (hA : A.Nontrivial) (hB : B.Nontrivial) (hd : Disjoint A B)
    (closed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∉ A → y ∈ B) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ x' ∈ A, ∃ y' ∈ B, x ≠ x' ∧ y ≠ y' ∧ G.Adj x y ∧ G.Adj x' y' := by
  classical
  have avoid (z : V) : ∃ x ∈ A, ∃ y ∈ B, x ≠ z ∧ y ≠ z ∧ G.Adj x y := by
    obtain ⟨u, hu, huz⟩ := hA.exists_ne z
    obtain ⟨v, hv, hvz⟩ := hB.exists_ne z
    let F : Finset V := {z}
    have conn := hg.2 F (by simp [F])
    have hu' : u ∈ ((F : Set V)ᶜ) := by simpa [F] using huz
    have hv' : v ∈ ((F : Set V)ᶜ) := by simpa [F] using hvz
    obtain ⟨w⟩ := conn.preconnected ⟨u, hu'⟩ ⟨v, hv'⟩
    let S := {w : ((F : Set V)ᶜ : Set V) | w.val ∈ A}
    obtain ⟨d, _, hda, hdb⟩ := w.exists_boundary_dart S hu (fun h => Set.disjoint_left.mp hd h hv)
    have ha : (d.fst : V) ≠ z := by simpa [F] using d.fst.property
    have hb : (d.snd : V) ≠ z := by simpa [F] using d.snd.property
    exact ⟨_, hda, _, closed _ hda _ d.adj hdb, ha, hb, d.adj⟩
  obtain ⟨u, hu, v, hv, _⟩ := hA
  obtain ⟨x, hx, y, hy, _, _, e⟩ := avoid u
  obtain ⟨x₁, hx₁, y₁, hy₁, h₁, _, e₁⟩ := avoid x
  by_cases h : y₁ = y
  · subst y₁
    obtain ⟨x₂, hx₂, y₂, hy₂, _, h₂, e₂⟩ := avoid y
    by_cases eq : x₂ = x
    · exact ⟨x₁, hx₁, y, hy, x₂, hx₂, y₂, hy₂, eq ▸ h₁, h₂.symm, e₁, e₂⟩
    · exact ⟨x, hx, y, hy, x₂, hx₂, y₂, hy₂, Ne.symm eq, h₂.symm, e, e₂⟩
  · exact ⟨x, hx, y, hy, x₁, hx₁, y₁, hy₁, h₁.symm, Ne.symm h, e, e₁⟩

end BondyLongestCycles
