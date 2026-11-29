/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.AttachmentCounting
import Mathlib.Tactic.Linarith

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All neighbors of a vertex in a component spanned by the external path
are either on the cycle or among the other vertices of the path. -/
private theorem outside_neighbors {x u v y : V} (c : G.Walk x x) (hc : c.IsCycle)
    (p : G.Walk u v) (hp : p.IsPath) (hy : y ∈ p.support)
    (closed : ∀ z ∈ p.support, ∀ t, G.Adj z t → t ∈ p.support ∨ t ∈ c.support) :
    G.minDegree - p.length ≤ ((Finset.range c.length).filter (fun i => G.Adj (c.getVert i) y)).card := by
  let T := (Finset.range c.length).filter fun i => G.Adj (c.getVert i) y
  have sub : G.neighborFinset y ⊆ p.support.toFinset.erase y ∪ T.image c.getVert := by
    intro z hz
    have h := (G.mem_neighborFinset _ _).mp hz
    rcases closed y hy z h with hin | hcZ
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h.ne.symm, List.mem_toFinset.mpr hin⟩)
    · obtain ⟨i, hiz, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hcZ
      have ⟨j, hj, he⟩ : ∃ j < c.length, c.getVert j = z := by
        rcases hi.lt_or_eq with hlt | rfl
        · exact ⟨i, hlt, hiz⟩
        · exact ⟨0, by have := hc.three_le_length; omega, by simpa using hiz⟩
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, he ▸ h.symm⟩, he⟩
  have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem (List.mem_toFinset.mpr hy),
    List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hcard
  have himg : (T.image c.getVert).card ≤ T.card := Finset.card_image_le
  have hmin := G.minDegree_le_degree y
  change G.minDegree - p.length ≤ T.card
  omega

/-- Count the two types of contributions of selected path vertices: for each
one the incident edges, and once more their common minimum number of neighbors. -/
theorem circumference_bound_of_marked_path_at_attachment {a u v : V}
    (c : G.Walk a a) (hc : c.IsCycle) (hl : c.length = G.circumference)
    (p : G.Walk u v) (hp : p.IsPath) (hd : p.support.Disjoint c.support)
    (J : Finset ℕ) (hin : ∀ j ∈ J, j ≤ p.length)
    (base : ∃ j ∈ J, G.Adj a (p.getVert j)) {d : ℕ} (hn : 2 ≤ d)
    (nb : ∀ j ∈ J, d ≤ ((Finset.range c.length).filter (fun i => G.Adj (c.getVert i) (p.getVert j))).card) :
    (J.card + 1) * d ≤ c.length := by
  let I := Finset.range c.length
  let N := fun i => J.filter (fun j => G.Adj (c.getVert i) (p.getVert j))
  let T := fun j => I.filter (fun i => G.Adj (c.getVert i) (p.getVert j))
  let S := I.filter (fun i => (N i).Nonempty)
  have hS : ∀ i ∈ S, i < c.length ∧ (N i).Nonempty := by simp [S, I]
  have ns (i : ℕ) (j : ℕ) : j ∈ N i ↔ j ∈ J ∧ G.Adj (c.getVert i) (p.getVert j) :=
    Finset.mem_filter
  have ts (j : ℕ) (i : ℕ) : i ∈ T j ↔ i ∈ I ∧ G.Adj (c.getVert i) (p.getVert j) :=
    Finset.mem_filter
  have incl (j : ℕ) (hj : j ∈ J) : T j ⊆ S := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨((ts j i).mp hi).1, ⟨j, (ns i j).mpr ⟨hj, ((ts j i).mp hi).2⟩⟩⟩
  obtain ⟨j, hj, haj⟩ := base
  have hScard := (nb j hj).trans (Finset.card_le_card (incl j hj))
  have hN0 : (N 0).Nonempty := ⟨j, (ns _ _).mpr ⟨hj, by simpa using haj⟩⟩
  have hcpos := hc.three_le_length
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨by simp [I]; omega, hN0⟩
  have other : ∃ i ∈ S, 0 < i := by
    by_contra! h
    have sub : S ⊆ {0} := fun i hi => Finset.mem_singleton.mpr (by have := h i hi; omega)
    have bound := Finset.card_le_card sub
    simp only [Finset.card_singleton] at bound
    omega
  have hs := count_path_attachments c hc hl p hp hd N
    (fun i j h => ⟨hin j ((ns _ _).mp h).1, ((ns _ _).mp h).2⟩)
    (by simp [N]) hN0 S hS h0S other
  have swap : ∑ i ∈ S, (N i).card = ∑ j ∈ J, (T j).card := by
    have hSI : ∑ i ∈ S, (N i).card = ∑ i ∈ I, (N i).card := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi h
      by_contra! hne
      exact h (Finset.mem_filter.mpr ⟨hi, Finset.card_pos.mp (by omega)⟩)
    rw [hSI]
    simp only [N, T, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [swap] at hs
  have low : J.card * d ≤ ∑ j ∈ J, (T j).card := by
    simpa using (Finset.sum_le_sum (s := J) (fun j hj => nb j hj))
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The small-path case of the local circumference estimate for a component
with a spanning path. The base of the cycle is any attachment of the path. -/
theorem circumference_bound_of_spanning_path_at_attachment {a u v : V}
    (c : G.Walk a a) (hc : c.IsCycle) (hl : c.length = G.circumference)
    (p : G.Walk u v) (hp : p.IsPath) (hd : p.support.Disjoint c.support)
    (closed : ∀ z ∈ p.support, ∀ t, G.Adj z t → t ∈ p.support ∨ t ∈ c.support)
    (base : ∃ j ≤ p.length, G.Adj a (p.getVert j)) (hn : 2 ≤ G.minDegree - p.length) :
    (p.support.length + 1) * (G.minDegree - p.length) ≤ c.length := by
  have e : p.support.length = (Finset.range (p.length + 1)).card := by simp
  rw [e]
  apply circumference_bound_of_marked_path_at_attachment c hc hl p hp hd (Finset.range (p.length + 1))
    (by simp) (by simpa using base) hn
  exact fun j _ => outside_neighbors c hc p hp (p.getVert_mem_support _) closed

/-- Circumference bound for a component whose vertices lie on a single path. -/
theorem circumference_bound_of_spanning_path {a u v : V}
    (c : G.Walk a a) (hc : c.IsCycle) (hl : c.length = G.circumference)
    (p : G.Walk u v) (hp : p.IsPath) (hd : p.support.Disjoint c.support)
    (closed : ∀ z ∈ p.support, ∀ t, G.Adj z t → t ∈ p.support ∨ t ∈ c.support)
    (hn : 2 ≤ G.minDegree - p.length) :
    (p.support.length + 1) * (G.minDegree - p.length) ≤ c.length := by
  have nb := outside_neighbors c hc p hp p.start_mem_support closed
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < G.minDegree - p.length) nb)
  obtain ⟨_, hadj⟩ := Finset.mem_filter.mp hi
  let b := c.getVert i
  have hb : b ∈ c.support := c.getVert_mem_support i
  let r := c.rotate b hb
  have hrlen : r.length = c.length := Walk.length_rotate ..
  rw [← hrlen]
  apply circumference_bound_of_spanning_path_at_attachment r (hc.rotate hb) (hrlen.trans hl)
    p hp _ _ _ hn
  · exact List.disjoint_left.mpr fun z hz h => hd hz ((c.mem_support_rotate_iff b hb).mp h)
  · intro z hz t h
    exact (closed z hz t h).imp_right ((c.mem_support_rotate_iff b hb).mpr)
  · exact ⟨0, Nat.zero_le _, by simpa [b] using hadj⟩

omit [DecidableRel G.Adj] [DecidableEq V] in
theorem cycle_add_off_path_order_le {a u v : V} {c : G.Walk a a} {p : G.Walk u v}
    (hc : c.IsCycle) (hp : p.IsPath) (hd : p.support.Disjoint c.support) :
    c.length + p.support.length ≤ Fintype.card V := by
  have dis : p.support.Disjoint c.support.tail := fun _ h h' => hd h (List.mem_of_mem_tail h')
  have h := (List.nodup_append'.mpr ⟨hp.support_nodup, hc.support_nodup, dis⟩).length_le_card
  simp only [List.length_append, List.length_tail, Walk.length_support] at h ⊢
  omega

/-- Concavity of the product in the small-path part of the local theorem. -/
private theorem small_path_product {a b k : ℕ} (ha : k ≤ a) (hb : k ≤ b) :
    k * (a + b - k) ≤ a * b := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show k + x + (k + y) - k = k + x + y by omega]
  nlinarith

/-- If the lower bound from the local Jung theorem holds, the Bondy degree
threshold excludes any path with at least `k` vertices spanning an exterior component. -/
theorem bound_of_jung_of_spanning_path {a u v : V} {k : ℕ} (hk : 1 ≤ k) (hδ : k ≤ G.minDegree)
    (c : G.Walk a a) (hc : c.IsCycle) (hl : c.length = G.circumference)
    (p : G.Walk u v) (hp : p.IsPath) (hd : p.support.Disjoint c.support)
    (closed : ∀ z ∈ p.support, ∀ t, G.Adj z t → t ∈ p.support ∨ t ∈ c.support)
    (hdeg : Fintype.card V + k * (k - 1) ≤ (k + 1) * G.minDegree)
    (hjung : k * (G.minDegree - k + 2) ≤ c.length) : p.support.length + 1 ≤ k := by
  by_contra! h
  have hn := cycle_add_off_path_order_le hc hp hd
  have eql : G.minDegree = (G.minDegree - k) + k := by omega
  have ek : k - 1 + 1 = k := by omega
  have hsize : p.support.length ≤ G.minDegree - k := by
    nlinarith only [hn, hdeg, hjung, congrArg (k * ·) ek, congrArg ((k + 1) * ·) eql]
  have hlen := p.length_support
  have hb : k + 1 ≤ G.minDegree - p.length := by omega
  have harea := circumference_bound_of_spanning_path c hc hl p hp hd closed (by omega)
  have prod := small_path_product (by omega : k + 1 ≤ p.support.length + 1) hb
  rw [show p.support.length + 1 + (G.minDegree - p.length) - (k + 1) =
    G.minDegree - k + 1 by omega] at prod
  nlinarith only [hn, hdeg, harea, prod, h, congrArg (k * ·) ek, congrArg ((k + 1) * ·) eql]

end BondyLongestCycles
