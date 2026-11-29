/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.AttachmentSuccessors

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem count_index_lower {u v : V} (p : G.Walk u v) (test : V → Prop)
    [DecidablePred test] :
    (p.support.toFinset.filter test).card ≤
      ((Finset.range (p.length + 1)).filter fun i => test (p.getVert i)).card := by
  let T := (Finset.range (p.length + 1)).filter fun i => test (p.getVert i)
  have sub : p.support.toFinset.filter test ⊆ T.image p.getVert := by
    intro z hz
    obtain ⟨hm, ht⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hm)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨by simpa using hi, ht⟩, rfl⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- Count both endpoint neighborhoods on one of the two arcs left by the ear.
Each attachment apart from the final vertex costs one additional position. -/
theorem arc_neighborhood_count {a b : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hl : c.length = G.circumference) {K : Set V} [DecidablePred (Attached G K)]
    (conn : (G.induce K).Connected) (dis : ∀ z ∈ K, z ∉ c.support)
    {d f : G.Dart} (hd : d ∈ c.darts) (hf : f ∈ c.darts) (ad : Attached G K d.fst)
    (af : Attached G K f.fst) (U : G.Walk d.snd b) (q : G.Walk d.snd f.snd)
    (hq : q.IsPath) (hlq : c.length < q.length) (hU : U.length ≤ q.length)
    (hget : ∀ i ≤ U.length, q.getVert i = U.getVert i)
    (hinc : ∀ e ∈ U.darts, e ∈ c.darts) :
    (U.support.toFinset.filter (G.Adj d.snd)).card + (U.support.toFinset.filter (G.Adj f.snd)).card +
      ((U.support.toFinset.erase b).filter (Attached G K)).card ≤ U.support.length := by
  let I := Finset.range (U.length + 1)
  let L := I.filter fun i => G.Adj d.snd (U.getVert i)
  let R := I.filter fun i => G.Adj f.snd (U.getVert i)
  let A := (Finset.range U.length).filter fun i => Attached G K (U.getVert i)
  have ml (i : ℕ) : i ∈ L ↔ i ≤ U.length ∧ G.Adj d.snd (U.getVert i) := by simp [L, I]
  have mr (i : ℕ) : i ∈ R ↔ i ≤ U.length ∧ G.Adj f.snd (U.getVert i) := by simp [R, I]
  have ma (i : ℕ) : i ∈ A ↔ i < U.length ∧ Attached G K (U.getVert i) := by simp [A]
  have uncross (i j : ℕ) (hi : i ∈ R) (hij : i < j) (h₂ : j ≤ i + 2) : j ∉ L := by
    intro hj
    obtain ⟨hi', ei⟩ := (mr i).mp hi
    obtain ⟨hj', ej⟩ := (ml j).mp hj
    exact no_short_crossing c hc hl q hq hlq hij h₂ (hj'.trans hU)
      (by rwa [hget i hi']) (by rwa [hget j hj'])
  have bound := two_neighborhoods_on_interval (n := U.length + 1) L R A (by
    intro i hi
    obtain ⟨hle, he⟩ := (ml i).mp hi
    have hn : i ≠ 0 := by rintro rfl; simp at he
    omega) (Finset.filter_subset _ _)
    (fun i hi => uncross i (i + 1) hi (by omega) (by omega))
    (fun i hi => uncross i (i + 2) hi (by omega) (by omega)) (by
      intro i hi
      obtain ⟨hlt, hat⟩ := (ma i).mp hi
      let e : G.Dart := ⟨(U.getVert i, U.getVert (i + 1)), U.adj_getVert_succ hlt⟩
      have he : e ∈ U.darts := by
        rw [show e = U.darts[i]'(by simpa using hlt) from (U.darts_getElem_eq_getVert _ _).symm]
        exact List.getElem_mem ..
      have hec := hinc _ he
      exact ⟨by omega, fun h => attachment_successors_not_adjacent c hc hl conn dis hd hec ad hat
        ((ml _).mp h).2, fun h => attachment_successors_not_adjacent c hc hl conn dis hf hec af hat
        ((mr _).mp h).2, fun h => successor_not_attached c hc hl conn dis hec hat ((ma _).mp h).2⟩)
  have left := count_index_lower U (G.Adj d.snd)
  have right := count_index_lower U (G.Adj f.snd)
  have sub : (U.support.toFinset.erase b).filter (Attached G K) ⊆ A.image U.getVert := by
    intro z hz
    obtain ⟨hm, ht⟩ := Finset.mem_filter.mp hz
    obtain ⟨hne, hsu⟩ := Finset.mem_erase.mp hm
    obtain ⟨i, eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hsu)
    have lt : i < U.length := by
      rcases hi.lt_or_eq with h | rfl
      · exact h
      · exact (hne (by simpa using eq.symm)).elim
    exact Finset.mem_image.mpr ⟨i, (ma i).mpr ⟨lt, eq ▸ ht⟩, eq⟩
  have marks := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [U.length_support]
  change _ ≤ L.card at left
  change _ ≤ R.card at right
  omega

end BondyLongestCycles
