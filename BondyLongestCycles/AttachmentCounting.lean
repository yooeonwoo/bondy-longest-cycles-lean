/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.LocalCycle

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

/-- Sum the bounds on the intervals between successive marked positions. -/
private theorem sum_interval_weights (w : ℕ → ℕ) (s : Finset ℕ) {a b : ℕ} (hab : a < b)
    (hs : ∀ i ∈ s, a < i ∧ i < b ∧ 0 < w i) (ha : 0 < w a) (hb : 0 < w b)
    (gap : ∀ i j, a ≤ i → i < j → j ≤ b → 0 < w i → 0 < w j →
      w i + w j + 2 ≤ 2 * (j - i)) :
    2 * (∑ i ∈ s, (w i + 1)) + w a + w b + 2 ≤ 2 * (b - a) := by
  induction s using Finset.induction_on_max generalizing b with
  | empty => simpa using gap a b le_rfl hab le_rfl ha hb
  | insert m s hm ih =>
    obtain ⟨ham, hmb, hwm⟩ := hs m (Finset.mem_insert_self ..)
    have hh := ih ham (fun i hi =>
      ⟨(hs i (Finset.mem_insert_of_mem hi)).1, hm i hi, (hs i (Finset.mem_insert_of_mem hi)).2.2⟩)
      hwm (fun i j hi hij hj => gap i j hi hij (hj.trans hmb.le))
    have last := gap m b ham.le hmb le_rfl hwm hb
    rw [Finset.sum_insert (fun h => (hm m h).false)]
    omega

/-- Outer vertices attached to a simple path are ordered by their positions
on the longest cycle. The cycle must have room for one position per attachment
and one per incident edge. Position zero is any chosen attachment. -/
theorem count_path_attachments {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a u v : V} (c : G.Walk a a)
    (hc : c.IsCycle) (hl : c.length = G.circumference) (p : G.Walk u v)
    (hp : p.IsPath) (hd : p.support.Disjoint c.support)
    (N : ℕ → Finset ℕ) (hattach : ∀ i j, j ∈ N i → j ≤ p.length ∧ G.Adj (c.getVert i) (p.getVert j))
    (hperiod : N c.length = N 0) (hzero : (N 0).Nonempty)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < c.length ∧ (N i).Nonempty)
    (hz : 0 ∈ S) (hother : ∃ i ∈ S, 0 < i) :
    (∑ i ∈ S, (N i).card) + S.card ≤ c.length := by
  let w := fun i => (N i).card
  have pos : 0 < w 0 := Finset.card_pos.mpr hzero
  have gap (i j : ℕ) (hij : i < j) (hj : j ≤ c.length) (hxy : c.getVert i ≠ c.getVert j)
      (hi' : 0 < w i) (hj' : 0 < w j) : w i + w j + 2 ≤ 2 * (j - i) :=
    attachment_gap c hc hl hp hd hij hj hxy (Finset.card_pos.mp hi') (Finset.card_pos.mp hj')
      (hattach i) (hattach j)
  let m := S.max' ⟨0, hz⟩
  have hm : m ∈ S := S.max'_mem _
  obtain ⟨i, hi, hi'⟩ := hother
  have hmi : i ≤ m := S.le_max' i hi
  have hmpos : 0 < m := hi'.trans_le hmi
  have hmc := (hS m hm).1
  have hwm : 0 < w m := Finset.card_pos.mpr (hS m hm).2
  let T := (S.erase 0).erase m
  have hT : ∀ i ∈ T, 0 < i ∧ i < m ∧ 0 < w i := by
    intro i hi
    obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp hi
    obtain ⟨hn0, hS'⟩ := Finset.mem_erase.mp hi'
    exact ⟨Nat.pos_of_ne_zero hn0, lt_of_le_of_ne (S.le_max' i hS') hne,
      Finset.card_pos.mpr (hS i hS').2⟩
  have hleft := sum_interval_weights w T hmpos hT pos hwm (fun i j _ hij hj =>
    gap i j hij (hj.trans hmc.le) (fun he => hij.ne
      (hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) he)))
  have hper : w c.length = w 0 := congrArg Finset.card hperiod
  have hright := gap m c.length hmc le_rfl (fun he => hmc.ne
    (hc.getVert_injOn (by exact ⟨hmpos, hmc.le⟩) (by exact ⟨by omega, le_rfl⟩) he)) hwm
    (hper ▸ pos)
  have hme : m ∈ S.erase 0 := Finset.mem_erase.mpr ⟨hmpos.ne', hm⟩
  have sumEq : (∑ i ∈ S, (w i + 1)) =
      (w 0 + 1) + ((w m + 1) + ∑ i ∈ T, (w i + 1)) := by
    rw [← Finset.add_sum_erase S (fun i => w i + 1) hz,
      ← Finset.add_sum_erase (S.erase 0) (fun i => w i + 1) hme]
  have total : (∑ i ∈ S, (w i + 1)) ≤ c.length := by omega
  simpa [w, Finset.sum_add_distrib] using total

end BondyLongestCycles
