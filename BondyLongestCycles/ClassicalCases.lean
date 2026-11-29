/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.NashTheorem
import Mathlib.Tactic.Linarith

@[expose] public section

open SimpleGraph Arxiv.«2606.03696»

namespace BondyLongestCycles

/-- Exactly the orders for which integral rounding in the three-connected
degree threshold alone forces the two-connected degree threshold. -/
theorem three_degree_implies_two_iff (n : ℕ) :
    (∀ d : ℕ, n + 6 ≤ 4 * d → n + 2 ≤ 3 * d) ↔
      n ≤ 13 ∨ n = 15 ∨ n = 16 ∨ n = 19 := by
  constructor
  · intro h
    have := h ((n + 9) / 4) (by omega)
    omega
  · intro h d hd
    rcases h with h | rfl | rfl | rfl <;> omega

/-- In this range the longer-path exclusion follows from the already stronger
dominating-cycle conclusion of Nash-Williams. -/
theorem bondy_three_of_small_order {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsKConnected 3)
    (hd : ((Fintype.card V : ℝ) + 6) / 4 ≤ G.minDegree)
    (hsize : Fintype.card V ≤ 13 ∨ Fintype.card V = 15 ∨ Fintype.card V = 16 ∨ Fintype.card V = 19)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hl : c.length = G.circumference)
    (u v : offWalk c) (p : (G.induce (offWalk c)).Walk u v) (hp : p.IsPath) :
    p.support.length + 1 ≤ 3 := by
  have h₂ : G.IsKConnected 2 := ⟨lt_trans (by decide : 2 < 3) hG.1, fun S h => hG.2 S (by omega)⟩
  have deg : Fintype.card V + 6 ≤ 4 * G.minDegree := by
    exact_mod_cast (show (Fintype.card V : ℝ) + 6 ≤ 4 * G.minDegree by linarith)
  have nh := (three_degree_implies_two_iff _).mpr hsize G.minDegree deg
  have d' : (Fintype.card V : ℝ) + 2 ≤ 3 * (G.minDegree : ℝ) := by exact_mod_cast nh
  exact (bondy_conjecture.variants.two h₂ (by linarith) c hc hl u v p hp).trans (by decide)

end BondyLongestCycles
