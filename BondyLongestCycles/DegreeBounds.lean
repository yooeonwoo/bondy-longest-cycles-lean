/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import BondyLongestCycles.Dirac
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open SimpleGraph

namespace BondyLongestCycles

/-- The explicit order threshold is the point at which the degree bound gives
the hypothesis of the local Jung theorem. -/
theorem explicit_threshold_iff {k n : ℕ} :
    5 * k ^ 2 + 7 * k ≤ n ↔
      (6 : ℝ) * k ≤ ((n : ℝ) + k * (k - 1)) / (k + 1) := by
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  have hcast : 5 * k ^ 2 + 7 * k ≤ n ↔ 5 * (k : ℝ) ^ 2 + 7 * k ≤ n := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  constructor <;> intro h <;> linarith

/-- When the order is at most `2k + 2`, integral rounding puts the minimum
degree in the Hamiltonian range. -/
theorem dirac_bound_of_small_order {k n d : ℕ} (hk : 1 ≤ k) (hn : n ≤ 2 * k + 2)
    (hd : ((n : ℝ) + k * (k - 1)) / (k + 1) ≤ d) : n ≤ 2 * d := by
  have hd' := (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp hd
  by_cases h : n ≤ 2 * k
  · have hm : 0 ≤ ((2 : ℝ) * k - n) * (k - 1) :=
      mul_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ 2 * k - n by omega))
        (by exact_mod_cast (show (0 : ℤ) ≤ k - 1 by omega))
    have e : (n : ℝ) * (k + 1) ≤ (2 * d) * (k + 1) := by linarith
    have ec := (mul_le_mul_iff_left₀ (a := (k : ℝ) + 1) (by positivity)).mp e
    exact_mod_cast ec
  · have hnd : (2 : ℝ) * k < n := by exact_mod_cast Nat.lt_of_not_ge h
    have hmul : (k : ℝ) * (k + 1) < d * (k + 1) := by linarith
    have hkd : k < d := by exact_mod_cast (lt_of_mul_lt_mul_right hmul (by positivity))
    omega

theorem longest_cycle_small_order {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hG : G.IsKConnected k) (hn : Fintype.card V ≤ 2 * k + 2)
    (hd : ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hl : c.length = G.circumference) :
    c.IsHamiltonianCycle := by
  have conn := hG.2 ∅ (by simpa using (show 0 < k by omega))
  have he : ((∅ : Finset V) : Set V)ᶜ = Set.univ := by ext; simp
  rw [he] at conn
  exact longest_cycle_dirac c hc hl (G.induceUnivIso.connected_iff.mp conn)
    (dirac_bound_of_small_order hk hn hd)

end BondyLongestCycles
