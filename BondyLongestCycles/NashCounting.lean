/-
Copyright 2026 Eonwoo Yoo. Licensed under Apache-2.0.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace BondyLongestCycles

/-- On one of the two cycle intervals, shift the left endpoint's neighbors
back a position. Each marked attachment and its successor leave at least one
position unused by both endpoint neighborhoods. -/
theorem two_neighborhoods_on_interval {n : ℕ} (L R A : Finset ℕ)
    (hL : ∀ i ∈ L, 0 < i ∧ i < n) (hR : R ⊆ Finset.range n)
    (h1 : ∀ i ∈ R, i + 1 ∉ L) (h2 : ∀ i ∈ R, i + 2 ∉ L)
    (hA : ∀ i ∈ A, i + 1 < n ∧ i + 1 ∉ L ∧ i + 1 ∉ R ∧ i + 1 ∉ A) :
    L.card + R.card + A.card ≤ n := by
  let P := L.image (fun i => i - 1)
  let f := fun i => if i ∈ R then i + 1 else i
  have hp : P.card = L.card := Finset.card_image_of_injOn (by
    intro x hx y hy hxy
    have := (hL x hx).1
    have := (hL y hy).1
    change x - 1 = y - 1 at hxy
    omega)
  have pr : Disjoint P R := Finset.disjoint_left.mpr (by
    intro z hz hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have h := h1 _ hr
    have he : j - 1 + 1 = j := by have := (hL j hj).1; omega
    exact h (he ▸ hj))
  have hf (i : ℕ) : i ≤ f i ∧ f i ≤ i + 1 := by
    dsimp [f]
    split <;> omega
  have inj : Set.InjOn f (A : Set ℕ) := by
    intro i hi j hj he
    have hfi := hf i
    have hfj := hf j
    have hi' := (hA i hi).2.2.2
    have hj' := (hA j hj).2.2.2
    by_contra h
    rcases (show i + 1 = j ∨ j + 1 = i by omega) with e | e
    · exact hi' (e ▸ hj)
    · exact hj' (e ▸ hi)
  have dis : Disjoint (P ∪ R) (A.image f) := Finset.disjoint_left.mpr (by
    rintro z hz ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, hsl, hsr, _⟩ := hA i hi
    rcases Finset.mem_union.mp hz with hm | hr
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
      have hpos := (hL j hj).1
      by_cases hir : i ∈ R
      · have hh : j = i + 2 := by simp [f, hir] at he; omega
        exact h2 i hir (hh ▸ hj)
      · have hh : j = i + 1 := by simp [f, hir] at he; omega
        exact hsl (hh ▸ hj)
    · by_cases hir : i ∈ R
      · exact hsr (by simpa [f, hir] using hr)
      · simp [f, hir] at hr)
  have sub : (P ∪ R) ∪ A.image f ⊆ Finset.range n := by
    intro i hi
    rcases Finset.mem_union.mp hi with hm | hm
    · rcases Finset.mem_union.mp hm with z | z
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp z
        exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (hL j hj).2)
      · exact hR z
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr ((hf j).2.trans_lt (hA j hj).1)
  have bound := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis, Finset.card_union_of_disjoint pr, hp,
    Finset.card_image_of_injOn inj, Finset.card_range] at bound

end BondyLongestCycles
