# Bondy's Longest Cycles Conjecture — Classical Cases in Lean 4

Given a finite simple graph, choose a longest cycle and remove its vertices. This Lean 4 package proves three results bounding the length of paths in the remaining graph, where `n` is the number of vertices and `δ` is the minimum degree.

| Palomar Theorem | Hypotheses | Conclusion |
| --- | --- | --- |
| `BondyLongestCycles.bondy_one` | 1-connected, `δ ≥ n/2` | Every longest cycle visits every vertex (Dirac's theorem). |
| `BondyLongestCycles.bondy_two` | 2-connected, `δ ≥ (n+2)/3` | No edge lies outside a longest cycle (Nash–Williams's theorem). |
| `BondyLongestCycles.bondy_three_small_order` | 3-connected, `δ ≥ (n+6)/4`, and **`n ≤ 13` or `n ∈ {15, 16, 19}`** | Every path outside a longest cycle has at most two vertices. |

The first theorem is Dirac's theorem and the second is Nash–Williams's theorem. In the third, integrality of `δ` implies that on the listed vertex counts `4δ ≥ n + 6` already forces `3δ ≥ n + 2`; since 3-connectivity implies 2-connectivity, the second theorem applies directly. This third statement explicitly carries the small-order hypothesis; the general `k = 3` case and Ma–Ning–Zhao's large-graph theorem are outside the scope of this package. [arXiv:2606.03696](https://arxiv.org/abs/2606.03696) · [Small-order proof](BondyLongestCycles/ClassicalCases.lean)

## Provenance and Proof Overview

In `Challenge.lean` and `Solution.lean`, the types of the first two theorems match the pinned Formal Conjectures declarations byte for byte (up to declaration names), and the library also exports the original names `Arxiv.«2606.03696».bondy_conjecture.variants.one` and `Arxiv.«2606.03696».bondy_conjecture.variants.two`. The definitions `IsKConnected`, `cycleLengths`, `circumference`, and `offWalk` come from the same Apache-2.0 revision (`f606af160664c5a10952e9a957b100a1cd45bbeb`). All proofs are written independently using Lean 4 and Mathlib. [Sources and license](formalization.yaml)

The proof of Dirac's theorem counts neighbors of the two endpoints of a longest path to close it into a cycle. The proof of Nash–Williams's theorem assumes a nontrivial component off a longest cycle and shows that the sum of degrees of two successor vertices on the cycle and one vertex in the component is at most `n + 1`, contradicting the minimum-degree bound `n + 2`. [Dirac proof](BondyLongestCycles/Dirac.lean) · [Nash–Williams proof](BondyLongestCycles/NashTheorem.lean) · [Degree-sum reference, pp. 64–65](https://ris.utwente.nl/ws/files/6736746/Bauer90long.pdf)

## Verification

The project pins Lean and Mathlib `v4.35.0-rc2`. `Challenge.lean` contains the upstream definitions and the three theorem statements with deliberate `sorry` placeholders. `Solution.lean` exports the independent proofs. `comparator.json` selects the three theorem names with `"definition_names": []` and permits only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. [Comparator configuration](comparator.json)

```sh
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import Solution
#print axioms BondyLongestCycles.bondy_one
#print axioms BondyLongestCycles.bondy_two
#print axioms BondyLongestCycles.bondy_three_small_order
LEAN
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake env leanchecker Solution
```

On Linux with `bwrap`, run `bash scripts/verify-comparator.sh` to verify all three theorems across Lean's kernel, NanoDa, and con-ron. The local verification transcript is in `.lake/verification.txt`.

Licensed under [Apache-2.0](LICENSE).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex with Lean 4 and Mathlib (gpt-6.2-astra)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
