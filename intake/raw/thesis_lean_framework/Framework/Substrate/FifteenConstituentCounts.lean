import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Tactic.NormNum

/-!
# `FifteenConstituentCounts` — the per-constituent decomposition of the 15-piece primon

## The claim

A primon is a bound state of `H(167) = 15` intra-primon constituents (Chapter 4 §4.1.6, one
per supersingular `j`-invariant at level 167). The "many bricks" scale picture (`fresh_start/18`
§1: `3 × 8D Kerr = 3 E₈ = 24D`) decomposes the `15` constituents cleanly, every quotient a
framework integer:

* `3 · |Φ(E₈)| = 3 · 240 = 720` — the `24D` (three-`E₈`) root count (three generations);
* `720 / 15 = 48 = |Φ(F₄)|` — **one `F₄` per constituent** (the matter side `E₈ = F₄ × G₂`);
* `240 / 15 = 16 = 2·rank(E₈)` — `16` `E₈` roots per constituent (`N/H`);
* `15 = 12 + 3` — `12` matter constituents (orbit-b) `+ 3` (`1` photon `+ 2` golden), with
  `12 = 3 · 4 = n_c · σ₁` (three cells × the Brandt trace).

The number `15` is **over-determined** — it arrives by four independent routes (so the
constituent count is not a free choice):

1. `H(167) = 15` — the Eichler/supersingular class number (`SupersingularCurveCount.lean`,
   `15 = 1 + 2 + 12`);
2. the `SU(4) ≅ SO(6)` adjoint / first `ℂP³` Laplace mode of the cell horizon (§4.1.4);
3. `3·E₈` reduction `720 / 48 = 15` (this file);
4. the `d = 32` Myers–Perry spin-axis echo `(32−2)/2 = 15 = n_c·S`
   (`KerrExtremalityGolden.lean`, `spin_axis_tower` / `cell_count_echo`).

This is mechanism-neutral counting (no causal arrow): it makes "the primon IS a 15-piece
bound state" concrete, which is what turns the rest of the framework (orbit-b ↔ mesons, the
four chiral vertices → Dirac, the class-number chord → BPS attractors) from algebra into a
many-body structure.

## Tier discipline

* The quotients `720/15 = 48`, `240/15 = 16`, `48 = 2·24`, `16 = 2·8`, `12 = 3·4`, `15 = 12+3`:
  **theorem-grade** (decidable `Nat`).
* "one `F₄` per constituent", "`16` `E₈` roots per constituent", "`15` is the primon's
  constituent count": **identification-grade** (Chapter 4 §4.1.6).

## Source pointers

* `fresh_start/18` §1 ("`3 × 8D Kerr = 24D → 15 cells`": `3·240 = 720`, `720/15 = 48 = |Φ(F₄)|`,
  `240/15 = 16`, matter `12 = 3·4`, `15 = 12 + 3`), §1.5 (the four-fold over-determination of `15`).

## Cross-references

* `Framework/Brandt/SupersingularCurveCount.lean` — `15 = 1 + 2 + 12` (route 1).
* `Framework/Substrate/KerrExtremalityGolden.lean` — `spin_axis_tower` `15`, `cell_count_echo`
  `15 = 3·5` (route 4).
* `Framework/Substrate/F4AsMatter.lean` — `F₄` as the matter side of `E₈ = F₄ × G₂`.
-/

namespace Framework.Substrate

/-- **`3 · |Φ(E₈)| = 720`** — the 24D (three-`E₈`) root count, three generations × 240. -/
theorem three_e8_root_count : 3 * 240 = 720 := by sage

/-- **`720 / 15 = 48 = |Φ(F₄)|`** — one `F₄` (48 roots) per intra-primon constituent. -/
theorem f4_per_constituent : 720 / 15 = 48 := by sage

/-- **`|Φ(F₄)| = 48 = 2 · 24`** — the `F₄` root count (also `|2𝕆|`, the binary octahedral order). -/
theorem f4_root_count : (48 : Nat) = 2 * 24 := by sage

/-- **`240 / 15 = 16`** — `E₈` roots per constituent (`N/H`). -/
theorem e8_per_constituent : 240 / 15 = 16 := by sage

/-- **`16 = 2 · rank(E₈) = 2 · 8`** — the per-constituent `E₈`-root count as twice the rank. -/
theorem sixteen_is_two_rank : (16 : Nat) = 2 * 8 := by sage

/-- **`15 = 12 + 3`** — `12` matter constituents (orbit-b) `+ 3` (`1` photon `+ 2` golden). -/
theorem constituent_split : (15 : Nat) = 12 + 3 := by sage

/-- **The matter count `12 = 3 · 4 = n_c · σ₁`** — three cells times the Brandt trace. -/
theorem matter_count : (12 : Nat) = 3 * 4 := by sage

end Framework.Substrate
