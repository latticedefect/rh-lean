import Framework.Bedrock.Constants
import LeanSage

/-!
# `ExceptionalLadder` — the F₄/G₂ webs are one Magic-Square ladder, B₂(167)-anchored

## The claim

The F₄ matter web (`F4Web.lean`, Ch 13 §13.2.1) and the G₂ gauge web (Ch 13 §13.2.2)
are two summands of ONE E₈ adjoint branching, and the bottom of ONE classical ladder —
the Freudenthal–Tits Magic-Square right column `G₂ → F₄ → E₆ → E₇ → E₈` — each rung of
which the framework anchors with a `B₂(167)` spectral identity (Ch 8 §8.2, Ch 13 §13.2.3,
`view:webs-are-one-ladder`). This module attests the cheap integer relations; the heavy
spectral data (`|det B₂(167)| = 27`, `N_{B₆} = 144`) is Sage-computed and Wolfram-
cross-checked in `experiments/sage/ch13_engagements/06_exceptional_ladder.sage`.

  (A) branching   248 = (52,1)+(1,14)+(26,7) = 52 + 14 + 182,  182 = 26·7  (the seam)
  (B) right column dims  G₂,F₄,E₆,E₇,E₈ = 14,52,78,133,248  (= roots + rank)
  (C) Brandt reach-throughs  |det B₂(167)| = 27 = n_c³ = dim J₃(𝕆);
                             N_{B₆} − β₀ = 144 − 11 = 133 = dim E₇;
                             |Φ(E₈)| + rank E₈ = 240 + 8 = 248 = dim E₈
  (D) Freudenthal ladder  27 → 56 → 133 → 248,  56 = rank(E₈)·b = 8·7
  (E) McKay orders  {|2T|,|2O|,|2I|} = {24,48,120} = {2 Z_A, |Φ(F₄)|, Σ mᵢ(E₈)}
  (F) strong seam  72 = dim E₆ − rank E₆ = Z_A·Z_B = α_s⁻²  ⇒  Monster 71 = 72 − 1

## Tier

- Integer relations below (`decide`): **theorem-grade**.
- `|det B₂(167)| = 27`, `N_{B₆} = 144`, the Lie dims: **computation-grade** (Sage), named here.
- "the webs are one ladder" / "rung-by-rung anchored": **identification-grade** (Ch 8 §8.2,
  Ch 13 §13.2.3).

## Cross-references

- `experiments/sage/ch13_engagements/06_exceptional_ladder.sage` — the receipt.
- `Framework/Cascade/F4Web.lean` (F₄ matter + G₂ gauge webs),
  `Framework/Cascade/MonsterPrimesWeb.lean` (the 71 = 72−1 strong tagging).
- `Framework/Substrate/MagicSquareColumn.lean`, `Framework/Substrate/E8DecompositionF4G2.lean`,
  `Framework/Substrate/F4AsMatter.lean` (the existing Lie-side attestations).
-/

namespace Framework.Cascade

/-! ### (A) the E₈ branching and its bifundamental seam -/

/-- `248 = (52,1) ⊕ (1,14) ⊕ (26,7) = 52 + 14 + 182`, with the seam `182 = 26·7`
    (F₄-fundamental × G₂-fundamental). -/
theorem e8_branching_f4_g2 : (52 : Nat) + 14 + 26 * 7 = 248 ∧ (26 : Nat) * 7 = 182 := by sage

/-! ### (B) the right-column adjoint dimensions (roots + rank) -/

/-- `G₂,F₄,E₆,E₇,E₈ adjoint dims = 14,52,78,133,248` as `|Φ| + rank`. -/
theorem right_column_dims :
    (12 + 2 = (14 : Nat)) ∧ (48 + 4 = 52) ∧ (72 + 6 = 78) ∧ (126 + 7 = 133) ∧ (240 + 8 = 248) := by
  decide

/-! ### (C) the three B₂(167) reach-through anchors -/

/-- `|det B₂(167)| = 27 = n_c³ = dim J₃(𝕆)` (the Albert algebra). -/
theorem albert_reachthrough : (27 : Nat) = 3 ^ 3 := by sage

/-- `N_{B₆} − β₀ = 144 − 11 = 133 = dim E₇`. -/
theorem e7_reachthrough : (144 : Nat) - 11 = 133 := by sage

/-- `|Φ(E₈)| + rank E₈ = 240 + 8 = 248 = dim E₈`. -/
theorem e8_reachthrough : (240 : Nat) + 8 = 248 := by sage

/-! ### (D) the Freudenthal ladder on J₃(𝕆) -/

/-- Freudenthal ladder `27 → 56 → 133 → 248`, with `56 = rank(E₈)·b = 8·7`. -/
theorem freudenthal_ladder : (56 : Nat) = 8 * 7 ∧ (27 : Nat) = 3 ^ 3 ∧ 240 + 8 = 248 := by sage

/-! ### (E) McKay binary-polyhedral orders -/

/-- `{|2T|,|2O|,|2I|} = {24,48,120} = {2 Z_A, |Φ(F₄)|, Σ mᵢ(E₈)}`; the E₈ Coxeter-exponent
    sum is `1+7+11+13+17+19+23+29 = 120`. -/
theorem mckay_orders :
    (24 : Nat) = 2 * 12 ∧ (48 : Nat) = 48 ∧ (1+7+11+13+17+19+23+29 : Nat) = 120 := by sage

/-! ### (F) the strong seam carries the Monster prime -/

/-- `72 = dim E₆ − rank E₆ = Z_A·Z_B = α_s⁻²` (E₆-neutral roots), so the Monster strong prime
    `71 = 72 − 1 = (E₆-neutral roots) − 1`. -/
theorem strong_seam_carries_71 :
    (78 - 6 = (72 : Nat)) ∧ (72 = 12 * 6) ∧ (72 - 1 = 71) := by sage

end Framework.Cascade
