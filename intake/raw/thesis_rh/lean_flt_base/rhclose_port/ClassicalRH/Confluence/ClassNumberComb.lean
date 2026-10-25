/-
# ClassNumberComb — the comb's class-number coordinates, kernel instances

Receipt 203 (2026-07-10): the comb's von Mangoldt weights at x = 5
reconstruct from Hurwitz class numbers alone — Kronecker–Hurwitz
(2σ₁(n) = Σ_{t²≤4n} H(4n−t²) + λ(n), receipt 118, exact 60/60) composed
with the Dirichlet log-derivative extraction (135a). The geometric
measure is positive at every interior angle; its SINGLE negative weight
is H(0) = −1/12 = ζ(−1), at the spectral edge — the paid mode in
counting coordinates, the same constant as the crystal's mass
(MassZetaWeld).

This module puts the instance layer in the kernel: the Hurwitz literal
table, the KH identity at n = 1..5 against Mathlib's own σ₁ (the
min-divisor sums λ(n) written explicitly per instance), and the
paid-mode weld H(0) = ζ(−1). Statements ledger-fixed 2026-07-10
("continued 11"). Named next brick: the Dirichlet cancellation lemma
composing with CombBridge's Λ ∗ σ₁ = log ∗ id.
Background lane: no root-socket claim.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import ClassicalRH.Confluence.MassZetaWeld

namespace ClassicalRH.Confluence.ClassNumberComb

open ArithmeticFunction

/-- Hurwitz class numbers H(N) for N ≤ 20 (classical table; 0 at
N ≡ 1, 2 mod 4 and at unused values). H(0) = −1/12 is the Eisenstein/
identity contribution — the spectral-edge weight. -/
def hurwitzH : ℕ → ℚ :=
  fun N =>
    if N = 0 then -1/12 else
    if N = 3 then 1/3 else
    if N = 4 then 1/2 else
    if N = 7 then 1 else
    if N = 8 then 1 else
    if N = 11 then 1 else
    if N = 12 then 4/3 else
    if N = 15 then 2 else
    if N = 16 then 3/2 else
    if N = 19 then 1 else
    if N = 20 then 2 else 0

/-- σ₁ instance values from Mathlib's own divisor-sum function. -/
theorem sigma_one_one : ArithmeticFunction.sigma 1 1 = 1 := by
  simp [sigma_one_apply]

theorem sigma_one_two : ArithmeticFunction.sigma 1 2 = 3 := by
  rw [sigma_one_apply]; decide

theorem sigma_one_three : ArithmeticFunction.sigma 1 3 = 4 := by
  rw [sigma_one_apply]; decide

theorem sigma_one_four : ArithmeticFunction.sigma 1 4 = 7 := by
  rw [sigma_one_apply]; decide

theorem sigma_one_five : ArithmeticFunction.sigma 1 5 = 6 := by
  rw [sigma_one_apply]; decide

/-- Kronecker–Hurwitz at n = 1 (t ∈ {−2..2}; λ(1) = min 1 1). -/
theorem kh_one :
    2 * (ArithmeticFunction.sigma 1 1 : ℚ) =
      (hurwitzH 0 + hurwitzH 3 + hurwitzH 4 + hurwitzH 3 + hurwitzH 0)
        + (min 1 1 : ℕ) := by
  rw [sigma_one_one]; norm_num [hurwitzH]

/-- Kronecker–Hurwitz at n = 2 (t ∈ {−2..2}, N = 4,7,8,7,4;
λ(2) = min 1 2 + min 2 1). -/
theorem kh_two :
    2 * (ArithmeticFunction.sigma 1 2 : ℚ) =
      (hurwitzH 4 + hurwitzH 7 + hurwitzH 8 + hurwitzH 7 + hurwitzH 4)
        + ((min 1 2 : ℕ) + (min 2 1 : ℕ)) := by
  rw [sigma_one_two]; norm_num [hurwitzH]

/-- Kronecker–Hurwitz at n = 3 (t ∈ {−3..3}, N = 3,8,11,12,11,8,3;
λ(3) = min 1 3 + min 3 1). -/
theorem kh_three :
    2 * (ArithmeticFunction.sigma 1 3 : ℚ) =
      (hurwitzH 3 + hurwitzH 8 + hurwitzH 11 + hurwitzH 12 + hurwitzH 11
        + hurwitzH 8 + hurwitzH 3) + ((min 1 3 : ℕ) + (min 3 1 : ℕ)) := by
  rw [sigma_one_three]; norm_num [hurwitzH]

/-- Kronecker–Hurwitz at n = 4 (t ∈ {−4..4}, N = 0,7,12,15,16,15,12,7,0;
λ(4) = min 1 4 + min 2 2 + min 4 1) — the perfect-square tooth, where the
spectral-edge weight H(0) = −1/12 enters (twice). -/
theorem kh_four :
    2 * (ArithmeticFunction.sigma 1 4 : ℚ) =
      (hurwitzH 0 + hurwitzH 7 + hurwitzH 12 + hurwitzH 15 + hurwitzH 16
        + hurwitzH 15 + hurwitzH 12 + hurwitzH 7 + hurwitzH 0)
        + ((min 1 4 : ℕ) + (min 2 2 : ℕ) + (min 4 1 : ℕ)) := by
  rw [sigma_one_four]; norm_num [hurwitzH]

/-- Kronecker–Hurwitz at n = 5 (t ∈ {−4..4}, N = 4,11,16,19,20,19,16,11,4;
λ(5) = min 1 5 + min 5 1). -/
theorem kh_five :
    2 * (ArithmeticFunction.sigma 1 5 : ℚ) =
      (hurwitzH 4 + hurwitzH 11 + hurwitzH 16 + hurwitzH 19 + hurwitzH 20
        + hurwitzH 19 + hurwitzH 16 + hurwitzH 11 + hurwitzH 4)
        + ((min 1 5 : ℕ) + (min 5 1 : ℕ)) := by
  rw [sigma_one_five]; norm_num [hurwitzH]

/-- **THE PAID-MODE WELD**: the geometric measure's single negative
weight — H(0) at the spectral edge — IS ζ(−1). The same constant that
builds the crystal's mass (MassZetaWeld) prices the one non-square mode
of the comb's class-number decomposition. -/
theorem H_zero_eq_zeta_neg_one :
    ((hurwitzH 0 : ℚ) : ℂ) = riemannZeta (-1) := by
  rw [MassZetaWeld.zeta_neg_one]
  norm_num [hurwitzH]

end ClassicalRH.Confluence.ClassNumberComb
