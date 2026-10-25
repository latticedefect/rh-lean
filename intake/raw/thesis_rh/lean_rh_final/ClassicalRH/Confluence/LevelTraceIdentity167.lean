/-
# LevelTraceIdentity167 — the level trace identity at the crystal's own instance

The level trace identity, Sage-verified 407/407 on seven primes
(ledger 2026-08-30); Eichler's trace formula for Brandt matrices
(Gross, *Heights*, §1); this file: the crystal instance (167, 2).

The identity, in the ledger's shape:

  `Tr B_p(n) = Σ_{s² ≤ 4n} H_p(4n − s²)`,  `H_p(N) = H(N)·(1 − χ_p(−N))/2`

with `H` the Hurwitz class numbers (`ClassNumberComb.hurwitzH`, the same
literal table the comb runs on) and `χ_p` the Legendre symbol mod `p`. At
`n = 2` there is no edge term (2 is not a perfect square), so the identity
is the bare `s`-sum over `s ∈ {−2, −1, 0, 1, 2}`.

At the crystal, `p = 167` and `n = 2`:

* `Tr B₂(167) = 4 = σ₁` — read off the `BrandtData.B167` literal by kernel
  `decide` (diagonal `(1,0,…,0,2,0,1)`).
* `167` is prime and `167 ≡ 3 mod 4`, `167 ≡ 7 mod 8`: all three discriminants
  `−4, −7, −8` occurring at `n = 2` are INERT, `χ₁₆₇ = −1` at each, so every
  local factor `(1 − χ)/2` equals `1` and the level weights `H_p` are the bare
  class numbers: `H(4) + H(7) + H(8) + H(7) + H(4) = ½ + 1 + 1 + 1 + ½ = 4`.

The three-channel corollary reads the SAME five terms against the divisor
sum `σ₁(2) = 3` that `WardSigmaWeld` welds to the crystal's row sums: the
Kronecker–Hurwitz identity `2σ₁(n) = Σ_s H(4n−s²) + λ(n)` (`ClassNumberComb.kh_two`)
subtracted from the trace identity leaves the character channel alone,

  `Tr B_p(n) − σ₁(n) = −λ(n)/2 − ½·Σ_s H(4n−s²)·χ_p(s²−4n)`,

which at `(167, 2)` is `4 − 3 = 1 = −2/2 − ½·(−4)`. The crystal's excess over
the photon's divisor sum IS the ramification channel.

Statements ledger-fixed 2026-08-30; fillers may not alter them.
Background lane: no root-socket claim.
-/
import ClassicalRH.BrandtData
import ClassicalRH.Confluence.ClassNumberComb
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

namespace ClassicalRH.Confluence.LevelTraceIdentity167

open ArithmeticFunction ClassicalRH.Confluence.ClassNumberComb

/-- `167` is prime — the hypothesis `legendreSym 167` needs. -/
instance fact_prime_167' : Fact (Nat.Prime 167) := ⟨by norm_num⟩

/-! ## §1. The three characters at `n = 2`

`4n = 8`, `s ∈ {−2, −1, 0, 1, 2}`, so `N = 8 − s² ∈ {4, 7, 8}` and the
discriminants tested are `−4, −7, −8`. All three are inert at 167. -/

/-- `χ₁₆₇(−4) = −1` (167 ≡ 3 mod 4, so −1 is a nonresidue and 4 is a square). -/
theorem chi_neg_four : legendreSym 167 (-4) = -1 := by norm_num

/-- `χ₁₆₇(−7) = −1` (reciprocity: `(7|167) = +1` since `(167|7) = (6|7) = −1`
and both are `3 mod 4`; times `(−1|167) = −1`). -/
theorem chi_neg_seven : legendreSym 167 (-7) = -1 := by norm_num

/-- `χ₁₆₇(−8) = −1` (`(2|167) = +1` since 167 ≡ 7 mod 8; times `(−1|167) = −1`). -/
theorem chi_neg_eight : legendreSym 167 (-8) = -1 := by norm_num

/-! ## §2. The level-`p` Hurwitz weights -/

/-- `H_p(N) = H(N)·(1 − χ_p(−N))/2` at `p = 167` — the Eichler trace-formula
weight: the class number of discriminant `−N`, killed when `−N` splits at the
level and doubled-then-halved (i.e. kept whole) when it is inert. -/
def hurwitzH167 (N : ℕ) : ℚ :=
  hurwitzH N * (1 - (legendreSym 167 (-(N : ℤ)) : ℚ)) / 2

/-- At `N = 4`: inert, so `H₁₆₇(4) = H(4) = 1/2`. -/
theorem hurwitzH167_four : hurwitzH167 4 = 1 / 2 := by
  rw [hurwitzH167]; norm_num [hurwitzH, chi_neg_four]

/-- At `N = 7`: inert, so `H₁₆₇(7) = H(7) = 1`. -/
theorem hurwitzH167_seven : hurwitzH167 7 = 1 := by
  rw [hurwitzH167]; norm_num [hurwitzH, chi_neg_seven]

/-- At `N = 8`: inert, so `H₁₆₇(8) = H(8) = 1`. -/
theorem hurwitzH167_eight : hurwitzH167 8 = 1 := by
  rw [hurwitzH167]; norm_num [hurwitzH, chi_neg_eight]

/-! ## §3. The trace of the crystal -/

/-- `Tr B₂(167) = 4 = σ₁`. Read off the literal by kernel `decide`: the
diagonal is `(1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1)` — the three
classes fixed by a degree-2 isogeny, weighted. -/
theorem trace_B167 : ClassicalRH.BrandtData.B167.trace = 4 := by decide

/-! ## §4. The level trace identity at (167, 2)

Both shapes: the five terms written out (matching `ClassNumberComb.kh_two`'s
instance style) and the honest `s`-indexed sum over `s ∈ {−2, −1, 0, 1, 2}`. -/

/-- **The Eichler form at (167, 2)**, term by term:
`Tr B₂(167) = H₁₆₇(4) + H₁₆₇(7) + H₁₆₇(8) + H₁₆₇(7) + H₁₆₇(4)`,
i.e. `4 = ½ + 1 + 1 + 1 + ½`. No edge term: `n = 2` is not a square. -/
theorem trace_eq_level_sum :
    (ClassicalRH.BrandtData.B167.trace : ℚ) =
      hurwitzH167 4 + hurwitzH167 7 + hurwitzH167 8 + hurwitzH167 7
        + hurwitzH167 4 := by
  rw [trace_B167, hurwitzH167_four, hurwitzH167_seven, hurwitzH167_eight]
  norm_num

/-- **The Eichler form at (167, 2)**, `s`-indexed — the exact shape of the
ledger identity `Tr B_p(n) = Σ_{s² ≤ 4n} H_p(4n − s²)` with
`H_p(N) = H(N)(1 − χ_p(−N))/2`, at `n = 2` (`4n = 8`, `s ∈ {−2,…,2}`). -/
theorem trace_eq_level_sum_indexed :
    (ClassicalRH.BrandtData.B167.trace : ℚ) =
      ∑ s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
        hurwitzH (8 - s ^ 2).toNat *
          (1 - (legendreSym 167 (s ^ 2 - 8) : ℚ)) / 2 := by
  have h4 : (4 : ℤ).toNat = 4 := rfl
  have h7 : (7 : ℤ).toNat = 7 := rfl
  have h8 : (8 : ℤ).toNat = 8 := rfl
  rw [trace_B167]
  norm_num [Finset.sum_insert, Finset.mem_insert, hurwitzH, h4, h7, h8]

/-! ## §5. The three-channel corollary

`λ(2) = min 1 2 + min 2 1 = 2` (the min-divisor sum of `ClassNumberComb`'s
Kronecker–Hurwitz instances) and `Σ_s H(8−s²)·χ₁₆₇(s²−8) = −4`. -/

/-- The character channel: `Σ_s H(8 − s²)·χ₁₆₇(s² − 8) = −4` — every
discriminant inert, so this is minus the bare Kronecker–Hurwitz sum. -/
theorem chi_channel :
    ∑ s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
      hurwitzH (8 - s ^ 2).toNat * (legendreSym 167 (s ^ 2 - 8) : ℚ) = -4 := by
  have h4 : (4 : ℤ).toNat = 4 := rfl
  have h7 : (7 : ℤ).toNat = 7 := rfl
  have h8 : (8 : ℤ).toNat = 8 := rfl
  norm_num [Finset.sum_insert, Finset.mem_insert, hurwitzH, h4, h7, h8]

/-- The crystal's excess over the photon's divisor sum: `Tr B₂(167) − σ₁(2) = 1`
(`σ₁(2) = 3`, `WardSigmaWeld.sigma_one_two` / `ClassNumberComb.sigma_one_two`). -/
theorem trace_sub_sigma_one_two :
    ClassicalRH.BrandtData.B167.trace - (ArithmeticFunction.sigma 1 2 : ℤ) = 1 := by
  rw [trace_B167, ClassNumberComb.sigma_one_two]
  norm_num

/-- **The three-channel corollary at (167, 2)**: the excess `1` is paid
entirely out of the ramification channel,
`1 = −λ(2)/2 − ½·Σ_s H(8−s²)·χ₁₆₇(s²−8)` with `λ(2) = min 1 2 + min 2 1 = 2`
and the character sum `= −4`. (Trace identity minus Kronecker–Hurwitz
`kh_two`, halved.) -/
theorem three_channel :
    ((ClassicalRH.BrandtData.B167.trace - (ArithmeticFunction.sigma 1 2 : ℤ) : ℤ) : ℚ) =
      -(((min 1 2 : ℕ) + (min 2 1 : ℕ) : ℕ) : ℚ) / 2
        - (1 / 2) * ∑ s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
            hurwitzH (8 - s ^ 2).toNat * (legendreSym 167 (s ^ 2 - 8) : ℚ) := by
  rw [trace_sub_sigma_one_two, chi_channel]
  norm_num

end ClassicalRH.Confluence.LevelTraceIdentity167
