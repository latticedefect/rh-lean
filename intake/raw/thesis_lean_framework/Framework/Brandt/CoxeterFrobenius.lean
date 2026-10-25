import Framework.Bedrock.Constants
import LeanSage

/-!
# `CoxeterFrobenius` — E₁₉₇ Frobenius traces at the E₈ Coxeter primes

## What this file certifies

Two of the "six theorems" of old-thesis Chapter 5 §5.3 that connect the electron
curve `E₁₉₇ = 197a1` (`y² + y = x³ − 5x + 4`) to the E₈ Coxeter structure. The
single computed input is the Frobenius trace `a_p = p + 1 − #E₁₉₇(𝔽_p)` at the first
ten primes — verified against the actual curve in
`experiments/sage/ch05_brandt/11_coxeter_pair_products_sym2.sage`:

  `a_p = [-2, 0, 0, -3, 4, -2, -8, -3, -3, 7]` at `p = [2,3,5,7,11,13,17,19,23,29]`.

Everything below is the framework-integer combinatorics *of those traces*. (Thm 2
Euler mass/mixing split, Thm 3 FCC uniqueness, Thm 4 level selection are already in
Chapter 5 §5.4.5; Thm 6, the Monster relation, is in Chapter 13 §13.1.4.)

### Thm 5 — Sym² at the Coxeter primes

The symmetric-square Frobenius eigenvalue `a_p² − p` at the first ten primes is a
framework constant for every prime (10/10):

  `[2, -3, -5, 2, 5, -9, 47, -10, -14, 20]`
   = `{σ₁^(b), -n_c, -S, σ₁^(b), S, -n_c², L₈, -2S, -dim G₂, NB₂}`.

The standout is `a₁₇² − 17 = 47 = L₈` — the Z-boson backbone factor and a Monster
prime, appearing as the Sym² value at the electron's own Coxeter exponent `m₅ = 17 =
H(197)`.

### Thm 1 — Coxeter pair products

The eight E₈ Coxeter exponents `{1, 7, 11, 13, 17, 19, 23, 29}` pair under the
Coxeter number `h = 30` as `(1,29), (7,23), (11,19), (13,17)`. The product of E₁₉₇
Frobenius traces over each pair — with the unit exponent `1` carrying the
trivial/Eisenstein trace `1` — is

  `[7, 9, -12, 16] = {b, h^∨(F₄), -Z_A, 2^{σ₁}}`.

The three non-trivial products `{9, -12, 16}` have elementary symmetric functions

  `e₁ = 13 = N₊`,  `e₂ = -156 = -#E₁₉₇(𝔽₁₆₇) = -(Z_A · N₊)`,  `e₃ = -1728 = -Z_A³ = -j(ℤ[i])`,

(the i-CM j-invariant), and their pairwise differences are all `b`-multiples:

  `{21, -7, -28} = {n_c, -1, -σ₁} · b`.

## Tier discipline

- The Frobenius traces themselves: **computation-grade** (Sage, against the curve).
- The integer combinatorics below (`decide`): **theorem-grade** *given* the traces.
- The framework-constant readings (`47 = L₈`, `-1728 = -j(ℤ[i])`, etc.):
  **identification-grade** (carried in the prose, Chapter 5 §5.4.5).

## Source pointers

- `thesis/chapters/ch5_predictions.md` §5.3 (Thm 1 Coxeter pair products; Thm 5
  Sym² at Coxeter primes).
- `experiments/sage/ch05_brandt/11_coxeter_pair_products_sym2.sage` (the trace
  computation + all assertions).
- Destination: thesis_final Chapter 5 §5.4.5.

## Cross-references

- `Framework/Brandt/ArithmeticSkeleton.lean` — `sym2_split_scaling` (the Sym² *at the
  three split Coxeter primes* `{5,-10,20}`, a sub-table of the full ten here).
- `Framework/Substrate/LucasFibonacciFramework.lean` — `L₈ = 47`.
-/

namespace Framework.Brandt

/-- The first ten primes (as integers). -/
def coxeterPrimes : List Int := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

/-- E₁₉₇ Frobenius traces `a_p` at the first ten primes (Sage-computed, curve 197a1). -/
def aE197 : List Int := [-2, 0, 0, -3, 4, -2, -8, -3, -3, 7]

/-! ## Thm 5 — Sym² at the Coxeter primes -/

/-- `a_p² − p` at the first ten primes = ten framework constants. -/
theorem sym2_at_coxeter_primes :
    List.zipWith (fun a p => a * a - p) aE197 coxeterPrimes
      = [2, -3, -5, 2, 5, -9, 47, -10, -14, 20] := by decide

/-- The standout Sym² value: `a₁₇² − 17 = 47 = L₈` (Z-boson factor, Monster prime). -/
theorem sym2_at_17_is_L8 : ((-8 : Int) * (-8) - 17) = 47 := by sage

/-! ## Thm 1 — Coxeter pair products -/

/-- The four Coxeter-pair products (pairing under `h = 30`, unit exponent → trace 1):
    `[1·a₂₉, a₇·a₂₃, a₁₁·a₁₉, a₁₃·a₁₇] = [7, 9, -12, 16] = {b, h^∨(F₄), -Z_A, 2^{σ₁}}`. -/
theorem coxeter_pair_products :
    [(1 : Int) * 7, (-3) * (-3), 4 * (-3), (-2) * (-8)] = [7, 9, -12, 16] := by sage

/-- Elementary symmetric functions of `{9, -12, 16}`:
    `e₁ = 13 = N₊`, `e₂ = -156 = -(Z_A·N₊)`, `e₃ = -1728 = -Z_A³`. -/
theorem coxeter_sym_functions :
    (9 + (-12) + 16 = (13 : Int))
      ∧ (9 * (-12) + 9 * 16 + (-12) * 16 = (-156 : Int))
      ∧ (9 * (-12) * 16 = (-1728 : Int)) := by sage

/-- `156 = Z_A · N₊` (the point count `#E₁₉₇(𝔽₁₆₇)`) and `1728 = Z_A³ = j(ℤ[i])`. -/
theorem e2_e3_factor : (156 : Int) = 12 * 13 ∧ (1728 : Int) = 12 ^ 3 := by sage

/-- The pairwise differences of `{9, -12, 16}` are all `b`-multiples:
    `{21, -7, -28} = {n_c, -1, -σ₁} · b = {3, -1, -4} · 7`. -/
theorem coxeter_pair_diffs :
    [(9 : Int) - (-12), 9 - 16, (-12) - 16] = [3 * 7, -1 * 7, -4 * 7] := by sage

/-! ## The Monster triple `{47, 59, 71}` of E₁₉₇ (Chapter 9 §9.3.6, Co-59 anchor)

`196883 = 47·59·71` is the Monster's first irrep (`Brandt/MonsterFirstIrrep.lean`); the
three factors recur as E₁₉₇ Frobenius data, each marking a distinct physical sector. -/

/-- At `p = 59`, `a₅₉ = 0` (supersingular) and `#E₁₉₇(𝔽₅₉) = 60 = |A₅| = S·Z_A` — the
    icosahedral order. `59` is the mass number of Co-59, the unique stable cobalt isotope
    and the sharpest binding-saturation anchor (Chapter 9 §9.3.6). -/
theorem e197_at_59_supersingular : (59 + 1 - 0 : Int) = 60 ∧ (60 : Int) = 5 * 12 := by sage

/-- At `p = 71` (the largest Monster prime), Sym² `= a₇₁² − 71 = 8² − 71 = −7 = −b` —
    closing the framework-constant Sym² pattern on the matter-sector frustration count. -/
theorem e197_sym2_at_71 : ((8 : Int) * 8 - 71) = -7 := by sage

end Framework.Brandt
