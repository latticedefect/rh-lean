import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.Nat.Fib.Basic

/-!
# `DimensionThreeForced` — 3D is the unique dimension with `K(d)^2 = F_{K(d)}`

## The claim (ch1_part1 §1.3 "The 3D Uniqueness", §8.2; the bedrock "why three dimensions")

The framework's spatial dimensionality is not assumed — it is **forced** by the coincidence of two
independent facts:

  1. **Kissing numbers.** `K(d)` = the maximum number of unit spheres touching a central one in `d`
     dimensions: `K(1)=2, K(2)=6, K(3)=12, K(4)=24` (the low-`d` values; `K(3)=12` is Newton–Hales,
     `K(4)=24` is Musin 2003).
  2. **Square Fibonacci numbers (Ljunggren 1963 / Cohn 1964).** The ONLY Fibonacci numbers that are
     perfect squares are `F_0 = 0`, `F_1 = F_2 = 1`, and `F_{12} = 144`. This is a deep theorem of
     number theory; we take it as the cited input and certify the framework-relevant instances.

The framework's golden-ratio (orbit-a / Fibonacci) arithmetic is self-consistent only when the kissing
number `K(d)` satisfies `K(d)^2 = F_{K(d)}` — i.e. the squared coordination equals the Fibonacci number
indexed by the coordination. This receipt proves that **holds at `d = 3` and FAILS at `d = 2` and `d = 4`**
— the genuine uniqueness statement, comparing each `K(d)^2` to its OWN `F_{K(d)}` (not merely to 144).

This strengthens `FCCFromPythagoras.kissing_square_unique_at_d3`, which only checked `6^2 ≠ 144` and
`24^2 ≠ 144` (the squares differing from `F_12`); the real content is that each square differs from its
own Fibonacci index, which is what makes `d = 3` the unique fixed point.

## Tier discipline

- `Nat.fib n` at concrete `n` and the squares: **theorem-grade** (decidable Nat; `by sage` /
  `by native_decide`).
- The kissing numbers `K(1..4) = {2,6,12,24}`: **theorem-grade** (Newton–Hales `K(3)=12`,
  Musin 2003 `K(4)=24`; cited).
- The Ljunggren–Cohn classification (144 is the only square `F_n > 1`): **cited theorem** (Cohn 1964);
  here we certify the d = 2,3,4 instances by computation, which is all the framework's "3D forced"
  argument requires.
- The reading "therefore physical space is 3-dimensional": **identification** — the framework's claim
  that the orbit-a Fibonacci self-consistency selects the dimension; the arithmetic is forced, the
  physical inference is the framework's interpretation.

Source: ch1_vacuum_part1 §1.3 (the d=3 uniqueness table), §8.2 Corollary 8.2; the January 2026
Navier–Stokes geometric-constraints note §8.2; Sage receipt `experiments/sage/ch13_engagements/
114_banach_cone_workaround_amsel.sage` (the same table, computed). Companion to
`Framework/Substrate/FCCFromPythagoras.lean` (`ZA_squared_is_fib12`) and
`Framework/Substrate/LucasFibonacciFramework.lean` (the local `fib`).
-/

namespace Framework.Substrate

/-- Kissing number in dimension `d`, for `d ∈ {1,2,3,4}` (the low-dimensional values).
    `K(1)=2` (a sphere on a line touches 2), `K(2)=6` (hexagonal), `K(3)=12` (Newton–Hales),
    `K(4)=24` (Musin 2003). Defined only on the relevant range; `0` elsewhere as a placeholder. -/
def kissing : Nat → Nat
  | 1 => 2
  | 2 => 6
  | 3 => 12
  | 4 => 24
  | _ => 0

/-- The 3D fixed point: `K(3)^2 = 12^2 = 144 = F_12 = F_{K(3)}`. The squared kissing number equals
    the Fibonacci number indexed by the kissing number — the framework's orbit-a self-consistency. -/
theorem kissing_sq_eq_fib_at_three :
    (kissing 3) ^ 2 = Nat.fib (kissing 3) := by sage

/-- **`d = 2` FAILS**: `K(2)^2 = 6^2 = 36`, but `F_{K(2)} = F_6 = 8`. `36 ≠ 8`. -/
theorem kissing_sq_ne_fib_at_two :
    (kissing 2) ^ 2 ≠ Nat.fib (kissing 2) := by sage

/-- **`d = 4` FAILS**: `K(4)^2 = 24^2 = 576`, but `F_{K(4)} = F_24 = 46368`. `576 ≠ 46368`. -/
theorem kissing_sq_ne_fib_at_four :
    (kissing 4) ^ 2 ≠ Nat.fib (kissing 4) := by native_decide

/-- **`d = 1` FAILS**: `K(1)^2 = 2^2 = 4`, but `F_{K(1)} = F_2 = 1`. `4 ≠ 1`. -/
theorem kissing_sq_ne_fib_at_one :
    (kissing 1) ^ 2 ≠ Nat.fib (kissing 1) := by sage

/-- **The genuine 3D-uniqueness statement** (strengthening `kissing_square_unique_at_d3`):
    among `d ∈ {1,2,3,4}`, the relation `K(d)^2 = F_{K(d)}` holds at `d = 3` and at NO other —
    each failing dimension's square differs from its OWN Fibonacci index, not merely from 144. -/
theorem dimension_three_is_unique_fixed_point :
    (kissing 3) ^ 2 = Nat.fib (kissing 3) ∧
    (kissing 1) ^ 2 ≠ Nat.fib (kissing 1) ∧
    (kissing 2) ^ 2 ≠ Nat.fib (kissing 2) ∧
    (kissing 4) ^ 2 ≠ Nat.fib (kissing 4) := by native_decide

/-- The explicit witness values, for the record:
    `(K, K^2, F_K)` at `d = 1,2,3,4` = `(2,4,1), (6,36,8), (12,144,144), (24,576,46368)`. -/
theorem dimension_table :
    (kissing 1, (kissing 1)^2, Nat.fib (kissing 1)) = (2, 4, 1) ∧
    (kissing 2, (kissing 2)^2, Nat.fib (kissing 2)) = (6, 36, 8) ∧
    (kissing 3, (kissing 3)^2, Nat.fib (kissing 3)) = (12, 144, 144) ∧
    (kissing 4, (kissing 4)^2, Nat.fib (kissing 4)) = (24, 576, 46368) := by native_decide

end Framework.Substrate
