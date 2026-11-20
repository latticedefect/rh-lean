# gz_auxiliary — the Stepanov count joined to the `Gz` door (2026-11-20)

Tom: "GzDoor.lean … StepanovM5.lean … can you try", "read what we have and think about the routes".
`GzAuxiliary.lean` (`RH.GzAuxiliary`, imports the sealed `Vendor.Whole.Nov20.GzDoor` and `Vendor.Whole.Nov20.StepanovM5`;
`lake env lean`, no errors; standard axioms; not sealed).

* `GzAux x E`: a nonzero integer `N`, divisible by `p^{mult p}` for the primes of `S`, with `Sz x ≤ Σ mult p · log p` and
  `log |N| ≤ x log x − (1 + γ) x + E`.
* `Gz_le_of_aux`: such an integer gives `Gz x ≤ E` (`sum_mult_log_le_log_abs`).
* **`riemannHypothesis_of_gzAux`**: such integers with `E = C x^{1/2+ε}` at every large `x`, for every `ε`, give
  `RiemannHypothesis` (`riemannHypothesis_of_Gz_bound`, the sign from above).

## The first auxiliary: the factorial (in Lean, same file: `factorialAux`, `Gz_le_factorial`, `Gz_eq_sawtooth`; standard axioms)

`N = ⌊x⌋!`, `S` the primes up to `x`, `mult p = v_p(⌊x⌋!) = Σ_k ⌊x/p^k⌋ ≥ Σ_{p^k ≤ x} (x/p^k − 1)`, so the count holds; and
`log ⌊x⌋! ≤ x log x − x + log x + 1`. So the factorial is an auxiliary with excess `E = γ x + log x + 1`: `Gz x ≤ γ x + log x + 1`.
The door asks `E = C x^{1/2+ε}`: the factorial is too large by `e^{γ x}`. The miss is the sawtooth:
`Gz x = Σ_{n ≤ x} Λ(n){x/n} − ψ(x) + γ x + (log ⌊x⌋! − x log x + x)`, and `Σ Λ(n){x/n} = (1 − γ) x + …`.
What the door needs from a construction: an integer with the factorial's divisibility (up to the `−1` per prime power)
and of size `x! · e^{−γ x + O(x^{1/2+ε})}`.

## Quick test: the CM-point integers as auxiliaries (`scratch/cm_integers.py`, `.out`; not a receipt)

Tom: "test the CM points integers". `N = J(d₁, d₂)² = Res(H_{d₁}, H_{d₂})²`, the product over the pairs of CM points of
`(j(τ₁) − j(τ₂))²`, factored by Gross–Zagier's formula (*On singular moduli*, Thm 1.3). Control: the formula equals Sage's
resultant squared on the five pairs with a control (`(−7, −8)` … `(−47, −59)`), all `True`. Only primes that are tails or
ramified for both coins divide `N` (asserted on every pair). As an auxiliary for the Riesz count over those primes,
`T(X) = Σ_ℓ log ℓ Σ_{ℓ^k ≤ X} (X/ℓ^k − 1)`, with `X_eff` the largest `X` at which `N` dominates the count prime by prime:

| `d₁, d₂` | `√D` | `log N` | `X_eff` | `T(X_eff)` | excess/`X` | factorial on the same primes, excess/`X` | share of `log N` on primes `≤ X_eff` |
|---|---|---|---|---|---|---|---|
| −7, −8 | 7.5 | 18.68 | 21 | 10.62 | 0.384 | 0.201 | 1.000 |
| −23, −31 | 26.7 | 234.63 | 115 | 78.75 | 1.355 | 0.188 | 1.000 |
| −47, −59 | 52.7 | 476.46 | 109 | 76.27 | 3.671 | 0.157 | 0.719 |
| −103, −107 | 105.0 | 665.30 | 157 | 104.99 | 3.569 | 0.217 | 0.571 |
| −1019, −1031 | 1025 | 25891.03 | 911 | 961.54 | 27.365 | 0.160 | 0.576 |
| −10007, −10039 | 10023 | 445151.01 | 5419 | 6405.95 | 80.964 | 0.153 | 0.420 |

The CM integers miss by more than the factorial, and by more as the discriminants grow: their size is the product over
`h(d₁) h(d₂)` pairs, while the count they dominate prime by prime stops at `X_eff ≈ √D/2`, and from `D ≈ 10³` on about half of
`log N` sits on primes above `X_eff`, where the count asks nothing. The factorial's excess per unit on the same primes stays
near `γ/4 ≈ 0.144` (the primes that are tails for both coins have density `¼`).

## Quick test: the rounding an integer cannot avoid (same script)

For `√x < p ≤ x` the count asks the exponent `x/p − 1`; an integer exponent is then at least `⌊x/p⌋`. So every integer that
dominates `Sz x` prime by prime has `log N ≥ Sz x + R(x)`, `R(x) = Σ_{√x < p ≤ x} log p (1 − {x/p})`:

| `x` | `R(x)/x` | `γ` | `(γx − R(x))/√x` |
|---|---|---|---|
| 10⁵ | 0.57375 | 0.57722 | 1.094 |
| 10⁶ | 0.57606 | 0.57722 | 1.157 |
| 10⁷ | 0.57688 | 0.57722 | 1.055 |

`R(x) = γx − (about 1.1)√x` on this range. Reading: an auxiliary whose divisibility dominates the count one prime at a time
carries the excess `γx` up to `O(√x log x)`, whatever its construction; the factorial is already the best of them to that order,
and the door's `C x^{1/2+ε}` is out of reach of any of them. An auxiliary that reaches the door has to dominate `Sz x` only
in total (`GzAux.count` asks only that), with exponents that fall below `x/p − 1` at some primes and rise above it at
others; after the fact any integer in `[e^{Sz x}, e^{Sz x + E}]` does (the logarithms of the primes are independent over ℚ),
so the content of such a construction is a size known without knowing `Sz x`. Not a receipt; not in `LIVE_PROOF.md` §8.

## The multiplicity door (in Lean, same file; `lake env lean`, no errors; standard axioms, checked on a scratch copy `scratch/Mult_test.lean`)

* `GzAuxM x m E`: as `GzAux`, with the count `m · Sz x ≤ Σ mult p · log p` and the size `log |N| ≤ m (x log x − (1 + γ) x) + E`.
* `Gz_le_of_auxM` (`0 < m`): `Gz x ≤ E / m` (the Stepanov count, divided by `m`).
* **`riemannHypothesis_of_gzAuxM`**: if for every `ε > 0` there are `C, X0` with, at every `x ≥ X0`, an `m : ℕ`, `x^{1/2−ε} ≤ m`,
  and a `GzAuxM x m (C x^{1+ε})`, then `RiemannHypothesis` (`Gz x ≤ max C 0 · x^{1/2+2ε}` for `x ≥ max X0 1`, then
  `riemannHypothesis_of_Gz_bound 1` at `ε/2`).
* `GzAux.toM`: a `GzAux x E` is a `GzAuxM x 1 E` (the old door's input is the new door's at `m = 1`).
* `GzAux.pow`: the `m`-th power of a `GzAux x E` is a `GzAuxM x m (m E)`; `factorialAuxM`: `(⌊x⌋!)^m` is a
  `GzAuxM x m (m (γ x + log x + 1))`, so it gives `E / m = γ x + log x + 1` again: the power pays the rounding `m` times.
* `Sz_eq_sum_primes`: `Sz x = Σ_{p ≤ x} log p · s_p`, `s_p = Σ_{n ≤ x, IsPrimePow n, minFac n = p} (x/n − 1)`.
* `exists_aux_rounding_once` (`x ≥ 0`, any `m`): with `mult p = ⌈m s_p⌉₊` and `N = ∏_{p ≤ x} p^{mult p}`,
  `log |N| = Σ mult p log p` and `m · Sz x ≤ Σ mult p log p ≤ m · Sz x + θ(x)`: an integer of multiplicity `m` whose excess over
  `m · Sz x` is `θ(x)` in total, not `m` times the rounding. Its size is stated only through `Sz x`, so it does not feed the door
  by itself: `Sz x` is what the door bounds.

What the door now asks: an integer of multiplicity `m ≥ x^{1/2−ε}` whose divisibility dominates `m · Sz x` and whose size is
`m` times the main term `x log x − (1 + γ) x` plus `O(x^{1+ε})`, the size known without knowing `Sz x`. The rounding of
`exists_aux_rounding_once` (`θ(x) ≈ x`) fits inside the allowed `x^{1+ε}`; the open part is the size bound independent of `Sz x`.
