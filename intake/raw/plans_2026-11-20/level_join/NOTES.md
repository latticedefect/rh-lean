# level_join — a prime's term in the swap combs is the Brandt module at that level (2026-11-20)

Tom: "the goal is to prove it in our framework with a elegant mechanism we have", "we had our convergeance last night",
"build the join in Lean". The alpo.ge map's forced sum of a CM field is our sealed sheet identity
(`RH.Connect.SheetIdentity`, `ℚ(i)`): `weilFormK = 2·weilForm − 2·poleMoment² + flipFormChi + log 4·mass + 2·swapComb`,
`swapComb = Σ_{n ≤ x} Λ(n)(1 − χ₋₄(n)) n^{−1/2} A_g(log n)`. Last night's mechanism lives on the Brandt modules (Ramanujan
pencils at every level, `plans_2026-11-19/heat_step/`, `flt_ramanujan/`). This folder joins the two: the weight of a prime
`p` in the swap combs is read off the module at level `p`.

## The join

For every natural `q` not divisible by 4, so for every prime:

    ssCount q − (q − 1)/12 = (1 − χ₋₄(q))/4 + (1 − χ₋₃(q))/3

The left side is the frozen `RH.FillM8.ssCount` (the number of supersingular classes at level `q`) minus Eichler's mass; on a
certified level it is `n − (Σ mass)/6` of the `BrandtCert` itself (`Good`: `n = ssCount q`, `2 Σ mass = q − 1`). The right
side is the weights at `q` of the swap combs of `ℚ(i)` and `ℚ(√−3)`, the two fields whose units give a class extra
automorphisms (`1 − 1/2` for the class with `ℤ[i]`, `1 − 1/3` for the class with `ℤ[ω]`). It is the case `n = 1` of Eichler's
trace formula for the Brandt matrices: `tr B_p(n) = Σ_O (1 − (O/p)) h(O)/u(O)` over the orders `O ∋` a root of `x² − tx + n`,
plus the mass when `n` is a square; the factor `1 − (O/p)` is the swap weight of the field of `O` at `p`.

So, pairing a window with the levels (`levelComb x g a = Σ_{p ≤ x} a(p) (log p/√p) A_g(log p)`):

    levelComb(dim − mass) = ¼·swapPrimes₄ + ⅓·swapPrimes₃

and through the two sheet identities (`ℚ(i)` sealed; `ℚ(√−3)` the same proof with `χ₋₃`, `log 3`, `weilFormE`), on a pole-free
window:

    (7/6)·weilForm = ¼·weilFormK + ⅓·weilFormE − (7/12)·flip − (¼ log 4 + ⅓ log 3)·mass
                     − 2·levelComb(dim − mass) − (½·swapPowers₄ + ⅔·swapPowers₃)

`PFLevel x` is then `LevelExcess x`: the Gaussian and Eisenstein forms together cover the flip term, the conductors, the level
comb of dimension minus mass, and the proper prime powers. It is the live step in the coordinates of the Brandt levels; it
is equivalent to `PFLevel`, so it moves the open input and does not close it.

## Lean

`LevelJoin.lean` (namespace `RH.LevelJoin`; written by an Opus agent to a fixed statement list, compiled here with
`lake env lean`: no error, no warning; `LevelJoin.out`: `[propext, Classical.choice, Quot.sound]`; 15 theorems, 8 definitions).

| statement | what it says |
|---|---|
| `ssCount_sub_mass`, `ssCount_sub_mass_prime` | for `4 ∤ q`, so for every prime: `ssCount q − (q − 1)/12 = (1 − chi4 q)/4 + (1 − chi3 q)/3` |
| `dim_sub_mass_of_good` | on a certificate with `c.Good q`, `4 ∤ q`: `n − (Σ mass)/6` equals the same right side |
| `swapPrimes4`, `swapPowers4`, `swapComb3`, `swapPrimes3`, `swapPowers3`, `dimSubMass`, `levelComb`, `M` | the swap combs split into primes and proper prime powers, for `χ₋₄` and `χ₋₃`; `levelComb x g a = Σ_{p ≤ x} a(p) (log p/√p) A_g(log p)`; `M g` the window's mass |
| `swapComb_eq_primes_add_powers`, `swapComb3_eq_primes_add_powers` | each swap comb is its primes plus its proper prime powers |
| **`levelComb_dimSubMass`** | `levelComb x g dimSubMass = ¼·swapPrimes4 + ⅓·swapPrimes3` |
| `levelComb_of_certs` | the same for any `a` that is `n − (Σ mass)/6` of a `Good` certificate at each prime `p ≤ x` |
| `primeCombChi3_eq`, `weilFormE_eq_sheets`, `weilFormE_eq_sheets_of_window` | the `ℚ(√−3)` sheet identity: `weilFormE = 2·weilForm − 2·poleMoment² + flipFormChi + log 3·M + 2·swapComb3` |
| `weilForm_eq_level` | on a pole-free window: `(7/6)·weilForm = ¼·weilFormK + ⅓·weilFormE − (7/12)·flipFormChi − (¼ log 4 + ⅓ log 3)·M − 2·levelComb(dimSubMass) − (½·swapPowers4 + ⅔·swapPowers3)` |
| `LevelExcess`, `pfLevel_iff_levelExcess` | `PFLevel x` is the two CM forms covering the flip term, the conductors, the level comb and the prime powers |
| **`riemannHypothesis_of_levelExcess`** | door: `LevelExcess n` at every integer `n ≥ 4` gives `RiemannHypothesis`, through the sealed `riemannHypothesis_of_pfLevel_ge_four` |

`HeckeTwoTrace.lean` (the case `m = 2` and the pencil's trace on the 58 certificates) and `IcosianJoin.lean` (the icosian
levels, where the count is `1 + χ` over the cyclotomic fields `F(i)`, `F(ω)`, `ℚ(ζ₅)` of `F = ℚ(√5)`) are being written.

## Quick tests (`scratch/`, not receipts)

- `count_check.py`, `.out`: the count identity at every prime below 200,000 (17,984 primes), no failure; `p = 2`: `11/12`,
  `p = 3`: `5/6`, `p = 11`: `7/6`. It holds exactly when `4 ∤ q`.
- `trace_check.py`, `.out`: on the frozen certificates `c11 … c293` of `Definitions/Def_RH_Tower_FillM8.lean` (58 prime
  levels; the composite entries 501 and 835 are skipped): `n − (Σ mass)/6` equals the swap weight at every level, and the
  next case of the trace formula holds at every level too: `tr B₂(q) = ½(1 − χ₋₈(q)) + (1 − χ₋₇(q)) + ½(1 − χ₋₄(q))`
  (values 0 to 4; the fields are `ℚ(√−2)`, `ℚ(√−7)`, `ℚ(i)`, from `x² − tx + 2`, `t = 0, ±1, ±2`). `B₂` is the operator of
  the pencils and of the latch at `q = 2`.
- `pencil_check.py`, `.out`: on the same 58 certificates, `12·tr(B₂²) = (q − 1) + 9(1 − χ₋₄) + 24(1 − χ₋₁₅) + 16(1 − χ₋₃) +
  12(1 − χ₋₇) + 24n` (the case `m = 4` with `T₂² = T₄ + 2`), so the trace on the cusp space of the pencil `8 − T₂²`, the form
  the bound of Ramanujan at 2 makes nonnegative, is `(5/12)(q − 1) + 1 + ¾(1 − χ₋₄) + ⅔(1 − χ₋₃) − 2(1 − χ₋₁₅) − (1 − χ₋₇)`:
  no failure; least value 0 (at `q = 13`, where there is no cusp form).
- The icosian levels of `plans_2026-11-20/icosian_latch/` (`l = 47 … 257`, `h = 38 … 1102`): `h − (l² + 1)/60 = 7/6` at all
  seven, by hand from its `.out`.
- The same join in the Riesz weight, with the coins and letters, and the fluctuation of the level-summed cusp traces to
  `10⁷`, is another session's `plans_2026-11-20/latch_levels/`.

## Open

The join is an identity; it carries no inequality. A sign for `LevelExcess` would have to bound the level comb of
`dim − mass` (a sum over the levels `p ≤ x`, each weighted by the window's `A_g(log p)` of either sign) by the two CM forms.
The pencils are nonnegative forms at one level at a time; nothing here yet sums them over the levels with the window's
weights.
