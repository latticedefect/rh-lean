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

`HeckeTwoTrace.lean` (namespace `RH.LevelJoin.HeckeTwo`; Tom: "put the Hecke-2 trace in Lean too", "gzdoor"; written by an
Opus agent to a fixed statement list, compiled here in 17 s: no error, no warning; `HeckeTwoTrace.out`: the 16 printed
theorems on `[propext, Classical.choice, Quot.sound]`; 245 theorems; generator `scratch/gen_hecke_two.py`).

| statement | what it says |
|---|---|
| `chi4Z`, `chi3Z`, `chi8mZ`, `chi7mZ`, `chi15mZ`, `chi4_eq_chi4Z` | the five coins as integer functions of the residue; the record's `chi4` is the cast of `chi4Z` |
| `traceTwo_q` (58) | at each frozen certificate `c_q`, `11 ≤ q ≤ 293`: `2·tr B₂ = (1 − χ₋₈(q)) + 2(1 − χ₋₇(q)) + (1 − χ₋₄(q))`, by `decide +kernel` |
| `traceSq_q` (58) | `12·tr(B₂²) = (q − 1) + 9(1 − χ₋₄) + 24(1 − χ₋₁₅) + 16(1 − χ₋₃) + 12(1 − χ₋₇) + 24n` |
| `pencilTrace_q`, `pencilTrace_nonneg_q` (58 each) | the cusp trace of the pencil `8 − T₂²`: `12·[8(n − 1) − (tr(B₂²) − 9)] = 5(q − 1) + 12 + 9(1 − χ₋₄) + 8(1 − χ₋₃) − 24(1 − χ₋₁₅) − 12(1 − χ₋₇)`, and it is `≥ 0` |
| `levelSum`, `tails`, `levelSum_traceTwo`, `levelSum_of_traces` | for any weight `w` on the levels: `Σ_p w(p)·tr B₂(p) = ½·tails(χ₋₈) + tails(χ₋₇) + ½·tails(χ₋₄)`, `tails(χ) = Σ_p w(p)(1 − χ(p))` |
| `levelSum_cuspTraceTwo` | the cusp trace `tr − 3` summed over the levels: `−Σ w − ½(Σ wχ₋₈ + 2Σ wχ₋₇ + Σ wχ₋₄)` |
| `levelSum_traceTwo_window`, `levelSum_traceTwo_riesz` | the same with the window's weight and with the Riesz weight `log p (x/p − 1)` |
| `dimSubMass_eq_prime`, `levelSum_dimSubMass`, `Sz_eq_levelSum`, `Gz_eq_levels` | in the Riesz weight: `Gz x = (12/7)(Σ_p w·(dim − mass) + ¼ Σ_p w χ₋₄ + ⅓ Σ_p w χ₋₃) + (prime powers) − x log x + (1 + γ)x` |
| **`riemannHypothesis_of_levelRiesz`** | door: a one-sided bound `≤ C x^{½+ε}` on that right side gives `RiemannHypothesis`, through the sealed `RH.GzDoor.riemannHypothesis_of_Gz_bound` |

The traces are checked on the 58 certificates; at other levels `levelSum_of_traces` takes the trace formula as its
hypothesis.

`LevinsonEnergy.lean` (namespace `RH.LevelJoin.Levinson`; Tom: "or levinson energy didn't we have some more recent work
here"; written by an Opus agent, compiled here in 4.5 s: no error, no warning; `LevinsonEnergy.out`: 13 printed theorems on
`[propext, Classical.choice, Quot.sound]`; 20 theorems and lemmas). It joins the sealed reflection route
(`RH.LevinsonReflection`: `toep`, `err`, `innov`, `refl`, `tseq`) to the sealed one-prime door (`RamanujanAt`, `zetaDeficit`).

| statement | what it says |
|---|---|
| `err_one`, `innov_one`, `sub_two_eq_err_mul`, `abs_two_lt_of_posDef` | for any sequence `t`: `err 1 t = t 0 − (t 1)²/t 0`, `innov 1 t = t 2 − (t 1)²/t 0`, `t 0 − t 2 = err 1 t · (1 − refl 1 t)` when `err 1 t ≠ 0`; `toep 3 t` positive definite gives `|t 2| < t 0` |
| `deficit_eq_tseq` | for a bump `v` and any `q`, `t = tseq v (log q)`: `4q·weilS v − weilS (heckeW q v) = 2q (t 0 − t 2)` (the record's Hecke step is `√q` times the translates by `± log q`: lag two at spacing `log q`) |
| `zetaDeficit_eq_pairAt` | on windows: `zetaDeficit q y v = 2q (pairAt v 0 − pairAt v (2 log q))` |
| **`deficit_eq_err_mul`** | the Hecke deficit at `q` is `2q · err 1 t · (1 − refl 1 t)`: Levinson's energy after one step times one minus the second reflection coefficient |
| `deficit_pos_of_spanPos`, `refl_le_one_of_deficit` | positivity on three translates gives a positive deficit; a nonnegative deficit with `err 1 t > 0` gives `refl 1 t ≤ 1` |
| `ThreeTranslatesNonneg q`, `ramanujanAt_of_threeTranslates`, `secondDiff_of_threeTranslates`, `threeTranslates_of_statPos` | the stationary form nonnegative on every combination of three translates at spacing `log q` of every bump gives `RamanujanAt q` and the second-difference door's input at `2 log q`; `StatPos` at every length gives it |
| **`riemannHypothesis_of_threeTranslates`** | door: for a prime `q`, `ThreeTranslatesNonneg q` gives `RiemannHypothesis`, through `riemannHypothesis_of_ramanujanAt` |

Only the combination `(1, 0, −1)` is used: the window bound at `q` is `weilS(u − u(· − 2 log q)) ≥ 0`, and the deficit is `q`
times that. The agent's reading of the other "energy" in the record: `energy_mono` and `mathlibRH_iff_energy` are the photon
energy `R = cᵀA⁻¹c` of the pole vector on a Gram of windows, the same kind of Schur complement as `err` but not `err`. The
unfiled `plans_2026-11-18/levinson_reflection/scratch/PartD1.lean` (continuity of `weilS` along bumps, `weilS_tendsto`) does
not compile as it stands: one error at its line 284, the Lipschitz constant `Λ` shadowing the von Mangoldt `Λ`.

`LatchClose.lean` (namespace `RH.LatchClose`; Tom: "sum the phi^4 witness over the levels and join int latchclose", "this
should close brandtlatch with coin lfipping", "try it phi to deal solve brandt latch as the lower bound"; written by an Opus
agent, compiled here in 5.4 s: no error, no warning; `LatchClose.out`: the printed theorems on
`[propext, Classical.choice, Quot.sound]`; 19 theorems, 4 private lemmas; imports the sealed `BrandtLatch`, `CoinDoor`,
`BornFloor`).

| statement | what it says |
|---|---|
| `Side q y v` | the latch's side conditions: `y > 1`, `v` and `heckeW q v` windows of level `y`, pole moment 0 |
| `ramanujanAt_of_deficit_approx`, `ramanujanAt_of_deficit_lower`, `ramanujanAt_of_deficit_lower_eps` | the latch with a lower bound in place of a limit: if `ζ`'s deficit at `q` is, on every such window, at least a nonnegative number (or within every `ε` of one from above), then `RamanujanAt q` |
| `riemannHypothesis_of_deficit_lower`, `riemannHypothesis_of_deficit_approx`, `coin_pays_of_deficit_lower` | then `RiemannHypothesis` (sealed one-prime door) and the coin pays at every height (sealed `rh_iff_coin_pays`) |
| `BrandtLevel` (the sealed `RH.BornFloor` copy), `cCoef`, `Zmat`, `eCoef`, `specOp`, `sgnR`, `signOp`, `Q5`, `goldenSector`, `goldenProj`, `G`, `QE`, `phi4Witness`, `phi4Lower` | the thesis's φ⁴ sector on our pin, as it wrote it: `Z = Σ_{m ≤ x} Λ(m) m^{−1/2} g(log m) T_m`, `QE = (12/(p − 1))(Tr Z² − e²)`, `G = (12/(p − 1)) Tr((PZP)²)` on the golden sector of `T₂`, `phi4Witness = Q₅ + ¾QE + 2G`, `phi4Lower = ¾QE + 2G` |
| `G_nonneg`, `QE_nonneg`, `phi4Lower_nonneg`, `phi4Witness_sub_Q5` | `G ≥ 0` for `p > 1`; `QE ≥ 0` for `p > 1` when the photon is an eigenvector of `Z` with eigenvalue `e` (`hZ`); so `phi4Lower ≥ 0`, and `phi4Witness − Q₅ = phi4Lower` |
| `phi4LevelSum`, `phi4LevelSum_nonneg`, `primesUpTo`, `rieszWeight`, `rieszWeight_nonneg`, `phi4PrimeSum`, `phi4PrimeSum_nonneg` | `Σ_i w_i · phi4Lower(level i) ≥ 0` for nonnegative weights; the instance over the primes `p ≤ X` with the Riesz weight `log p (X/p − 1) ≥ 0` |
| **`riemannHypothesis_of_phi4_lower`**, `coin_pays_of_phi4_lower`, and the `_single` forms | door: for `q` prime, if on every pole-free window some weighted φ⁴ level sum is at most `ζ`'s deficit at `q` (plus any `ε`), then `RiemannHypothesis`, and the coin pays |
| `pairsWithin_of_deficit_lower`, `pairsWithin_of_phi4_lower`, `zetaDeficit_nonneg_of_pairsWithin` | the close at the zero pairs (Tom: "zeropair"; added here, compiled, 22 theorems now): the lower bound at one prime `q` puts every zero of `ξ` within the bound at every prime, `|p^ρ + p^{1−ρ}|² ≤ 4p` (sealed `rh_iff_pairsWithin`); conversely the zero pairs' bound makes `ζ`'s deficit nonnegative at every prime, so the door asks exactly the zero pairs' bound |

Its inputs, all named: `hw` (weights `≥ 0`), `hp` (`p > 1`), `hZ` (the photon relation for `Z` at every level used; the
`BrandtLevel` structure gives it only for `T₂`, so it needs the photon's eigenvalue `σ₁(m)/√m` under every `T_m`, `m ≤ x`),
and `hlow`, the bound itself. What the door does and does not do: nonnegativity of the level sum is proved, so it survives
any sum over levels with nonnegative weights. But a lower-bound door is exactly as strong as its bound: with the empty
family `hlow` reads `0 ≤ zetaDeficit + ε`, the one-prime bound itself. The content is whether a named, nonzero φ⁴ level sum
is below `ζ`'s deficit, which is what `scratch/phi4_lower.*` measures.

Being written: `IcosianJoin.lean` (the icosian levels, where the count is `1 + χ` over the cyclotomic fields
`F(i)`, `F(ω)`, `ℚ(ζ₅)` of `F = ℚ(√5)`, and the towers) and the test `scratch/phi4_lower.*`.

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
