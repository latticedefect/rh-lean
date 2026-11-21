# golden_rungs — the golden step as a compression in nats, on the rungs from E₈ to Z2 (2026-11-20)

Tom: "κ = φ⁻ⁿ is a compression of n·log φ nats per step. On the ladder, n rungs of G compress the fold by exactly that much
and stretch the twin by the same", "we should have it here with teh rungs of e8, to z2", "they use the same hamming golay
code from teh petrie of e8", "the petrix is maxness paper", "we have weil psostitivty". The model statements in nats
(`wordCompression`, `mixedCompressionRate_iff`: a rate `Δ` is contraction by `e^{−Δs}`) are in the sibling repository
`new-physics/ym_gap/YMGap/LossContraction.lean` (read only); the versions here are ours.

## `GoldenRungs.lean` (namespace `RH.GoldenRungs`)

Written by an Opus agent to a fixed statement list; built here with
`sh intake/raw/plans_2026-11-20/golden_rungs/build.sh` from the repository root, 10 s (it imports the intake `H4Fold`,
`H4FoldClock` and `E8Block` from `.lake/intake_build_h4fold/` and `.lake/intake_build_ymnewer/`, compiled by those folders'
`test.sh`); no error, no warning, no `sorry`; `GoldenRungs.out`: the sixteen printed theorems on
`[propext, Classical.choice, Quot.sound]`; 40 theorems, 10 definitions.

| statement | what it says |
|---|---|
| `compression`, `compression_inv_pow`, `compression_zpow_neg` | `compression κ = −log κ`; `compression (φ⁻¹ ^ n) = n · log φ` |
| `contract_iff_log`, `le_pow_mul_of_contract`, `compression_of_contract` | for `0 ≤ B ≤ A`: `B ≤ e^{−c} A` iff `B = 0` or `c ≤ log A − log B`; a contraction by `κ` per step is `n · compression κ` nats after `n` steps |
| `unit_rungs`, `rapidity_quantised` | on the sealed golden field: every unit `v` has `log|σp v| = k log φ` and `log|σm v| = −k log φ` for an integer `k`, and `log φ` is the regulator; a unit of size `e^η` on one sheet has `η = k log φ` |
| `ep_mulPhiZ`, `em_mulPhiZ`, `iterate_mulPhiZ`, `compression_iterate_mulPhiZ` | on `Z2 = ℤ[φ]` with the record's step `mulPhiZ`: `n` steps multiply the one reading by `φⁿ` and the other by `ψⁿ`; the norm form flips sign as `(−1)ⁿ`; in nats, `n log φ` each way |
| `clock_pow_fold`, `clockInternal_iterate`, `compression_clock` | on `E₈` through the fold: `foldQ (clockⁿ v) = φⁿ foldQ v` and `‖clockInternalⁿ q‖ = φ⁻ⁿ ‖q‖` (an equality): the physical sheet stretched and the internal sheet compressed by `n log φ` nats |
| `golden_sector_split`, `walk_pow` | for a real matrix `B` and `w` in the kernel of `B² + B − 1`: `−B` obeys the clock's relation on `w`; `w` is the sum of a fold line (`B = φ⁻¹`) and a twin line (`B = −φ`); `n` steps of `B` compress the fold by `n log φ` nats and stretch the twin by the same |
| `golden_lines_23` | at level 23 (the Golay prime) on the frozen certificate `c23`: both lines are nonzero, and the Hecke walk at 2 moves them one rung per step in opposite directions |
| `det_H4fold_rungs`, `eVal_rungs`, `det_H4fold_inv_rungs` | Moxness's fold matrix: `det = 2⁸ φ⁻⁴`, a compression of `4 log φ` nats; four eigenvalues of absolute value 2 and four of `2φ⁻¹`; the inverse stretches by the same four rungs |
| `boost`, `pair_eq_sqrt_mul_exp_boost`, `re_eq_half_of_boost_rung`, `re_eq_half_of_boost_rungs_on_interval` | `boost ρ x = (Re ρ − ½) log x`, the pair `x^β, x^{1−β}` is `√x (e^{boost}, e^{−boost})`; in the strip, a boost that is a whole number of rungs at one scale `1 < x ≤ φ²` forces `Re ρ = ½`; with no strip assumption, the same from an interval of scales |
| `riemannHypothesis_iff_quantised_boost_at`, `riemannHypothesis_of_quantised_boost` | RH iff every zero's boost at one scale in `(1, φ²]` is a whole number of rungs; on the strip that hypothesis says the boost is 0, so it is RH restated |
| **`fold_form_le_seven_halves`** | with no hypothesis: at every level `1 < x ≤ 7/2` and every window, `weilForm x g = ‖A x g‖² − ‖clockInternal (A x g)‖² = φ⁻¹ ‖A x g‖²` (from the sealed `weilForm_nonneg_of_le_seven_halves`) |
| `zeta_ne_zero_of_clock_fold_above`, **`riemannHypothesis_of_clock_fold_above`** | door: the fold identity asked only for levels `x > 7/2` gives `RiemannHypothesis` |

What these do and do not say. The lattice statements are theorems about `ℚ(√5)`, `E₈` and the Brandt module at 23. In
`fold_form_le_seven_halves` the map is `A x g = √(φ · weilForm x g) · 1`: it exists for any nonnegative form, and `φ` only
sets the normalisation, so the identity is Weil positivity on those levels written in the fold's shape. The door's
hypothesis above `7/2` likewise amounts to Weil positivity there. The threshold cannot be raised to 4 with what is sealed:
`widen_core_three` gives `weilForm 3 g ≥ 0` on pole-free windows of level 4, not `weilForm 4`, and not windows with a pole.
The paper's Petrie projection (its Fig. 1) is the inverse of this fold matrix applied to the 600-cell's Petrie basis; that
basis (its eqs. 2, 3) is not in Lean. `kerr_of_rh`'s "rungs" are `RungDefinite D`, a different object.
