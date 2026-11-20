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

`IcosianJoin.lean` (namespace `RH.LevelJoin.Icosian`; Tom: "why are we not using the iscosian and the issaoware towers";
written by an Opus agent, compiled here in 12 s: no error, no warning; `IcosianJoin.out`: `units_profile` on `[propext]`,
the rest on `[propext, Classical.choice, Quot.sound]`; 8 theorems; imports `Definitions.Def_RH_Lattice_IcosianGroup`).

| statement | what it says |
|---|---|
| `burnside_profile`, `burnside_icosian`, `burnside_hurwitz`, `burnside_octahedral` | Burnside with a profile: a group that is `{1}` and three (or four) sets of given sizes, each element of a set fixing a given number of points, has `|G| · (orbits) = |X| + Σ sizes · fixed points`; the profiles `(1, 15, 20, 24)` of order 60, `(1, 3, 8)` of order 12, `(1, 9, 8, 6)` of order 24 |
| `count_sub_mass`, `orbits_sub_mass` | if `60h = (N + 1) + 15f₂ + 20f₃ + 24f₅` with `f_k = 1 + χ_k`: `h − (N + 1)/60 = (1 + χ₄)/4 + (1 + χ₃)/3 + (2/5)(1 + χ₅)`; the same for the number of orbits of an action with the icosian profile on `N + 1` points |
| `neg8`, `powO`, `ordPM`, **`units_profile`** | on the record's own list `GoldenIcosian.units`, by `decide +kernel`: 120 distinct units, `2, 30, 40, 48` of order `1, 2, 3, 5` modulo `±1`, negation a fixed-point-free map of the list keeping the order: modulo `±1` the profile is `1, 15, 20, 24` |
| `level_sum` | for any weight on a finite set of levels with that count: `Σ w (h − (N + 1)/60) = ¼ Σ w(1 + χ₄) + ⅓ Σ w(1 + χ₃) + ⅖ Σ w(1 + χ₅)` |

Here the count is `1 + χ` (the level is not ramified in the algebra), where the Brandt level `p` over `ℚ` has `1 − χ`; `χ₄`,
`χ₃`, `χ₅` say how the level splits in `F(i)`, `F(ω)`, `ℚ(ζ₅)` over `F = ℚ(√5)`, the last the bottom of the 5-power
cyclotomic tower. Not in Lean: the projective line over the residue field and the reduction of the units to it, so the
fixed-point counts `f_k = 1 + χ_k` are hypotheses of `orbits_sub_mass`; they are measured below.

`FamilyJoin.lean` (namespace `RH.LevelJoin.Family`; Tom: "no dirchet L function vanishes >1/2", "no more sealing just
commits please"; written by an Opus agent; built here with `sh intake/raw/plans_2026-11-20/level_join/build.sh` from the
repository root, 28 s: it compiles the other session's `family_door/FamilyDoor.lean` and our `HeckeTwoTrace.lean` to
`.lake/level_join_scratch/` (gitignored) and imports them from there, with the sealed `Vendor.Whole.Nov16.ChiL` and
`ChiNeg3`; no error, no warning; `FamilyJoin.out`: six printed theorems on `[propext, Classical.choice, Quot.sound]`;
31 theorems, 20 definitions).

| statement | what it says |
|---|---|
| `χ4D`, `χ3D`, `χ4D_apply`, `χ3D_apply` | the record's `chiL` and `chiNeg3` as Dirichlet characters mod 4 and 3, nontrivial, equal on naturals to the real coins `chi4R`, `chi3R` |
| `tailsRiesz`, `levelTails`, `powersTails`, `levelTails_eq` | `levelTails x = ¼T₄ + ⅓T₃` (the tails Riesz sums over all `n`) is the Riesz-weighted sum over the prime levels of the Brandt level's dimension minus mass, plus the proper prime powers |
| `levelFluct`, **`Gm_eq_level`** | with weights 3 on `χ₋₄` and 4 on `χ₋₃`: `Gm = (a₀ + 14)·Gz − 24·levelFluct`, `levelFluct = levelTails − (7/12)(x log x − (1 + γ)x) − (ℓ₄/4 + ℓ₃/3)x`, `ℓ_d = Re L′(1, χ_d)/L(1, χ_d)` |
| **`zeroFree_of_level_bound`**, `zeroFree_of_levelSum_bound` | door: for `a₀ ≥ 1` and `σ = ±1`, a one-sided bound `σ((a₀ + 14)Gz − 24·levelFluct) ≤ C x^{½+ε}` gives `RiemannHypothesis` and no zero of `L(χ₋₄)`, `L(χ₋₃)` right of `½` (through the family door's `riemannHypothesis_of_Gm_bound`); the second form has the level sum written out |
| `Gm_eq_trace`, `traceTails_eq`, `zeroFree_of_trace_bound`, `zeroFree_of_traceSum_bound` | the Hecke-2 twin: with weights 1, 2, 1 on `χ₋₈`, `χ₋₇`, `χ₋₄`, `Gm = (a₀ + 8)·Gz − 4·traceFluct`, `traceTails` the Riesz level sum of `tr B₂` plus prime powers; the same door for the three `L`-functions |

No real-axis hypothesis is left: `χ₋₄` and `χ₋₃` from the sealed `LFunction_chiL_ne_zero_of_real`,
`LFunction_chiNeg3_ne_zero_of_real`; `χ₋₈` and `χ₋₇` proved in the file through the sealed
`RH.ChiGen.LFunction_ne_zero_of_real` (partial sums of the coin between 0 and 2). The doors' one open input is the
one-sided comparison between `ζ`'s sum and the Brandt level count. It reaches four Dirichlet `L`-functions, not
`EveryCharacter`.

`Phi4Cert.lean` (namespace `RH.LevelJoin.Phi4Cert`; Tom: "can you test it in lean directly"; written by an Opus agent,
compiled here in 59 s: no error, no warning; 14 printed theorems on `[propext, Classical.choice, Quot.sound]`; 377
theorems, almost all per-level kernel checks; generator `scratch/phi4cert_gen.py`). The Brandt side of the φ⁴ lower form on
the 58 certificates, exactly.

| statement | what it says |
|---|---|
| `gold_mulVec_eq_zero`, `noGolden_of_inv` | a real eigenvector of `B` at a root of `T² + T − 1` is killed by `B² + B − 1`; if `(B² + B − 1)·N = d·1` with `d ≠ 0` there is none |
| `noGolden_q` (51 levels) | at every certificate level except the seven below, `B₂` has no eigenvalue `φ⁻¹` or `−φ`: the golden sector is `{0}` (integer inverse certificates, largest `d = 3201605` at level 269) |
| `goldenSectorSpan_of_cert`, `finrank_goldenSector`, `goldenSector_q` | at `q = 23, 67, 107, 167, 191, 199` the kernel of `B² + B − 1` has dimension 2 and at `251` dimension 4, with integer basis vectors (kernel vectors by `decide +kernel`, the dimension bounded above by a left-inverse certificate) |
| `trace_symm_sq`, `qeTwo_eq` | `tr(S²) = tr(B²)` for the mass-symmetrised `S`; with `Z = a·S/√2`, `e = 3a/√2`: `Tr Z² − e² = (a²/2)(tr(B²) − 9)` |
| `qeTwo_nonneg_q` (58), `qeTwo_13`, `qeTwo_19` | the Hecke-2 part of `QE` is `≥ 0` at every certificate level, `0` exactly at 13 and 19, positive at the other 56 |

## The φ⁴ lower bound, measured (quick test, `scratch/phi4_lower.py`, `.out`, `.extra.out`, `.json`, `.md`; not a receipt)

Tom: "sum the phi^4 witness over the levels", "try it phi to deal solve brandt latch as the lower bound", "we ran the born
witness but not the phi^4", "does it change with D?", "or it cycles". Same place as last night's latch tests
(`plans_2026-11-19/heat_step/scratch/born_deficit.*`, `born_floor_sage.*`; `plans_2026-11-20/latch_battery/`): `ζ`'s deficit
`D_ζ = 8W(v) − W(T₂v)` on the battery's windows (its values reproduced: `13503, 5386, 2540, 1181, 386.6, 216.9, 81.77,
27.22` at `x = 2 … 17`; zero side equal to prime side), Brandt modules at the 427 prime levels `11 … 3001`, the trace formula
(216 of 216 `Tr B(m)B(n)` against Sage) for sums to `10⁷`; `T_m = B(m)/√m`, which makes the photon relation `hZ` hold.
**Verdict: negative.** The φ⁴ forms are not a lower bound of `D_ζ` with any one constant, at one level or summed over the
levels.

- One level, the eight windows: `(¾QE + 2G)/D_ζ = 0, 0, 0, 0, 0.44–0.48, 0.011, 0.77–0.88, 0.045–0.055` at
  `x = 2, 2.5, 3, 4, 5, 7, 11, 17`, the same at levels 101 to 2003. The four zeros are windows that do not reach `log 2`
  (`c_m` takes the window's own value at `log m`). `QE` alone exceeds `D_ζ` at `x = 11` (1.03–1.17). `G = 0` at the five
  battery levels (no golden sector); at golden levels it is nonnegative and small. Beside the Born witness of last night
  (difference version, exact angles: `0.034, 0.35, 3.0, 11` at level 101 to `0.87, 8.8, 74, 244` at 2003 on `x = 2, 3, 5,
  11`), the φ⁴ form does not grow with the level.
- On spaces of `N` localized pole-free windows at level `y` (the deciding test), the least `c` with `¾QE + 2G ≤ c·D_ζ`, level
  101: `y = 5`: `0.90, 4.3, 3.9, 11.1` at `N = 4, 8, 16, 32`; `y = 11`: `4.1, 9.1, 7.3, 27.4`; `y = 17`: `50.9, 20.1, 19.3,
  10.9`. At scale 1 the form exceeds `D_ζ` on windows of the span, and the constant is not stable as the space grows.
  `phi4Witness` itself goes negative on the full space (`−0.034` at 2003, `−0.447` at 101). Every difference version
  `8F(v) − F(T₂v)` is negative on six of the eight windows.
- Summed over the levels (Riesz weight and equal weights, `X` to `10⁷`): the normalised sum of `QE` converges to the fixed
  mass form, ratios `0.573, 0.0141, 1.00, 0.0587` on `x = 5 … 17` (limit `0.61, 0.015, 1.06, 0.061`), still 0 for `x ≤ 4`: the
  shape does not flatten. The mass-subtracted sum (the coins' part) is `≤ 0` on these windows.
- Control: a planted pair `½ ± 0.4 + 11.5i` makes the zero side negative (`−33.5` on the battery window `x = 17`, `−98.8` on
  its worst window) while the candidates stay `≥ 0`: the bound is violated there, so the test can fail. The candidates are
  built from the Brandt data and the window's values at `log m`; they never see `ζ`'s zeros.
- The rung `D` (`D_ζ^{(D)} = rungTemp(D)²·W − W∘T₂ = D_ζ + (rungTemp(D)² − 8)·W`): `W > 0` on every tested space, so the
  constant falls steadily as `D` goes from 2 to 8, equals its value at `4 − D`, and never repeats: it changes with `D`, it
  does not cycle in `D`. Only the smallest space (`y = 5`, `N = 4`) reaches `c ≤ 1` for `D ≤ 4`; nothing is stable in `N` at
  `D = 3` or `D = 4`. At `D = 3` planted pairs inside the strip (`δ = 0.1, 0.2, 0.24`) and outside it (`0.26, 0.3, 0.4`) both
  make `D^{(3)}` negative: nothing changes at `δ = ¼`.
- Cycling: along the window level `y` the constant is jagged and rising (`0.04` at `y = 4.2`, `153` at `y = 40`) with no
  period near `log 2`, `2 log 2` or `log 3`; the battery's alternation is the bump's value at `log 2`. Along the height it
  does cycle: for windows moved to centre frequency `τ₀`, the ratio peaks at `τ₀ ≈ 18, 23, 28, 32, 36`, period
  `π/log 2 ≈ 4.53`, where `sin²(τ log 2)` in `D_ζ` vanishes: the cycle is the deficit's, not the witness's.

So `LatchClose`'s open input `hlow` is not met by `phi4Lower` at scale 1 on this evidence; the door stands as wiring.

## The `√x` scale (quick tests `scratch/sqrt_scale.py`, `scratch/sqrt_memory.py`, `.out`; not receipts)

Tom: "what does alopoe's say it shoul dbe", "sqrt(x)", "we have the memory flips as well and counting the signs". What the
outside tree asks (`plans_2026-11-20/alpo_remark/scratch/sign_side.md`, from their Lean as text): an upper bound at the
`√x` scale, `Gm x ≤ x^{1/2 + (eD + eL + 7)ε}` on windows `[Y, Y^{3/2}]`, from `ASK ≤ MAIN + error`, `ASK` the tails count
(`2 log p · (a/p^i − w)⁺` over the windings of the inert primes that land outside `Φ`). The φ⁴ form has no `x` in it; the
objects of ours at that scale are the Riesz level sums of `FamilyJoin.lean`. Measured to `10⁷` (49 points, `x ≥ 10⁴`, exact
main terms, `L′/L(1, χ)` from PARI), each over `√x`:

| quantity | min | max | sign changes |
|---|---|---|---|
| `Gz` | −0.018 | 0.030 | 24 |
| `levelFluct` (dimension minus mass, all windings) | −0.027 | 0.037 | |
| `traceFluct` (`tr B₂`, all windings) | −0.19 | 0.26 | |
| `Gm(3, 4) = 15·Gz − 24·levelFluct` | −0.63 | 0.79 | |
| `Gm(1, 2, 1) = 9·Gz − 4·traceFluct` | −0.98 | 0.72 | |
| `ζ` on the prime letters only (first windings) | 2.11 | 2.36 | 0 |
| a coin on the prime letters only (`χ₋₄`; `χ₋₃`) | 1.86; 1.84 | 2.07; 2.03 | 0 |
| tails of `χ₋₄` on the prime letters only | 0.085 | 0.45 | 0 |
| heads of `χ₋₄` on the prime letters only | 4.06 | 4.30 | 0 |
| the Brandt level count `¼ tails₋₄ + ⅓ tails₋₃` on the prime letters only | 0.05 | 0.28 | 0 |

So on this range the family sums of `FamilyJoin`'s doors stay within `±√x`, which is what the outside tree's bound asks and
what the Riemann hypothesis for these coins predicts; it is a measurement to `10⁷`, not a bound. The memory
(`LettersCharacters.coin_memory`: a coin's second winding is always heads) puts a definite `+2√x` on every sum over the prime
letters only, `ζ`'s and each coin's (`C x − Q(x)`, the proper prime powers' part: `2.11 … 2.33` for `ζ`). It doubles in the
heads (`≈ 4√x`), which is what the icosian and Hurwitz levels count, and cancels in the tails, which is what the Brandt levels
over `ℚ` count: there only the third windings are left, a positive term of size `x^{1/3}` (`0.45` down to `0.085` in `√x`
units), which the oscillation overtakes at larger `x`. `Gz` itself changes sign 24 times on the range; the prime-letter sums
do not change sign at all.

`FirstRung.lean` (namespace `RH.LatchClose.FirstRung`; Tom chose it as the Lean test; written by an Opus agent; built here
with `sh intake/raw/plans_2026-11-20/level_join/scratch/firstrung_build.sh` from the repository root, 19 s, which compiles
`LatchClose.lean` to `.lake/level_join_scratch/` and imports it; no error, no warning; `FirstRung.out`: eight printed theorems
on `[propext, Classical.choice, Quot.sound]`; 28 theorems and lemmas). The first rung of the one-prime bound at `q = 2`,
with no hypothesis.

| statement | what it says |
|---|---|
| `eq_zero_of_le_four`, `zetaDeficit_two_eq_zero_of_le_four` | for `y ≤ 4` the side conditions at `q = 2` (`v` and `T₂v` windows of level `y`) force `v = 0`, so the deficit is 0 |
| `zetaDeficit_two_eq` | for `4 < y < 5`: `zetaDeficit 2 y v = (8/π) ∫₀^∞ v̂(τ)² sin²(τ log 2) k(τ) dτ + 2 log 2 · ∫v²` (the pole terms vanish, `v` meets no prime power, `T₂v` meets only 4) |
| **`zetaDeficit_two_ge`** | for `4 < y < 5`: `½ ∫v² ≤ zetaDeficit 2 y v` (the prime power 4 pays `2 log 2 ∫v²`, the archimedean term costs at most `0.741 ∫v²` since the half-width is at most `1/8`) |
| `zetaDeficit_two_nonneg_of_lt_five`, **`ramanujanAt_two_of_lt_five`** | `RamanujanAt 2` restricted to levels below 5: `W(T₂v) ≤ 8 W(v)` for every pole-free window of level `1 < y < 5` whose Hecke image is a window of that level |
| `cCoef_eq_zero_first_rung`, `Zmat_eq_zero_first_rung`, `phi4Lower_eq_zero_first_rung`, `phi4Lower_le_zetaDeficit_first_rung` | there the φ⁴ form is identically 0 (the window does not reach `log 2`; this part holds for `y < 16`), so `LatchClose`'s inequality `hlow` holds below level 5 |

Sealed kernel bounds used: `archKernel_ge_zero_val` (`k > −5.39`), `kappaq_le` (at 5 and 13/2), `archKernel_mono`,
`integrableOn_sq_arch`, `poleMoment_heckeW`, `cosTransform_heckeW`. Sanity check `scratch/firstrung_check.gp`, `.out`: on
pole-free polynomial windows at `y = 4.19 … 4.79` the deficit is `14.8, 12.0, 10.5, 9.5` times `∫v²`, far above the proved
`½`. What stops the rung at 5: at `y ≥ 5` the prime 5 enters `T₂v`'s comb through an autocorrelation at lag `log(5/4)`, whose
sign is not fixed; the proof also uses `3y < 16`.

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
- `icosian_levels.py`, `.out` (Sage, 123 s): 69 levels of the icosian ring, the 62 primes of `ℤ[φ]` of norm `≤ 300` (both
  primes over every split `l`, the inert `2, 3, 7, 13, 17`, and `√5`) and the seven inert levels above. Four counts agree at
  all 69: the orbits of the units on the projective line of the residue field, Burnside from the measured fixed points, the
  right ideal classes of the Eichler order (by neighbours, mass `(N + 1)/60` exact; at `97 … 257` the class numbers of
  `icosian_latch.out`), and the formula. Each element of order `k` fixes `1 + χ_k` points at every level, the primes over
  2, 3, 5 included. `h − (N + 1)/60` is `7/6` at the inert levels, `11/12` at `(2)`, `5/6` at `(3)`, `9/10` at `(√5)`, and
  from `0` to `59/30` at split levels.
- `towers.py`, `.out` (Sage): the Hurwitz order over `ℚ`, 61 odd `p < 300`: orbits of `A₄` on `P¹(F_p)` = Burnside =
  `(1/12)[(p + 1) + 3(1 + χ₋₄) + 8(1 + χ₋₃)]` = `BrandtModule(2, p).dimension()` at all 61. The octahedral order over
  `ℚ(√2)`, 61 primes of norm `≤ 300`: agrees at 60, **fails at `(√2)`** (measured 1, formula `3/4`: the three elements of
  the Klein subgroup fix all three points of `P¹(F₂)`, not `1 + χ`; with their true count the sum is 1); no independent
  class count there. The Hecke powers over `ℚ`: `tr B_p(2^k)`, `k = 1 … 8`, at `p = 11, 23, 37, 59, 101` against the trace
  formula, 40 of 40; in each of ten fields the class number of the order of conductor `2^j` is
  `h(d₀)·2^{j−1}(2 − χ(2))/u`, doubling at each step from `j = 2`, 90 of 90: the stack in the Hecke powers is the tower of
  ring class fields.
- The same join in the Riesz weight, with the coins and letters, and the fluctuation of the level-summed cusp traces to
  `10⁷`, is another session's `plans_2026-11-20/latch_levels/`.

## Open

The join is an identity; it carries no inequality. A sign for `LevelExcess` would have to bound the level comb of
`dim − mass` (a sum over the levels `p ≤ x`, each weighted by the window's `A_g(log p)` of either sign) by the two CM forms.
The pencils are nonnegative forms at one level at a time; nothing here yet sums them over the levels with the window's
weights.
