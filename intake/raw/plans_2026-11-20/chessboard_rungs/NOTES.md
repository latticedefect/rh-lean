# chessboard_rungs — ym_gap's chessboard and doubling rungs against the closing node (2026-11-20)

Tom, after "what do we need to close": "wha tbouat phi^(n) dimesion or a prime/24 or dimension", "look what we did in the
yggap repo", "3,6, 12, 24, 48", "rungs", "also didn't we pull the lfmdb from e8 we know everything we should be able ot
confirm eveyrthing as we have the translation layer".

This file: what was read in the sibling repository `new-physics/ym_gap` (read only, nothing written there), how it maps onto
our closing node, the Lean file here, the LMFDB quick test, and what none of it supplies.

## 1. What ym_gap did (read 2026-11-20)

| file (`ym_gap/YMGap/`) | read | what it proves |
|---|---|---|
| `CubeChessboard.lean` | abstract part in full (l. 44–163), header | the chessboard estimate: walls, folds, a maximum; from the Schwarz inequality across each wall, `z(B)^N ≤ c^{count B}`, so one chamber has `z^48 ≤ c` over the cube's 48 chambers |
| `CubeSchwarz.lean` | header | the Schwarz inequality across the three walls for words of their selected phase, from reflection positivity (their axioms); `corr_chessboard`: `|⟪z, e^{−τH}z⟫|⁴⁸ ≤ |⟪v, e^{−τH}v⟫|`, `v` the 48 copies |
| `CubeCluster.lean`, `CubeGap.lean` | headers | clustering of the copies; a contraction `κ` of the cube-invariant sector gives every word `κ^{1/24}` per step on the square norm; `SelectedCubeGap` (the gap of that one sector) is open |
| `GoldenCubeGap.lean` | in full | in rungs: `φ⁻ⁿ` on the cube-invariant sector is `φ^{−n/48}` on every word; `goldenSelectedCubeGap_iff`: the golden form is the same statement as `SelectedCubeGap`, "the exponent is a unit, not a constraint" |
| `BraidLadder.lean`, `BraidTime.lean` | statements | `braid m = φ^{2m} + φ^{−2m}` (2, 3, 7, 18, 47); `braid_double`: `braid (2m) = braid m ² − 2`; `pair_on_rung_iff`, `pair_rung_double`, `pair_rung_iterate`: a pair on rung `m` at period `N` is on rung `2ᵏm` at period `2ᵏN` |
| `CubeA1gBraid.lean`, `CubeA1gLevels.lean`, `CubeA1gTwistRatio.lean`, `CubeSkeleton.lean` | headers | the open step (the rung of the cube-averaged partition functions) on the ladder; for a positive block the doubling survives as an inequality, `t_{2N} ≥ t_N² − 2`; a carry along the family with the start free; `no_ratio_criterion`: the twisted ratios cannot decide the rung; the route as a skeleton with two open steps |

Not read: the bodies of everything marked "header" or "statements", and the other files of `YMGap/` (355 in all).

## 2. The same shape on our side

| ym_gap | rh-lean |
|---|---|
| one object of 48 copies; a rate on it is that rate over 48 on each word (`golden_diagonalDecay`) | one integer of multiplicity `m`; an excess `E` on it is `E/m` per copy (`RH.GzAuxiliary.exists_aux_rounding_once`: the rounding `θ(x)` is paid once for all `m` copies; `RH.AlpoSkeleton.Gm_le_of_levelAuxM`: `Gm x ≤ E/(m(6o+2))`) |
| the open input: the rate of the cube-invariant sector (`SelectedCubeGap`; S6 of `CubeSkeleton`) | the open input: the size of the `m`-copy object known without knowing the count (`gz_auxiliary/NOTES.md`, last paragraph); `stepanov_on_windows` |
| `goldenSelectedCubeGap_iff`: the rung is a unit, not a constraint | `RH.AlpoSkeleton.windowBound_iff_stepanov`: every multiplicity in the window gives the same node |
| a pair `λ₀ᴺ, λ₁ᴺ` of transfer eigenvalues at time period `N`; doubling the period is `t ↦ t² − 2` | a zero pair `x^β, x^{1−β}` at the scale `x`; squaring the scale is `t ↦ t² − 2` (`pairLadder_sq` here; the boost of `RH.GoldenRungs.boost` doubles) |
| rung 0 (ratio 1) is no gap | rung 0 is the line: `pairLadder β x = 2 ↔ β = ½` (`pairLadder_eq_two_iff` here) |
| reflection positivity across each wall is given (their axioms); the Schwarz inequality follows | across the swap (the functional equation's involution) reflection positivity is Weil positivity, which is the statement to prove; it is proved on levels `≤ 7/2` (sealed `weilForm_nonneg_of_le_seven_halves`); across a coin's wall positivity is only that `Λ(n)(1 ± χ(n)) ≥ 0`, which has no interaction between the two sides |
| the time period `N` | `log x` in units of `log q`: the scale `x = qᴺ` |

The exponent ½ in this language: with `m ≈ √x` copies and a total excess of size `x`, the excess per copy is `x/m = √x`
(`per_copy_sqrt` here). Our record proves the count side of this (the rounding paid once). What neither repository has is the
bound on the one object of all copies.

## 3. `ChessboardRungs.lean` (namespace `RH.ChessboardRungs`)

Written in this session; built with `sh intake/raw/plans_2026-11-20/chessboard_rungs/build.sh` from the repository root (5 s
with Mathlib built): no error, no warning, no `sorry`; `ChessboardRungs.out`: 19 printed theorems on
`[propext, Classical.choice, Quot.sound]` or fewer; 21 theorems. Imports Mathlib only. §1 is ym_gap's abstract proof
(`CubeChessboard.lean`) restated here; the rest is new.

| statement | what it says |
|---|---|
| `Wall`, `count_fold`, `comp`, `chessboard` | the chessboard estimate: Schwarz across each wall of a list whose folds reach one chamber, empty marking `≤ 1`, full marking `≤ c`, give `z(B)^N ≤ c^{count B}` |
| `coinWall`, `foldP_coinWall`, `comp_coinWalls`, `reach_coins` | coins as walls: the chambers are the sign patterns of `k` coins, a wall flips one coin, and the folds reach the all-heads chamber |
| `chessboard_coins`, `chessboard_coins_one` | over `k` coins: `z(B)^(2^k) ≤ c^{count B}`; one chamber: `z^(2^k) ≤ c` |
| `exponent_div_copies`, `exponent_div_coins` | `z^N ≤ c ≤ x^E` gives `z ≤ x^{E/N}`; `k` coins divide the exponent by `2^k`, one coin halves it |
| `pairLadder`, `pairLadder_sq`, `two_le_pairLadder`, `pairLadder_eq_two_iff` | the zero pair's ladder value `x^{2β−1} + x^{1−2β}`: at least 2, equal to 2 iff `β = ½` (for `x > 1`), and `t ↦ t² − 2` under `x ↦ x²` |
| `OnRung`, `pairLadder_of_onRung`, `onRung_zero_iff`, `onRung_double`, `onRung_iterate` | a pair is on rung `m` at `x` when `x^{2β−1} = φ^{2m}`; squaring the scale doubles the rung; rung 0 is the line |
| `rungs` | from rung 3 at `x`: rungs 6, 12, 24, 48 at `x², x⁴, x⁸, x¹⁶` |
| `per_copy_sqrt` | `E ≤ x^{1+ε}` and `m ≥ x^{1/2−ε}` give `E/m ≤ x^{1/2+2ε}` |

No door: the Schwarz inequality across a wall and the bound on the full marking are hypotheses, and nothing in the record
supplies them above the proved levels.

## 4. What the rungs 3, 6, 12, 24, 48 are

- In ym_gap's text: the doubling orbit of a pair (`pair_rung_iterate`: rungs `m, 2m, 4m, …`), and the 48 copies of the cube
  group (24 on the square norm).
- Here, in Lean: `rungs` (a zero pair on rung 3 is on rungs 6, 12, 24, 48 as the scale is squared four times).
- On the Brandt side (a reading, not in either repository's text): `3·2^{k−1}` is the number of points at distance `k` in the
  2-isogeny tree, the degree of the primitive Hecke correspondence at `2^k` and the index of `Γ₀(2^k)`: 3, 6, 12, 24, 48 for
  `k = 1 … 5`. The record's Hecke-2 work is rung 1 (`RH.LevelJoin.HeckeTwo.traceTwo_q`) and rung 2 (`traceSq_q`), on the 58
  certified levels, with Ramanujan at 2 on every one of them (`ram<q>`, `Good`; `brandt_primes/NOTES.md`: largest
  `|λ|/2√2 = 0.9971`, at 251).

## 5. LMFDB quick test: the first two rungs at every prime level up to 10000 (`scratch/lmfdb_rungs.sql`, `.out`; not a receipt)

The translation layer is Brandt module at the prime level `q` = `M₂(Γ₀(q))` (Eichler), with `tr B₂ = 3 + tr a₂` and
`tr B₂² = 9 + tr a₄ + 2 dim S₂`. One query on LMFDB's `mf_newspaces.traces`, all 1,224 prime levels `11 ≤ q ≤ 9973` with
cusp forms:

| check | result |
|---|---|
| rung 1: `tr B₂(q) = ½(1 − χ₋₈) + (1 − χ₋₇) + ½(1 − χ₋₄)` | 0 mismatches in 1,224 levels |
| rung 2: `12 tr B₂² = (q − 1) + 9(1 − χ₋₄) + 24(1 − χ₋₁₅) + 16(1 − χ₋₃) + 12(1 − χ₋₇) + 24n`, `n = dim S₂ + 1` | 0 mismatches in 1,224 levels |

So the two identities kernel-checked on 58 levels (`q ≤ 293`) hold on LMFDB's data up to 9973. The same query, for the
rungs with no formula in the record (traces of `a₈, a₁₆, a₃₂`, degrees 12, 24, 48):

| rung (degree) | range of the trace over the levels (even rungs: less `dim S₂`) | sum over the 1,224 levels | largest ratio to `dim·(k+1)·2^{k/2}` |
|---|---|---|---|
| 1 (3) | `[−3, 1]` | −1202 | 0.707 |
| 2 (6) | `[−6, 3]` | −1807 | 0.333 |
| 3 (12) | `[−15, 9]` | −3498 | 0.265 |
| 4 (24) | `[−30, 21]` | −5249 | 0.217 |
| 5 (48) | `[−56, 42]` | −7648 | 0.285 |

Reading: at every level the trace on each rung stays in a range that does not grow with the level (the lower ends −3 and −15
are `−σ(2)`, `−σ(8)`, the Brandt trace being `≥ 0`). The sum over the levels of rung 1 is `−1224 + 22`: by the identity it is
`−π − ½Σχ₋₈ − Σχ₋₇ − ½Σχ₋₄` over the primes, so the `+22` is the coins' own sum over primes up to 9973.

Where the earlier LMFDB data are: `plans_2026-11-18/brandt_primes/lmfdb/` (genus and `tr T₂` at 57 levels, golden orbits up
to level 10000, traces by Fricke sign), `plans_2026-11-18/d_motion/lmfdb/` (`a_p`, root numbers, first zeros),
`plans_2026-11-18/two_block_n3/scratch/lmfdb_quadratic.json` (lowest zeros and central values of quadratic characters),
`plans_2026-11-17/zero_model/` (the stored zeros of `ζ`).

## 6. What this does and does not give toward closing

- The division by the copies is the same theorem in both repositories, and in both it changes the unit of the open input, not
  its content.
- The Brandt tower has what ym_gap's tower lacks: at each level the gap of the walk at 2 is known (Ramanujan), with one rate
  for every level. What that bounds is a class-number-weighted sum of many coins at one prime level (more coins on each
  rung). Closing needs one coin summed over the primes up to `x`; by the rung-1 identity that sum is the sum over the levels
  of the traces, and its square-root size is the open statement itself.
- A chessboard on our objects needs a Schwarz inequality across a wall. Across the swap it is Weil positivity; a chessboard
  over cells of scales spanning more than level `7/2` asks positivity at the level it spans.
- Not tried: the Eichler–Selberg formula for rungs 3 to 5 in coins (which discriminants `t² − 2^{k+2}` enter, and whether
  the LMFDB traces confirm it); a carry of Weil positivity along the doubling of the level in the manner of ym_gap's
  `rungAt_carry`.

## 7. "thermo is always positive": `THERMAL.md` and `ThermalChessboard.lean` (2026-11-21)

Tom, told that the chessboard needs a Schwarz inequality across a wall and that on our side this is Weil positivity:
"thermo is always positive". The test of that is the standalone file `THERMAL.md` in this folder (written by an Opus agent;
what was searched, which thermal objects are positive and in which sense, the split of the Weil form measured on levels 3
to 48, the chessboard on the thermal form, the doubling carry). `ThermalChessboard.lean` (namespace `RH.ThermalChessboard`)
was built here with `sh intake/raw/plans_2026-11-20/chessboard_rungs/build_thermal.sh`, 19 s: no error, no `sorry`;
`ThermalChessboard.out`: 16 printed theorems on `[propext, Classical.choice, Quot.sound]`; 21 theorems.

| statement | what it says |
|---|---|
| `thermal_hankel_det_neg`, `thermal_not_reflectionPositive` | for every `h > 0` and `a ≠ b`: `thermal h (2a) · thermal h (2b) < thermal h (a+b)²`, so the reflected kernel `K(u+v)` is not positive semidefinite already on two points: the thermal kernel is not reflection positive across a wall |
| `thermal_translation_two_nonneg`, `schwarz_of_gram`, `chessboard_of_gram`, `tpair_schwarz`, `oneCoin_thermal_chessboard` | the translation kernel `K(u−v)` is positive (from the sealed `throat_posDef`), and the chessboard on that positive form returns the Cauchy–Schwarz inequality of the form itself |
| `stability_of_rungs`, **`riemannHypothesis_of_rungs`**, `rung_three` | door: Weil positivity on all windows of the levels `3·2^{k+1}` (6, 12, 24, 48, …) gives `RiemannHypothesis`; the rung 3 is the sealed base |
| `weilForm_double`, `carry_split`, `riemannHypothesis_of_splitCarry` | `weilForm (2x) g = weilForm x g − 2(primeComb (2x) g − primeComb x g)`; a carry from `x` to `2x` from a lower bound `α‖g‖²` at `x` and the new primes at most `β‖g‖²`, `β ≤ α`; the carry on every rung gives RH |

What the write-up found (quick tests, as measured; details and scripts in `THERMAL.md`):
- In the record's sealed `weilForm_eq_ground_state`, `W_x = 2M₀² + E + C_x − (2S_x − k(0))‖g‖²`: the thermal jump energy `E`
  and the primes' jump energy `C_x` are both positive forms, and what is negative is a mass term, `k(0) = −5.372`. That is
  the sense in which the thermal side is always positive.
- The thermal term inside `weilForm` on pole-free windows is not positive: its smallest eigenvalue is `+0.0825` at level 3
  and negative from level 3.30 (`−0.051` at 3.5, `−1.317` at 48).
- Weil positivity holds on every space tested, with a margin `1 − (mass)/(positive part)` of `1.5·10⁻⁴` at level 3,
  `8.4·10⁻¹⁸` at 6, at most `2.9·10⁻⁴⁶` at 12, `2.3·10⁻⁶⁵` at 24, `8.1·10⁻⁸¹` at 48 (from 12 up, upper bounds still falling
  with the basis).
- The carry's hypothesis fails at every rung with the wrong sign: the form of level `x` is already negative on the wider
  windows of level `2x`, so the new primes restore positivity; they do not cost it.
