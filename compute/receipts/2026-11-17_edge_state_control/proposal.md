# edge_state_control — proposal (registered 2026-11-17, before the registered run; a quick test was run first and is disclosed)

Tom: "Yes, test it", then "Yes, register it" (the localisation argument of
`intake/raw/plans_2026-11-17/real_axis_door/NOTES.md` §5, tested where off-line zeros exist). The run computes the
door's form and its lowest states for functions of one family, two with an Euler product and three without, and asks
whether a negative bottom eigenvalue is carried by a state at the window's edge while a localised state with eigenvalue
tending to 0 persists. It proves nothing.

## The argument (by hand; `real_axis_door/NOTES.md` §5)
If eigenfunctions of the form on windows `[−a_k, a_k]`, `a_k → ∞`, stay exponentially localised at a rate above every
`|Re ρ − ½|` and do not vanish in the limit, their eigenvalues tend to 0: the eigen-equation passes to the whole line,
where its left side is a sum of exponentials `e^{(ρ−½)w}` over the zeros, and a function decaying faster than every one
of them cannot equal such a sum unless every coefficient vanishes. The bottom eigenvalue does not increase with the
window, so a localised sequence of ground states gives a bottom `≥ 0` at every level. Read the other way: a bottom
eigenvalue that turns negative and keeps falling must be carried by states that are not localised. The kernel of the
completed function is a null vector of the form whatever its zeros, so a localised state with eigenvalue near 0 is
expected in every function.

## Objects (fixed before the run)
* The family (`compute/sage/dh_control/common.py`, sha256
  `3deca692515de570b5c4e3b8e8c2a0973da9f589f69de585cbf7341098485ff1`, `coef_B`, `lambda_from_coef`, used unchanged):
  `F_c = ((1 + c)/2) ζ_K + ((1 − c)/2) L(χ₋₄) L(χ₅)`, `K = ℚ(√−5)`; completed with `(√20/2π)^s Γ(s)` (the gamma
  factors of `ζ · L(χ₋₄)`, conductor 20).
  * `zK` (`c = 1`): `ζ_K`, an Euler product, pole at 1.
  * `L2` (`c = −1`): `L(χ₋₄) L(χ₅)`, an Euler product, no pole.
  * `B0.5` (`c = ½`), `B3` (`c = 3`), `B2` (`c = 2`): no Euler product, pole at 1. Stored zero lists to height 100
    for `B0.5` and `B3` (`compute/receipts/2026-10-25_dh_control/zeros_B0.5.json`, sha256 `b151a92d…10dc2`;
    `zeros_B3.json`, sha256 `17551232…59d56`): first off-line zeros `0.834 + 15.407i` and `1.875 + 3.663i`. No zero of
    `B2` is known to this session.
  Davenport–Heilbronn is left out: its first off-line zero is at height 85.7 (`2026-10-25_dh_control`), which needs
  Legendre degree above 220 at the level where it would show; the caches stop at degree 160.
* The form: that of `door_ground_states` on `[−a, a]`, `a = ½ log x`, basis `P_{2i+parity}(w/a)`, both parities,
  70 digits, 360 Gauss–Legendre nodes. `arch = Ar + A1 + (log q − log 4) · Gram` (`Ar` and the pole vector copied from
  `door_ground_states.level_par`; `A1` from `dedekind_gaussian.arch_chi_mats`, which carries `log 4`); `q = 20`.
  `comb = −2 Σ_{2 ≤ n < x} Λ_F(n) n^{−½} ·` (autocorrelation at `log n`), every `n`, `Λ_F` the coefficients of the formal
  `−F′/F`. Pole term `+2 c cᵀ` (even), `−2 s sᵀ` (odd), absent for `L2`.
* Basis: `J = 80` (caches `.lake/breathing/cache80.json`, sha256 `d99f1a17…f6e891`, and `.lake/door/cache_odd80.json`,
  sha256 `d4fb4760…d43a6`); `J = 64` for C4 (`cache64.json` `0dce3173…a50f6`, `cache_odd64.json` `d19e2461…aed6`).
* Ladder: `x ∈ {2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 29, 30, 31, 32, 33, 34, 36, 38, 40, 43, 46,
  49, 52, 56, 60, 65, 70}` (33 levels), every function.
* Per level and parity: the 4 lowest eigenvalues and eigenvectors. For each of the 8 states, on 4001 points
  `u = |w|/a ∈ [0, 1]`: `outer` = the share of `∫ g²` in `u ≥ 0.8`; `moment` = `∫ g² e^{1.2 a u} / ∫ g²` (rate
  `c = 0.6`); `flat` = `(e^{1.2a} − 1)/(1.2a)`, the moment of a constant profile; `signs` = sign changes on `(0, 1)`;
  `edge` = `|g(1)|/max|g|`.
* The bottom state of a level: the lowest eigenvalue over both parities, with its state.
* `x_c` of a function: the least ladder level whose bottom eigenvalue is negative (none if there is none).

## Disclosure
Seen before this registration:
* The quick test `intake/raw/plans_2026-11-17/real_axis_door/scratch/offline_control.py` (data
  `offline_control.jsonl`, sha256 `ae71c879…ce2985`), `J = 64`, the 2 lowest states per parity, profile of the lowest
  only, on `zK` (21 levels, 2 to 70), `B0.5` (26 levels, 2 to 70) and `B3` (15 levels, 1.5 to 60):
  * its gate: at `x = 20` the form on `g = (1 − u²)⁶` against the sum over the stored zeros, relative `6.6·10⁻¹⁴`
    (`B0.5`) and `6.4·10⁻¹⁴` (`B3`);
  * `zK`: bottom `+2.08` (level 2) to `+2.7·10⁻¹¹` (level 70), even, no sign change, `outer` 0.21 (level 10) to
    0.0002 (level 70), `moment` settling at 2.31 (`flat` 4.63 at level 70); odd bottom positive, localising
    (`outer` 0.65 at 16 to 0.022 at 70);
  * `B0.5`: even bottom `+7.4·10⁻⁵` at 28, `−7.6·10⁻⁶` at 29 (`x_c = 29`); at 29 to 36 the even bottom is still a
    localised state (`outer` 0.02 to 0.03, `moment` 2.92) with eigenvalue `−8·10⁻⁶` to `−2·10⁻⁴`; the odd bottom
    (`outer` 0.23, `moment` 4.1) passes zero between 32 and 33; from 40 the bottom is `−0.099`, `−0.37`, `−0.59`,
    `−0.85`, `−1.27` (40, 46, 52, 60, 70) with `outer` 0.32 to 0.47, `moment` 4.9 to 7.1, 6 to 11 sign changes; the
    second even eigenvalue is `+7.5·10⁻⁶`, `+2.3·10⁻⁷`, `+2.6·10⁻⁸`, `−1.7·10⁻¹¹`, `−9.6·10⁻⁶` at 40, 46, 52, 60, 70
    (its profile was not computed);
  * `B3`: bottom negative from level 4 (`−1.19`), `−613` at level 60, `outer` 0.35 to 0.82;
  * `Λ_F(n) < 0` for 0, 8 and 14 values of `n ≤ 70` (`zK`, `B0.5`, `B3`).
* `2026-10-25_dh_control`: the 16-function cosine span at `N = 46, 185, 463`: `κ(Q) = 2` for `B0.5`, the negative
  direction carried by the pair at 15.407; the zero lists.
* `2026-11-12_door_ground_states`, `2026-11-17_centred_envelope` and the scratch tests of
  `plans_2026-11-16/hawking_page/scratch/`: `ζ` and `ℚ(i)` only; every stored ground state of one sign and localised.
Not seen: anything at `J = 80`; `L2`; `B2`; any profile of a state other than a sector's lowest; the ladder levels 22,
26, 38, 43, 49, 56, 65 for any function; the split of any eigenvalue into line zeros and off-line zeros.
Searched by idea (edge, localised, tight, leak, Agmon, null vector, critical level, off-line control):
`compute/INDEX.md`, `dag/STATE.md`, `LIVE_PROOF.md`, `dag/backlog.tsv`. Found: `2026-10-25_dh_control`; the null-vector
route (`RH.Connections.NullWindow.riemannHypothesis_of_no_null_vector`; its row of `dag/STATE.md` §4 names the missing
link); `plans_2026-11-17/critical_duality/`. Not read: `LIVE_PROOF.md` beyond the hits, `dag/triage/`.

## HYPOTHESIS
* **HB** (baselines): for `zK` and `L2`, at every ladder level the bottom eigenvalue is positive; `outer` of the bottom
  state at level 70 is at most 0.05 and smaller than at level 40.
* **HE** (the negative bottom is an edge state): for each of `B0.5`, `B3`, `B2` that has an `x_c`, at every ladder
  level `x ≥ 1.3 x_c` the bottom eigenvalue is negative and the bottom state has `outer ≥ 0.15` and `moment ≥ flat`;
  the bottom eigenvalue at the top level is below the one at the first level `≥ 1.3 x_c`.
* **HL** (the localised state persists): for `B0.5`, at every ladder level in `[40, 60]` one of the 4 lowest even
  states has `outer ≤ 0.05` and eigenvalue of absolute value at most `10⁻⁵`; that absolute value at level 60 is at
  most `10⁻³` times the one at level 40.

## WHAT WOULD REFUTE IT
* RB: a baseline's bottom eigenvalue is negative at a ladder level.
* RE: for one of the three functions, at a ladder level `x ≥ 1.3 x_c` the bottom state has `outer < 0.05` and
  eigenvalue below `−10⁻³`: a localised state carrying a negative bottom that is not small.
* RL: for `B0.5`, at a ladder level in `[40, 60]` none of the 4 lowest even states has `outer ≤ 0.05`.

## Verdict rule
Positive if HB, HE and HL hold; negative if RB, RE or RL holds; inconclusive otherwise, or if a control fails. A
function among `B0.5`, `B3`, `B2` without an `x_c` on the ladder is reported as not reached and does not enter HE. If
`B2` has no `x_c`, the verdict line says so.
Reported with no verdict: `x_c` and the level at which each parity's lowest eigenvalue turns negative; the parity,
`signs` and `edge` of every bottom state; the 4 lowest eigenvalues of each parity at every level; for `B0.5` and `B3`,
the bottom eigenvalue at levels 20, 28, 36, 46, 60 split into the line zeros' part and each stored off-line pair's part
(zeros to height 100; the remainder against the eigenvalue is printed); the first 12 and the negative `Λ_F(n)`,
`n ≤ 70`, of each function; `HB`'s measures for the odd sector.

## Controls
* C1 (explicit formula): for `B0.5` and `B3` at `x = 20` and `x = 40`, the even form at `J = 80` on `g = (1 − u²)⁶`
  against `Σ 2 ĝ(iγ)²` over the stored line zeros plus `Σ 4 Re ĝ(β − ½ + iγ)²` over the stored off-line pairs, relative
  `10⁻⁹`.
* C2 (coefficients): `Λ_{zK}(pᵏ) = (1 + χ₋₂₀(p)ᵏ) log p` and `0` off prime powers, and
  `Λ_{L2}(pᵏ) = (χ₋₄(p)ᵏ + χ₅(p)ᵏ) log p`, for `n ≤ 80`, to `10⁻²⁵`.
* C3 (the generalised build is the registered one): with `Λ(n)(1 + χ₋₄(n))` on prime powers, `q = 4` and the pole
  term, the 4 lowest eigenvalues of each parity at `J = 64`, `x = 10` and `x = 20`, against rung 2 of
  `compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl` (sha256 `27ab31ff…a065c`), relative `10⁻²⁵`.
* C4 (basis): at `x ∈ {20, 28, 40, 60}`, every function, `J = 64` against `J = 80`: each eigenvalue at `J = 80` is at
  most the one at `J = 64` plus `10⁻³⁰` (the forms are nested); for the baselines' bottom states `outer` agrees to
  0.005. The differences are printed for every state.
* C5 (reproducibility): `x ∈ {12, 30, 46, 70}` of `B0.5` recomputed in reverse order agree to `10⁻⁴⁰`.

## What the run does not show
* The argument is about a limit in the level; the run is a ladder to level 70 on a finite basis. It can refute the
  reading of the argument at these levels; it cannot prove the argument.
* A negative eigenvalue on a finite basis is an upper bound for the true bottom, so the signs of negative bottoms
  stand; the small positive eigenvalues of the baselines are not certified.
* Nothing here is about `ζ`: its stored levels stop at 4, far below any level at which an off-line zero above the
  verified heights would show. Before its `x_c`, `B0.5` matched the baseline on every measure of the quick test.
* The thresholds 0.05, 0.15, `1.3 x_c`, `10⁻³`, `10⁻⁵` were chosen after the quick test; HE on `B0.5` and `B3` is
  therefore a confirmation at a larger basis and on unseen levels, and only `B2`, `L2`, HL's profiles and the split by
  zeros are tests on data not seen.

## NODES
None in the DAG. Context: intake `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_two_points`
(`intake/raw/plans_2026-11-17/real_axis_door/`); sealed `RH.ConnesVS.theorem_6_1`, `RH.Connections.allLevels_iff_rh`.
No statement edited. No generator written; not run.
