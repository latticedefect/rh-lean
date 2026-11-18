# zero_model — the form from the zeros (LMFDB) against the form from the primes (intake, 2026-11-17)

Tom: "we have the lmfdb mcp connector can we use that", "it will tell us what we need to know and you can build the model and
then the math will test out in lean", "lets just cut striaght to the heart of RH".

The runs here are quick tests, not receipts. The Lean is `ZeroModel.lean` (section "Lean" below). Log of every step as it
ran: `scratch/log.txt`.

## Data
`scratch/lmfdb_zeta_zeros.json`: the 30 positive zeros of `ζ` stored by LMFDB (`lfunc_lfunctions`, label `1-1-1.1-r0-0-0`,
heights 14.13 to 101.32, about 31 digits; the SQL and the date are in the file). LMFDB's note on the column: not all digits
need be correct.

## The model
Even windows on `[−a, a]`, `a = ½ log x`, in the basis `P_{2i}(u/a)` of `widen_budget` / `golden_ladder`.
* Prime side, exact in the basis: `F = Ar + Σ_{m < x} Pr_m` (`golden_ladder.level_real`, the weights of `ζ`).
* Zero side: on a window of zero pole moment, `F(g) = 2 Σ_{γ > 0} ĝ(γ)²`, one square per zero.

## E1 — the zeros give the form (`scratch/e1.jsonl`; 10 s)
Smooth windows of zero pole moment (two polynomials `(1 − s²)^p`, `s = u/a`, combined to kill the pole moment), levels 3, 4, 6, 10.
Prime-side `F(g)` against `2 Σ_{n ≤ 30} ĝ(γ_n)²` over the 30 LMFDB zeros, plus the smooth remainder above height 102.5.

| level | window | prime side | 30 zeros | relative difference | share of the first zero | first three |
|---|---|---|---|---|---|---|
| 3 | p = 4, 5 | 6.4187314690e-4 | 6.4187314327e-4 | 1.0e-9 | 0.9905 | 0.99974 |
| 3 | p = 6, 7 | 4.9475225109e-4 | 4.9475225108e-4 | 9.0e-13 | 0.9870 | 0.99997 |
| 4 | p = 4, 5 | 2.5675269712e-5 | 2.5675269228e-5 | 2.1e-9 | 0.9925 | 0.99919 |
| 4 | p = 6, 7 | 1.6323353267e-4 | 1.6323353267e-4 | 7.6e-14 | 0.9968 | 0.99999 |
| 6 | p = 4, 5 | 1.0073305708e-5 | 1.0073305646e-5 | 6.3e-11 | 0.9825 | 0.99978 |
| 6 | p = 6, 7 | 8.1103648426 | 8.1103648418 | 5.9e-12 | 0.7475 | 0.99967 |
| 10 | p = 4, 5 | 1.1985146913e-6 | 1.1985146839e-6 | 1.9e-10 | 0.9964 | 0.99951 |
| 10 | p = 6, 7 | 2.8041482010 | 2.8041482009 | 1.1e-12 | 0.9861 | 0.99975 |

The form built from the primes below `x` is, to 9–13 digits, twice the sum of squares of the window's transform at the 30
LMFDB zeros. The residual is the zeros above height 101 (smaller for the smoother window).

## E2 — which level sees which zeros (`scratch/e2.jsonl`, matrices in `scratch/mats/`; 53 s on 8 cores)
`F_pert = F − 2 v(γ_k)v(γ_k)ᵀ − 2 v(γ_{k+1})v(γ_{k+1})ᵀ + 4 Re[v(z)v(z)ᵀ]`, `z = (γ_k + γ_{k+1})/2 + iδ`: the form as it would be if
the zeros `γ_k, γ_{k+1}` had left the line as a quadruple at distance `δ`. Lowest value on windows of zero pole moment at the levels
`2.0, 2.5, …, 14.0`; `J = 48`, `dps = 60`. Unperturbed values reproduce the stored ones (`9.456e-4` at 3, `9.908e-8` at 4, against
`9.4525e-4`, `9.870e-8` at `J = 64`); above level 10 the `J = 48` basis is saturated.

First level (on the 0.5 grid) at which the perturbed form is negative:

| pair moved | midpoint height | δ = 0.05 | δ = 0.2 | δ = 0.45 |
|---|---|---|---|---|
| zeros 1, 2 (14.13, 21.02) | 17.6 | 3.0 | 3.0 | 2.5 |
| zeros 3, 4 (25.01, 30.42) | 27.7 | 4.0 | 3.5 | 3.0 |
| zeros 5, 6 (32.94, 37.59) | 35.3 | 4.5 | 4.0 | 3.5 |
| zeros 8, 9 (43.33, 48.01) | 45.7 | 5.0 | 4.5 | 4.5 |

Once negative it stays negative at every higher level, and its size settles at a value set by `δ` (about `−4·10⁻³`, `−7·10⁻²`,
`−0.4` at `δ = 0.05, 0.2, 0.45` by level 10), the same for the four pairs.

## E3 — the full table (`scratch/e3.jsonl`, every solve in `scratch/e3_solves.jsonl`, matrices in `scratch/mats80/`)
Tom: "oh thats fine do full", "Go, launch it". Same perturbed form as E2. Nine pairs up to height 100, six distances, levels
`2.0, 2.1, …, 10.0`; `J = 80`, `dps = 60`, 4 processes. 81 level matrices (2 min 14 s) and 457 solves (8 min 12 s). The first
negative level is found by bisection on the level grid; all 457 solves are consistent with one sign change per case (positive
below, negative from there on). The memory guard never had to wait (21 GB available throughout, workers at 0.07 GB).

Unperturbed lowest value at `J = 80`: `0.547` (2), `9.451e-4` (3), `9.855e-8` (4), `3.126e-12` (5), `8.18e-17` (6), `1.05e-21` (7),
`1.37e-26` (8), `1.28e-31` (9), `1.41e-36` (10): about five decimal places lost per unit of level.

First level (0.1 grid) at which the perturbed form is negative:

| pair moved | midpoint height | gap | δ = 0.01 | 0.02 | 0.05 | 0.1 | 0.2 | 0.45 |
|---|---|---|---|---|---|---|---|---|
| zeros 1, 2 | 17.58 | 6.89 | 3.3 | 3.1 | 2.9 | 2.8 | 2.6 | 2.4 |
| zeros 3, 4 | 27.72 | 5.41 | 4.0 | 3.8 | 3.6 | 3.4 | 3.2 | 3.0 |
| zeros 5, 6 | 35.26 | 4.65 | 4.5 | 4.4 | 4.1 | 3.9 | 3.7 | 3.5 |
| zeros 8, 9 | 45.67 | 4.68 | 5.3 | 5.2 | 4.9 | 4.7 | 4.5 | 4.3 |
| zeros 11, 12 | 54.71 | 3.48 | 6.0 | 5.8 | 5.6 | 5.3 | 5.1 | 4.8 |
| zeros 15, 16 | 66.10 | 1.97 | 6.9 | 6.7 | 6.4 | 6.2 | 5.9 | 5.6 |
| zeros 20, 21 | 78.24 | 2.19 | 7.9 | 7.7 | 7.4 | 7.2 | 6.9 | 6.5 |
| zeros 25, 26 | 90.65 | 3.68 | 8.9 | 8.7 | 8.4 | 8.2 | 7.8 | 7.4 |
| zeros 29, 30 | 100.07 | 2.49 | 9.6 | 9.4 | 9.0 | 8.7 | 8.4 | 7.3 |

What the table shows, as measured:
* The height reached grows linearly with the level, not with its square. Least-squares lines through the nine pairs:
  `height ≈ 12.9 x − 23.6` (δ = 0.01), `13.0 x − 21.8` (0.02), `13.3 x − 20.0` (0.05), `13.5 x − 18.3` (0.1), `13.9 x − 17.1` (0.2),
  each within 1.1 to 1.9 in height (0.08 to 0.14 of a level, about the grid step). Fits in `x²` and `x log x` miss by 7.5 and 3.5.
  At δ = 0.45 the line is poor (off by 6.9) because of the last pair.
* A factor 10 in the distance (0.01 to 0.1) moves the level by 0.5 at the first pair and 0.7 to 0.9 at the last ones.
* The sign is decided at the scale of the unperturbed margin: at level 9.6 the perturbed value is `−6.9e-36` against an
  unperturbed `1.4e-36` at level 10; the same perturbation is `−4e-31` by level 10.
* The values at level 10 are no longer the same for all pairs (E2 had only pairs up to height 48): for δ = 0.05 they are
  `−4e-3` for the first four pairs, `−7.6e-4` at height 66, `−1.5e-7` at 78, `−5e-15` at 91, `−5e-24` at 100.
* Outlier: zeros 29, 30 at δ = 0.45 turn negative at 7.3, about 0.7 of a level earlier than the pattern (`−6.2e-26` at 7.3,
  `+2.1e-23` at 7.2). Not explained; this is the last pair LMFDB stores.
* Agreement with E2: every E2 entry (J = 48, 0.5 grid) is the first 0.5-grid point at or above the entry here.

Not checked: the basis dependence at the 0.1 grid (the unperturbed value moves in its third digit between `J = 64` and `J = 80`);
`dps` above 60 for the values below `1e-30`; any pair above height 101 (LMFDB stores 30 zeros of `ζ`).

## Reading (mine, not checked in Lean)
* Positivity at level `x` is a statement about a finite stretch of zeros: level 3 already excludes the first pair off the line,
  level 4 the pair at 25–30, level 5 the pair at 43–48 (at `δ = 0.05`). A pair further from the line is seen a little earlier.
* The height the level-`x` form reaches is about `13 x − 20` on the nine pairs of E3 (heights 17 to 100, levels 2.4 to 9.6): to
  exclude an off-line pair at height `T` the form needs level about `(T + 20)/13`. The earlier `1.9 x²` (four pairs, 0.5 grid)
  was wrong. Nine points; a fit, not a law, and nothing is known above height 101.
* The room shrinks by about 4.7 decimal places per unit of level (`9.5e-4` at 3 to `1.4e-36` at 10) while the reach grows by 13
  in height: positivity at level 10 is decided by quantities of size `10⁻³⁶`.
* So the widening step `n → n + 1` is the statement that the zeros in the next stretch of heights are on the line, given the
  earlier ones. The unperturbed margin at a level (`10⁻³, 10⁻⁷, 10⁻¹², …`) is how little room the form has left once it has
  accounted for the zeros it sees.
* This is the zero side of the same statement, not a mechanism: nothing here says why the next stretch of zeros is on the line.

## Lean (`ZeroModel.lean`, Tom: "go to the lean and fix")
Namespace `RH.ZeroModel`, 11 theorems, `lake env lean` exit 0, every theorem within `[propext, Classical.choice, Quot.sound]`
(`ZeroModel.out`, 11 lines). Intake, not sealed.

What the record already had, found before writing (so not repeated): the explicit formula on windows split into its on-line
and off-line parts (`RH.EFBridge.weilForm_eq_onLine_add_offLine`), each zero's payment `A² − B²` (`zeroTransform_re_eq`,
`offLineSum_eq`), the bound `|B_g(ρ)| ≤ sinh(|δ| a) ∫|g|` (`abs_sinhPart_le`), RH ⟺ no off-line part
(`riemannHypothesis_iff_offLine_zero`), all sealed in `Vendor/Whole/Nov05/EFBridge.lean`; an off-line zero gives a window of
some level with negative form, no level stated (`RH.OneSided.exists_photonFree_window_neg_of_offLine`, sealed,
`Vendor/Whole/Nov15/PhotonFreeDoor.lean`); the form does not depend on the level (`weilForm_level`) and `pfLevel_mono`
(frozen); the same formula polarised (`plans_2026-11-17/real_axis_door/ZeroSidePolar.lean`, intake); and the single sign
change of E2 and E3: `RH.Connections.NullWindow.critical_level` (sealed, `Vendor/Nov08/NullWindow.lean`: if RH fails there are
`n ≥ 2` and `y* ∈ [n, n + 1]` with positivity at every level below `y*` and failure above), with `critical_level_closed` (the
critical level included), `critical_level_no_gap` (no spectral gap there: `inf W_n(h)/∫h² = 0`, the exact form of the thin
margins of E3) and `null_vector_critical` (a null vector of the form at that level). So statement (i) of the
earlier list here (a quadruple pays `4 Re ĝ(z)²`) was already the sealed formula, and E1 is that formula under RH.

What the file adds, each on those:
* `coshPart_conj`, `sinhPart_conj`, `coshPart_one_sub`, `sinhPart_one_sub`, `payment_quadruple`: the four zeros `ρ, ρ̄, 1 − ρ,
  1 − ρ̄` pay the same `A² − B²`. This is the factor 4 of the model's perturbed form.
* `weilForm_eq_onLine_of_rh`: under RH, `W_x(g) = Σ_ρ m_ρ ĝ(γ)²` for every window (what E1 checks to 9–13 digits).
* `weilForm_nonneg_of_parts`: a window on which no off-line zero has `B² > A²` has `W_x(g) ≥ 0`.
* `exists_offLine_of_weilForm_neg`: `W_x(g) < 0` names an off-line zero with `A_g(ρ)² < B_g(ρ)²` (what a level "sees" in E2, E3).
* `exists_offLine_cosh_small_of_weilForm_neg`: that zero has `|A_g(ρ)| < sinh(|δ| a) ∫|g|`: a zero at distance `δ` is seen only
  by a window whose cosh part at it is below `sinh(|δ| a) ∫|g|` (the direction of the `δ` columns of E3; no rate).
* `pfLevel_of_parts`: `PFLevel x` from the same condition on the windows of level `x` with zero pole moment.
* **Door** `riemannHypothesis_of_parts`: the condition at every integer level `n ≥ 4` gives Mathlib's `RiemannHypothesis`, on the
  sealed `riemannHypothesis_of_pfLevel_ge_four`. Open input: the condition itself. It holds under RH (no off-line zeros) and
  nothing here proves it otherwise; a restatement of the level ladder on the zero side, not a mechanism.
A first version of the file had `exists_threshold_of_not_rh` (one threshold level `x₀ ≥ 7/2`). It repeated the sealed
`critical_level` in a weaker form (found afterwards, searching "critical level" where the first search had used "threshold") and
was removed.

Not proved, and why: the table of E3, that an off-line quadruple at height `γ` and distance `δ` puts the threshold at or below
an explicit `X(γ, δ)` (measured: about `(γ + 20)/13`). A proof has to exhibit a window of level `X` whose off-line payment
beats the on-line sum over every zero, so it needs explicit constants for sums over all zeros (the record has
`xiZeros_summable_divisor_inv_sq`, summability without a constant) or a window built to vanish at the on-line zeros in reach.
Neither is in the record.

The nearest thing in the record is finite: `BrandtBridge.HankelGap.gap_iff_hankelDiff_nonneg`
(`plans_2026-11-17/ym_gap_newer/HankelGap.lean`, the Yang–Mills twin, standard axioms) proves that nodes with weight are `≤ 1` iff a
Hankel form is non-negative on every window, and builds the negative window by Lagrange interpolation (1 at the offending node, 0
at the others; window length the number of distinct nodes). That is an explicit level for finitely many nodes. Its header names the
matching object on this side, the rectangle form of the explicit formula: `RH.CMStrip.StripLevel.Qlevel_eq_zero_sum` (frozen) writes
a level's window form as a sum over the finitely many zeros in a rectangle. The interpolation argument on that form has not been
tried. It does not transfer to `weilForm` as it stands: a window of a fixed level cannot vanish at infinitely many on-line zeros.
Of the other Yang–Mills Lean: `WeilKernel`, `KreinPencil`, `ReplicaArea`, `TreeFoldDoor` restate positivity (a kernel, a pencil, an
area, a fold) and give no level; `intake/raw/yangmills_ym` (9,564 Lean files) has no file naming `ζ`, RH or the Weil form (by `grep`).

## Not done
* No level above 10, no pair above height 101, no `δ` below 0.01, no grid finer than 0.1.
* The effective criterion (above, "Not proved").
* Not read for this file: `dag/ROUTES.md` (5883 lines; searched by `grep` for the doors named above, not read through),
  `LIVE_PROOF.md` §8, the proofs of `RH.CMStrip.StripLevel`, the Yang–Mills files beyond headers and declaration lists (except
  `HankelGap.lean`), the breathing-ladder receipts, `Vendor/Whole/Nov05/EFBridge.lean` above its line
  10360 (the bridge section was read end to end).
