# kernel_null_overlap — proposal (registered 2026-11-17, before the registered run; two quick tests were run first and are disclosed)

Tom: "take your shot it should be obvious", then "Yes, register it" (the null-vector and overlap tests of
`intake/raw/plans_2026-11-17/real_axis_door/NOTES.md` §7). The run measures the two inputs of the overlap doors that
are not about RH's strength in one case and are in the other: whether the kernel of the completed function is a null
vector of the whole-line form in the normalisation of the Lean definitions and what a cut of it leaves, and whether
the bottom state of a level keeps an overlap with that cut kernel. It proves nothing.

## The doors (read in Lean)
Intake `plans_2026-11-17/real_axis_door/LocalisedLimit.lean` (`RH.Connections.NullWindow`):
* `groundState_pairing`: for a ground state `θ` of level `x` with bottom `m` and a window `h` of a level `y ≤ x`,
  `m ∫ θ h = weilBInf h θ`.
* `riemannHypothesis_of_nearNull_overlap_rate`: ground states `θ_k` at levels tending to infinity, windows `h_k` with
  `NearNull (x k) (ε k) (h k)` (`|weilBInf h θ| ≤ ε` on even unit `L²` functions in the window), and
  `0 < δ_k ≤ |∫ θ_k h_k|` with `ε_k/δ_k → 0`, give Mathlib's `RiemannHypothesis`.
By hand the windows are the kernel of `ξ` cut to the window (`NOTES.md` §7).

## Objects (fixed before the run)
* The Lean form: `weilBInf f h = 2 M₀(f) M₀(h) + (1/π) ∫₀^∞ f̂ ĥ k − Σ_n Λ(n) n^{−½} (C_{f,h} + C_{h,f})(log n)`,
  `M₀(g) = ∫ g e^{−w/2}`, `ĝ(τ) = ∫ g cos(τw)`, `k(τ) = Re ψ(¼ + iτ/2) − log π`, `C_{f,h}(u) = ∫ f(w) h(w + u) dw`.
* The kernel of `ξ`: `Φ(u) = 2 Σ_n (2π²n⁴e^{9|u|/2} − 3πn²e^{5|u|/2}) e^{−πn²e^{2|u|}}`, so `ξ(½ + z) = ∫ Φ e^{zu}`.
* Kernels of the other functions, by inverting the cosine transform on the critical line at 30 digits,
  `Φ_F(u) = (1/π) ∫₀^∞ Ξ_F(τ) cos(τu) dτ`: for `ℚ(i)`, `Ξ = ξ(s) (4/π)^{(s+1)/2} Γ((s+1)/2) L(s, χ₋₄)`; for the family of
  `2026-11-17_edge_state_control`, `Ξ_c = s(s − 1) Λ_c(s)` for `zK`, `B0.5`, `B3`, `B2` and `Λ_c(s)` for `L2`, with
  `Λ_c(s) = (√20/2π)^s Γ(s) F_c(s)` (`compute/sage/dh_control/common.py`, `Lam_B_direct`), `s = ½ + iτ`.
* The cut: `h_X(w) = Φ_F(w) · η((a_X − |w|)/(a_X/2))`, `a_X = ½ log X`, `η(t) = 0` for `t ≤ 0`, `1` for `t ≥ 1`, and
  `e^{−1/t}/(e^{−1/t} + e^{−1/(1−t)})` between: a smooth even function vanishing outside the window of level `X`.
* The overlap of an even state `θ` at level `X`: `cos = |∫ θ h_X| / √(∫ θ² ∫ h_X²)`. For an odd state it is 0.
* The defect of the cut at level `X` on `J` basis functions: `ε_J(X) = ‖G⁻¹ F c‖_G / ‖c‖_G`, `c` the first `J` even
  Legendre coefficients of `h_X` on the window, `G` the Gram matrix and `F` the form's matrix of
  `door_ground_states` at level `X` (rung 1): the largest `|weilBInf h_X θ|` over unit `θ` in the span of the first `J`
  even Legendre functions, for `h_X` of unit norm.
* Data read: the stored ground states of `compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl` (sha256
  `27ab31ff…a065c`; rung 1 `ζ`, 201 levels 1.5 to 4; rung 2 `ℚ(i)`, 361 levels 2 to 20; the even sector's lowest
  state); the states of `.lake/edge/levels.jsonl` (not in git, sha256 `599aa764…2440`; `J = 80`, 165 rows, the 4 lowest
  states of each parity) with `data/summary.jsonl` and `data/analysis.json` of `2026-11-17_edge_state_control` (the
  bottom state, `x_c`, and HL's localised even state of `B0.5`).

## Disclosure
Seen before this registration (float64, `real_axis_door/scratch/`):
* `null_vector_check.py`: `weilBInf Φ h` for `h = (1 − (w/a)²)^p` at `(level, p) = (3, 6), (10, 4), (40, 8)`:
  `−4.3·10⁻¹²`, `−1.1·10⁻¹¹`, `−1.3·10⁻¹¹`, with parts `+0.3756`, `−0.3686`, `+0.0069` at level 3; with `Φ` cut by a
  cubic step on the outer quarter of the window of level 3, 6, 12 against the level-3 window: `−2.4·10⁻⁴`, `+4.3·10⁻⁷`,
  `−3.5·10⁻¹¹`; at the larger windows the cut left nothing above `1.3·10⁻¹¹`.
* `overlap_check.py`: on rung 1 at levels 1.5, 2, 2.5, 3, 3.5, 4 the overlap of the stored ground state with that cut
  kernel is 0.9908, 0.9945, 0.9926, 0.9938, 0.9953, 0.9965; `weilBInf h θ / ∫ θ h` against the stored bottom:
  `0.0921` and `0.0903`, `1.408·10⁻³` and `1.329·10⁻³`, `1.0206·10⁻⁵` and `1.0264·10⁻⁵` at levels 1.5, 2, 2.5; from
  level 3 both are below the float noise.
* `2026-11-17_edge_state_control`: everything in its `RESULTS.md` (bottoms, profiles, `x_c`, the localised state).
Not seen: any overlap on rung 2 or on the family; rung 1 at the other 195 levels; any value at more than float64; the
windows `(2, 3)`, `(5, 10)`, `(100, 6)`; the cut `η`; any `ε_J`; any kernel other than `Φ`.
Searched by idea (null vector, kernel of `ξ`, overlap, orthogonal, quasi-mode, residual): `compute/INDEX.md`,
`dag/STATE.md`, `LIVE_PROOF.md`. Found: `2026-11-16_letter_trial_distance` (the `L²` distance of the ground state to
Connes's trial function `ℰ(h_λ)`, about `10⁻³` at levels 3 to 4: a different comparison function),
`2026-11-12_door_ground_states`. Not read: `LIVE_PROOF.md` beyond the hits; the receipts of `prolate_harmonics`.

## HYPOTHESIS
* **HN** (the kernel is null): at 40 digits, for `(level, p)` in `(2, 3), (3, 6), (5, 10), (10, 4), (40, 8), (100, 6)`,
  `|weilBInf Φ h| ≤ 10⁻²⁵ (|pole| + |arch| + |comb|)`.
* **HD** (the cut's defect falls): on rung 1 at `X = 2, 3, 4, 6, 8, 12, 16, 24`, `ε_80(X)` decreases from `X = 4` on,
  `ε_80(16) ≤ 10⁻⁴` and `ε_80(24) ≤ 10⁻⁷`.
* **HO1** (the stored ground states): rung 1: `cos ≥ 0.98` at every stored level; rung 2: `cos ≥ 0.95` at every stored
  level `≥ 5`.
* **HO2** (the family, `J = 80`): for `zK` and `L2`, the bottom state has `cos ≥ 0.95` at every ladder level `≥ 10`;
  for each of `B0.5`, `B3`, `B2`, the bottom state has `cos ≤ 0.2` at every ladder level `≥ 1.3 x_c`; for `B0.5`, HL's
  localised even state has `cos ≥ 0.95` at every ladder level in `[40, 60]`.

## WHAT WOULD REFUTE IT
* RN: `|weilBInf Φ h| > 10⁻¹⁰ (|pole| + |arch| + |comb|)` for one of the six windows: the kernel of `ξ` is not a null
  vector of the form as the Lean file defines it.
* RD: `ε_80(24) ≥ ε_80(4)`.
* RO: a bottom state of `ζ`, `ℚ(i)` (level `≥ 5`), `zK` or `L2` (level `≥ 10`) with `cos < 0.5`; or a bottom state of
  `B0.5`, `B3` or `B2` at a ladder level `≥ 1.3 x_c` with `cos > 0.5`.

## Verdict rule
Positive if HN, HD, HO1 and HO2 hold; negative if RN, RD or RO holds; inconclusive otherwise, or if a control fails.
A level of HD at which C3 fails is left out of HD and listed; if `X = 16` or `24` is left out, HD is inconclusive.
Reported with no verdict: the three parts of every pairing in HN; `ε_40`, `ε_64`, `ε_80` at every `X` of HD; `cos` at
every level of every function, for the bottom state and for the lowest even state; for the family, `ε_80(X)/|m|`
beside `|∫ θ h_X|/√(∫ h_X²)` for the bottom state at `X = 20, 40, 70` (the pairing identity bounds the second by the
first); the levels at which `cos` is least; `∫ h_X²/∫ Φ_F²` (how much the cut removes).

## Controls
* C1 (the kernels): `∫ Φ e^{−w/2} = ½` and `∫ Φ cos(τw) = ξ(½ + iτ)` at `τ = 0, 5, 14.1347, 30` to `10⁻²⁵`; for each
  inverted kernel, its cosine transform against `Ξ_F` at `τ = 0, 3, 10` to relative `10⁻¹⁰`.
* C2 (the stored form is the Lean form): for `g = (1 − (w/a)²)⁶` at levels 3 and 10, `2 M₀(g)² + (1/π) ∫₀^∞ ĝ² k −
  2 Σ_{n ≤ x} Λ(n) n^{−½} A_g(log n)` by quadrature of the Lean definitions against `cᵀ F c` from the matrices of
  `door_ground_states` (rung 1, `J = 64`), relative `10⁻²⁰`.
* C3 (the cut in the basis): at each `X` of HD, the `L²` norm of `h_X` minus its first 80 Legendre terms is at most
  `10⁻² ε_80(X)` times the norm of `h_X`.
* C4 (basis size): at each `X` of HD, `ε_40 ≤ ε_64 ≤ ε_80` and `ε_80 ≤ 2 ε_64`.
* C5 (reproducibility): HN's six pairings and HO2's overlaps at four levels recomputed in reverse order agree to
  `10⁻³⁰` and `10⁻¹²`.

## What the run does not show
* That nearly null windows with `ε → 0` exist at every level: HD is eight levels of one cut on a finite basis, and
  `ε_J` is a sup over the span of `J` functions, not over all of `L²`.
* Anything about the overlap of `ζ`'s ground states beyond level 4: HO1 is the stored range. Before its `x_c` the
  combination `B0.5` matched the Euler products on every measure of `2026-11-17_edge_state_control`.
* That ground states exist as the Lean file defines them, or that the stored vectors are such ground states: C2 ties
  the stored matrices to the Lean form on one test function at two levels.
* The thresholds 0.98, 0.95, 0.2, 0.5 and those of HD were chosen after the quick tests; on rung 1 at the six levels
  seen, HO1 is a confirmation.

## NODES
None in the DAG. Context: intake `RH.Connections.NullWindow.groundState_pairing`,
`riemannHypothesis_of_nearNull_overlap_rate` (`intake/raw/plans_2026-11-17/real_axis_door/LocalisedLimit.lean`).
No statement edited. No generator written; not run.

## Amendment (2026-11-17, before the generator was written and before any registered quantity was computed)

Tom: "Yes, add and run" (the LMFDB zero lists as an extra control). Three changes; nothing else is altered.

1. **Added control C6 (independent zeros).** `data/lmfdb_zeros.json`: the zeros with `0 < t ≤ 100.5` of `ζ` (29),
   `L(s, χ₋₄)` (51), `L(s, χ₅)` (54), `L(s, χ₋₂₀)` (76) from the LMFDB (`lfunc_lfunctions.positive_zeros`; labels and
   the query are in the file), transcribed by hand.
   * C6a: each of the 210 values `γ` is a zero of its function as this run evaluates it:
     `|L(½ + iγ)| ≤ 10⁻⁸ |L(½ + i(γ + 0.3))|`; the 29 of `ζ` agree with `mpmath.zetazero` to `10⁻²⁵`.
   * C6b: for `zK` (zeros of `ζ` and of `L(χ₋₂₀)`) and `L2` (zeros of `L(χ₋₄)` and of `L(χ₅)`), at levels 20 and 40 and
     `J = 80`, the even form of `2026-11-17_edge_state_control` on `g = (1 − (w/a)²)⁶` against `Σ 2 ĝ(γ)²` over those
     zeros: relative `10⁻⁹`. (The earlier gate had zero lists only for `B0.5` and `B3`.)
   * Reported with no verdict: the bottom eigenvalue of `zK` and `L2` at levels 20, 40, 60 against the sum over these
     zeros for the bottom state, and the remainder.
   A failure of C6 makes the verdict inconclusive, as for the other controls. Not seen at this amendment: any value of
   C6; the LMFDB lists were read only as lists.
2. **The cut is on the outer quarter of the window, not the outer half.** The registered formula
   `η((a_X − |w|)/(a_X/2))` was a slip: the thresholds of HD and HO were set by hand for a cut that begins at
   `0.75 a_X`, as in the quick tests (`Φ(0.75 a_X)/Φ(0)` is about `5·10⁻⁸` at `X = 16` and `10⁻¹¹` at `X = 24`, against
   `3·10⁻³` and `3·10⁻⁴` at `0.5 a_X`). The cut used is `h_X(w) = Φ_F(w) · η((a_X − |w|)/(a_X/4))`, the same `η`. No `ε_J`
   and no overlap with either cut had been computed when this was written.
3. **C2's tolerance is `10⁻¹²`, not `10⁻²⁰`.** C2 ties the stored matrices to the Lean definitions' normalisation; the
   stored matrices come from a 360-node quadrature whose accuracy beyond their own receipts' controls is not known,
   and a normalisation mismatch would show at order 1. No value of C2 had been computed.

## Second amendment (2026-11-17, with the generator's commit, after its smoke test and before the run)

The smoke test (`KNO_SMOKE=1`: one window at 20 digits; `X = 2, 3, 4` on 8, 10, 12 basis functions; kernels at 15
digits; the family at `J = 12`, levels 2 to 8, from `.lake/edge/smoke/`) ran every stage. What it showed, and what it
changes:

1. **Seen in the smoke test, so no longer unseen.** The overlaps on the stored states are cheap and the smoke computed
   them in full: `ζ`, least overlap 0.988426 at level 1.5 over the 201 levels; `ℚ(i)`, least 0.995121 at level 7.55 over
   levels `≥ 5` (kernel at smoke precision). HO1 is therefore a confirmation, not a test. At `J = 12` on levels 2 to 8:
   `zK` least 0.9657, `L2` least 0.9831; `B3` and `B2` bottoms after `1.3 x_c` at most 0.122 and 0.132. The defect at
   `J ≤ 12`: about 0.14, 0.025, 0.0059 at `X = 2, 3, 4`. One window of HN at 20 digits: ratio `1.7·10⁻¹²`. Still unseen:
   HN at 45 digits; every `ε` at `J = 40, 64, 80`; the family at `J = 80`; C2 and C6 at their registered sizes.
2. **C4 is a convergence check, not an ordering.** As registered (`ε_40 ≤ ε_64 ≤ ε_80`) it assumed `ε_J` grows with `J`;
   it does not, because the cut is truncated to its first `J` coefficients and so changes with `J` (smoke: at `X = 3`,
   0.02494, 0.02484, 0.02538). C4 is: `|ε_64 − ε_80| ≤ 0.1 ε_80` and `|ε_40 − ε_80| ≤ 0.5 ε_80` at each `X` of HD.
3. **A fault found and fixed in the generator before its commit.** C6b's sum over the zeros carried a factor `1/a²` that
   does not belong there; with it the smoke gave a relative difference 0.246 (`= 1/a² − 1` at level 6), without it
   `2·10⁻¹⁶`. The registered statement of C6b is unchanged.

