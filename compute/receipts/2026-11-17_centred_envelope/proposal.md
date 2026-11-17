# centred_envelope — proposal (registered 2026-11-17, before any computation)

Tom: "Yes, register it" (the rerun of `door_ground_states` with the centred transform off the line,
`intake/raw/plans_2026-11-17/door_repairs/NOTES.md` §4). The run measures, on the ground states already stored, the
convergence hypothesis of the repaired ground-state doors with an explicit prefactor: a constant times the factor that
turns the transform on `[0, 1]` into the transform centred at `½`. It proves nothing.

## The doors (read in Lean)
Intake `plans_2026-11-17/door_repairs/GroundStateRepair.lean`: the sealed ground-state doors with `c : ℕ → ℂ → ℂ`,
holomorphic and zero-free on the door's domain, in front of `ftOn01 (g k)`. For even coefficients
`ftOn01 g (w) = e^(−iw/2) · C(w)`, `C` the transform centred at `½`; with `g k` the ground state on `[0, L_k]` rescaled to
`[0, 1]` and `σ_k = L_k = log x_k`, the explicit prefactors `c_k e^(σ_k(s−½)/2)` (half plane) and `c_k e^(iσ_k z/2)`
(whole plane), `c_k` a constant, turn `hconv` into:
* half plane (`GroundLimit.riemannHypothesis_of_weil_ground_states_envelope_cfun`; for `ℚ(i)`
  `QiGround.riemannHypothesis_of_weilK_ground_states_limit_cfun` with `L = E · ξ_K`): `c_k · Tθ_k(s) → E(s) · Ξ(s)`
  locally uniformly on `Re s > ½`, `E` analytic, `E(2) ≠ 0`;
* whole plane (`Wire.riemannHypothesis_of_weil_ground_states_cfun`, `ζ` only): the same with `E` constant, locally
  uniformly on `ℂ`;

where `Tθ(s) = ∫_{−a}^{a} θ(w) e^((s−½)w) dw`, `a = ½ log x`, `θ` the ground state on `[−a, a]`.

**[by hand] Why the prefactor is pinned.** With `c k` free, the half-plane repairs' `hconv` holds under H2, H3 exactly
when RH does: under H2, H3 the transforms have no zeros on `Re s > ½` (Theorem 6.1, as the doors' proofs use it); under
RH `ξ` has none there, so `c k s = ξ(s)/Tθ_k(s)` is holomorphic and zero-free and `c k · Tθ_k = ξ` at every `k`. Those
four doors then ask nothing of the ground states beyond H2, H3. The whole-plane repairs with a free entire zero-free
prefactor ask that the zeros of the rescaled transforms converge, on every disc, to those of `Ξ` with multiplicity
(on a disc, `Tθ_k = P_k e^(h_k)` and `Ξ = Q e^h` with `P_k`, `Q` the zero polynomials; `e^(p_k)` with `p_k` a polynomial
close to `h − h_k` is an admissible prefactor, and `P_k → Q` is the zero convergence; conversely by Hurwitz). The
content of the route is in the pinned form, which is what this run measures; the zero convergence is reported (Part Z).

## Objects (fixed before the run)
* Levels and ground states: the stored rows of `compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl`
  (sha256 `27ab31ff09c767e943df8524cdf93aecac710368b9bb93b522e514af37aa065c`): rung 1 (`ζ`), the 201 levels
  `x = 1.5 … 4`; rung 2 (`ℚ(i)`), the 361 levels `x = 2 … 20`. `θ_x`: the even sector's first eigenvector (64 Legendre
  coefficients `P_{2i}(w/a)`, double precision, as stored), read by `letter_trial_distance.theta_fn` unchanged. Nothing
  about the forms is recomputed.
* `Tθ_x(s)` by 200 Gauss–Legendre nodes on `[−a, a]` at 50 digits (as `letter_envelope_reach`).
* Targets: rung 1 `Ξ = ξ(s) = ½ s(s−1) π^(−s/2) Γ(s/2) ζ(s)` (`RH.Thesis.Xi.xi`); rung 2
  `Ξ = ξ_K(s) = ξ(s) · (4/π)^((s+1)/2) Γ((s+1)/2) L(s, χ₋₄)`. Both satisfy `Ξ(1 − s) = Ξ(s)`; `ζ`, `L` by mpmath at
  50 digits.
* The envelope: `E_x(s) = (Tθ_x(s) / Tθ_x(2)) · (Ξ(2) / Ξ(s))`; so `E_x(2) = 1`, `E_x(1 − s) = E_x(s)`,
  `E_x(s̄) = conj E_x(s)`, and the grid below covers the plane up to these symmetries.
* Grids: `K₁₀ = {σ + iτ : σ ∈ {0.6, 0.75, 1, 1.5, 2, 3}, τ ∈ {0, 0.5, …, 10}}` (126 points: below the height of
  `ζ`'s first zero; on rung 2 it passes the height `6.02` of `L(s, χ₋₄)`'s first zero, off the line); `K₃₀` the same to `τ = 30` (366 points). A point is resolved at level `x` if
  `|Tθ_x(s)| ≥ 10⁻¹² · max_{K₃₀} |Tθ_x|`; unresolved points are left out of every maximum and counted.
* The constant test (rung 1, the whole-plane door): `m(x) = max_{K₁₀} |E_x(s) − 1|`.
* The settling test (both rungs, the half-plane door): over a doubling of the level,
  `q(x) = max_{K₁₀} |E_{2x}(s) − E_x(s)| / max_{K₁₀} |E_{2x}(s)|`, for the levels whose double is stored: rung 1
  `x = 1.5, 1.5125, …, 2` (41), rung 2 `x = 2, 2.05, …, 10` (161).
* Slopes: least squares of `log` of the quantity against `log x` over the stated range.

## Disclosure
Seen before this registration:
* `2026-11-12_door_ground_states`: `μ₁, μ₂` at every level; the transforms on the line only; the stored zeros on
  `(0, 40]` analysed only for the zero nearest `γ₁` (the margin law: `d` falls to about `10⁻⁹` at rung 1 `x = 4`).
* `2026-11-12_breathing_ladder`, `_2` (`intake/raw/plans_2026-11-12/breathing_ladder/NOTES.md`, the envelope reading):
  the photon-free form's ground-state transform over `Ξ` on the line, normalised at `t = 0`: rung 1 at `t = 10`
  1238, 918, 786, 710 at `x = 2.5, 3, 3.5, 4`; rung 2 at `t = 12` `5.4·10⁵`, 43421, 24822, 12135 at `x = 6, 12, 14, 20`;
  "`E_x` is not constant". A different form (no pole term), on the line.
* `2026-11-16_letter_trial_distance`: the trial function's transform against `ξ`, max-normalised on 93 points of the
  half strip, `R(2) = 0.248`, `R(4) = 0.092`; the ground state's `L²` distance to the trial function, about `10⁻³` at
  levels 3 to 4.
* `2026-11-16_letter_envelope_reach`: `ε = F/S − 1`, `F` the ground state's centred transform scaled, `S = ζ(s) M_λ(s)`
  the trial function's whole transform, rung 1, `σ ∈ {0.55, 0.6, 0.75, 0.9}`, heights 0 to 30; at level 4
  `max |ε|` up to heights 5, 10, 14, 20, 30 is `5.8·10⁻⁴`, `4.0·10⁻³`, `8.6·10⁻³`, `1.9·10⁻²`, `5.2·10⁻²`. So on rung 1
  at `σ ≤ 0.9`, `E_x` is `(1 + ε)` times the trial function's envelope `S/ξ` up to normalisation; that second factor
  was measured only max-normalised (`R`).
* `plans_2026-11-17/door_repairs/` (`ScaleNoGo.sigma_tendsto_zero`; NOTES §2): why a constant prefactor fails.
Not seen: `Tθ_x/Ξ` pointwise off the line at any level; any rung-2 transform off the line; any point with `σ > 0.9`;
any comparison between levels off the line; the stored zeros other than the one nearest `γ₁` (rung 1) or `6.02`
(rung 2). Searched by idea (envelope, ground state, centred, half strip, approximant, Hurwitz, `letter_`):
`compute/INDEX.md`, `LIVE_PROOF.md`, `dag/triage/`; read the receipts above and the two NOTES passages named. Not read:
the receipts of `prolate_harmonics`, `sturm_commutator`, `2026-10-30_ground_state` beyond their index rows.

## HYPOTHESIS
* **HS** (the envelope settles: the half-plane door's form): rung 2, `q(10) ≤ q(2.5)/4` and the slope of `log q` over
  `[2.5, 10]` is negative; rung 1, `q(2) < q(1.5)`.
* **HC** (the envelope tends to a constant: the whole-plane door's form): rung 1, `m(4) ≤ m(2)/2` and the slope of
  `log m` over `[2, 4]` is negative.

## WHAT WOULD REFUTE IT
* RS: rung 2, `q(10) ≥ q(2.5)`: no settling over a fourfold range of levels.
* RC: rung 1, `m(4) ≥ m(2)`: the envelope does not move toward a constant.

## Verdict rule (two parts; a failed control makes its part inconclusive)
* Part S: positive if HS holds; negative if RS holds; inconclusive otherwise. Also inconclusive if C3's largest value
  exceeds `q(10)/4`.
* Part C: positive if HC holds; negative if RC holds; inconclusive otherwise.
* Reported with no verdict:
  * `m` and `q` on `K₃₀`, with the unresolved counts; `m` on rung 2 (its target's normalisation is a choice: the
    `ℚ(i)` door's limit is any function vanishing at `ζ`'s zeros);
  * per line `σ`, the maxima in `m` and `q`;
  * `E_x` at `s = 0.75 + 10i`, `0.75 + 20i`, `1 + 20i`, `3` at every level;
  * `E_x` on the line `σ = ½`, `τ ≤ 10`, at rung 1 `x = 2, 3, 4` and rung 2 `x = 5, 10, 20`;
  * **Part Z** (the whole-plane door with a free prefactor): at every level, the stored ground-state zeros on
    `(0, 40]` against the target zeros of `compute/receipts/2026-11-12_breathing_ladder_2/data/zeros.json` (rung 1:
    `ζ`'s six; rung 2: those merged with `L(s, χ₋₄)`'s fourteen): the counts below each midpoint between consecutive
    target zeros, the distance of each matched zero, and the carried height (the largest target zero up to which every
    count agrees).

## Controls
* C1 (the transform): `Tθ_x` by quadrature against the Bessel series `Σ v_i · 2a · i_{2i}((s − ½)a)`
  (`i_n(y) = √(π/(2y)) I_{n+½}(y)`) at `s ∈ {0.75 + 5i, 3, 1.5 + 30i}`, rung 1 `x ∈ {2, 4}`, rung 2 `x ∈ {5, 20}`, to
  relative `10⁻³⁰`.
* C2 (the targets): `ξ(2) = π/6` and `L(1, χ₋₄) = π/4` to `10⁻⁴⁵`; `Ξ(1 − s) = Ξ(s)` on both rungs at
  `s ∈ {0.75 + 10i, 3 + 20i}` to relative `10⁻⁴⁰`.
* C3 (basis size): at rung 1 `x ∈ {2, 3, 4}` and rung 2 `x ∈ {5, 10, 15, 20}`, `E_x` from the 80-function ground states
  of `data/conv.jsonl` (sha256 `93edfc8acc1e7d6f1d3e95a7e8400f5079b006dc00ec5f97121520fb14b2ecd9`) against the
  64-function ones: `max_{K₁₀} |E^80 − E^64| / max_{K₁₀} |E^64| ≤ 10⁻³`.
* C4 (the stored vectors as read): at rung 1 `x ∈ {3, 4}` and rung 2 `x ∈ {10, 20}`, `Tθ_x(½ + it)` changes sign within
  `10⁻⁶` of the stored ground-state zero nearest `γ₁ = 14.1347…` (rung 2: nearest `6.0209…`).
* C5 (reflection): `E_x(1 − s) = E_x(s)` at `s ∈ {0.75 + 10i, 3 + 20i}`, rung 1 `x = 3`, rung 2 `x = 10`, to `10⁻³⁰`.
* C6 (reproducibility): four levels per rung recomputed in reverse order agree to `10⁻⁴⁰`.

## What the run does not show
* It is computed with `ζ` and `L` themselves, on a grid, at levels up to 4 (rung 1) and 20 (rung 2): a trend, not a
  limit. Locally uniform convergence is a statement about every compact set and every level beyond the last.
* `K₁₀` stays at `σ ≥ 0.6` and, on rung 1, below the first zero's height; near the line between zeros the ratio is large where the ground
  state has not yet carried a zero, and the doors' domains are open, so the line itself is reported, not tested.
* Rung 2's limit object is not fixed by its door; HS asks only that the envelope settle.

## NODES
None in the DAG. Context: intake `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope_cfun`,
`RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states_cfun`,
`RH.ConnesVSQuad.QiGround.riemannHypothesis_of_weilK_ground_states_limit_cfun`,
`RH.ConnesVSQuad.ScaleNoGo.sigma_tendsto_zero` (`intake/raw/plans_2026-11-17/door_repairs/`). No statement edited.
