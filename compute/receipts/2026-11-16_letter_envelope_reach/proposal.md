# letter_envelope_reach — proposal (registered 2026-11-16, before any computation)

Tom: "Pointwise door", then "Yes, register it". The run measures, on data already stored, how far in height the pointwise
door's inequality holds when the true difference of the two transforms is used in place of its `L²` bound: whether the
mismatch between the ground state's transform and the trial function's is a smooth factor or an additive error. It
proves nothing.

## The door (read in Lean)
Intake `RH.Letter.zeta_ne_zero_of_close_at` and `zeta_ne_zero_of_level_close`
(`intake/raw/plans_2026-11-16/thesis_holonomy/LetterConvergence.lean`, 27 theorems, standard axioms): if `S = ζ(s) · M` and
`‖F − S‖ < ‖F‖`, then `ζ(s) ≠ 0`; at a level, `F = c · Tθ(s)` with `θ` the ground state, `S` the transform of the whole
`ℰ(h_λ)`. With the `L²` distance `d ≈ 10⁻³` of `2026-11-16_letter_trial_distance` and the Cauchy–Schwarz bound, the
inequality can hold only while the transform exceeds about `10⁻³` of its size at height 0: by hand, up to height about 8
(the Γ-factor's decay `e^{−π|τ|/4}`), below the first zero at `14.13`.

## Objects (fixed before the run)
* Levels: the 201 stored rung-1 levels `x = 1.5 … 4` of `2026-11-12_door_ground_states` (`data/ladder.jsonl`, sha256
  `27ab31ff…a065c`), ground state `θ_x` as in `letter_trial_distance` (first even vector, 64 functions, normalised).
* Trial function `K_x` and prolate functions exactly as in `letter_trial_distance` (same code: `NP = 120`, `NQ = 100`,
  50 digits). `c = ⟨K_x, θ_x⟩`.
* `F(s) = c · Tθ_x(s)`, `T g(s) = ∫_{−a}^{a} g(w) e^{(s−½)w} dw`, `a = ½ log x` (200 nodes on `[−a, a]`).
* `S(s) = ζ(s) · M_λ(s)`: the transform of the whole `ℰ(h_λ)` by Müntz's formula, `M_λ(s) = ∫₀^λ h_λ(t) t^{s−1} dt`, from
  the Legendre coefficients in closed form: `∫₀¹ P_n(v) v^{s−1} dv = √π 2^{−s} Γ(s) / (Γ((s−n+1)/2) Γ((s+n+2)/2))`.
  `ζ` by mpmath at 50 digits.
* `G(s) = T K_x(s)`: the transform of the windowed trial function (the earlier run's object). `tail(s) = S(s) − G(s)`.
* Grid: `σ ∈ {0.55, 0.6, 0.75, 0.9}`, `τ = 0, 0.25, …, 30` (121 heights).
* The door's quantity: `r(s) = |F(s) − S(s)| / |F(s)|`. The envelope: `ε(s) = F(s)/S(s) − 1`.
* Resolved points: those with `|F(σ + iτ)| ≥ 10⁻¹² · max_τ |F(σ + iτ)|` (the stored vectors are double precision).
* Reach at threshold `ϑ`: `reach_ϑ(σ, x)` = the largest grid height `T` such that `r(σ + iτ) < ϑ` at every grid height
  `τ ≤ T`, all of them resolved (`0` if it fails at `τ = 0`; capped at 30).
* The `L²` bound's reach: the largest grid `T` with `Mbar_σ · d(x) < |F(σ + iτ)|/‖K_x‖`-normalised for all `τ ≤ T`, i.e.
  `Mbar_σ · ‖K_x − cθ_x‖ < |F(σ + iτ)|`, `Mbar_σ = (sinh(2(σ−½)a)/(σ−½))^{1/2}` (Cauchy–Schwarz at the point).

## Disclosure
Seen before this registration:
* `2026-11-16_letter_trial_distance` (positive on both parts): `d(x)`, `D`, the max-normalised difference `E ≈ 0.9 d` on
  93 points, `R`; `d` about `10⁻³` at levels 3 to 4, levelling off; its control C4: the stored ground state's transform
  changes sign within `10⁻⁶` of `14.134771` at `x = 3` and of `14.134725143` at `x = 4` (`γ₁ = 14.134725142`).
* `2026-11-12_door_ground_states`: the margin law (the transform's zero slides onto `γ₁` from above as the lowest value
  falls); its table of `μ₁, μ₂`.
* `2026-11-14_ward_sections`: the sections route's certificate with the Gaussian reaches height `6.74` at `P = 10⁶`.
* By hand (NOTES §3.7 of `thesis_holonomy`): the additive estimate, height about 8.
Not seen: `r`, `ε` or any pointwise ratio of the two transforms at any point; `S` and `M_λ` have not been computed; the
other stored zeros of the level-3 and level-4 ground states have not been looked at.

## HYPOTHESIS
* **HR** (the mismatch is a factor, so the door reaches past the additive estimate): at `σ = 0.75`, `reach_1(0.75, x) ≥ 14.25`
  at every stored level with `3.5 ≤ x ≤ 4` (41 levels): the door's inequality, with the true difference, holds from height 0
  past the first zero.
* **HG** (the reach grows with the level): the median of `reach_1(0.75, x)` over `3.5 ≤ x ≤ 4` is at least the median over
  `2.5 ≤ x ≤ 3`.

## WHAT WOULD REFUTE IT
* RR: `reach_1(0.75, 4) ≤ 9`: at level 4 the true difference does no better than the additive estimate.

## Verdict rule (any failed control makes the verdict inconclusive)
Positive if HR and HG hold; negative if RR holds; inconclusive otherwise.
Reported with no verdict: `reach_ϑ(σ, x)` for `ϑ ∈ {1, ½, 0.1}` and the four `σ` at every level; the `L²` bound's reach;
`max |ε|` over heights `≤ 5, 10, 14, 20, 30` at `σ = 0.75`; `max |tail|/|S|` on the grid; the heights where `r ≥ 1` first
occurs and the value of `|ζ(s)|` there.

## Controls
* C1: the prolate eigen-equation as in `letter_trial_distance` (C1 there), to `10⁻²⁵`.
* C2 (the closed form): `M_λ(s)` from the closed form equals `∫₀^λ h_λ(t) t^{s−1} dt` by quadrature (the substitution
  `t = λ v²`, 400 Gauss–Legendre nodes) at `s = 0.75`, `0.75 + 10i`, `0.6 + 25i`, `x ∈ {2, 4}`, to relative `10⁻²⁰`.
* C3 (Müntz, numerically): at `x = 2`, `s ∈ {0.75, 0.75 + 5i}`: `G(s)` plus the integral of `ℰ(h_λ)(e^w) e^{(s−½)w}` over
  `[−a − 4, −a]` (20 nodes on each interval between breakpoints) equals `ζ(s) M_λ(s)` to relative `10⁻³` (the part below
  `−a − 4` is not computed).
* C4 (same objects as the earlier run): `d` at `x ∈ {3, 4}` equals the stored `letter_trial_distance` value to `10⁻¹⁵`.
* C5 (the stored ground state's basis size): at `x ∈ {3, 4}`, `reach_1(0.75, x)` computed with the 80-function ground state
  of `conv.jsonl` differs from the 64-function one by at most `0.5`.

## What the run does not show
* `r < 1` on a grid is not `r < 1` on the strip, and it is computed with `ζ` itself: it is a measurement of how the
  mismatch behaves, not a certificate.
* The levels stop at 4. The door needs the inequality at every height, at some level.
* Beyond the heights where a level resolves the zeros, the two transforms need not be related; the reach is expected to
  be finite at every level.

## Amendment 1 (2026-11-16, before any computation; committed with the generator)
Control C2 as written cannot reach its tolerance: after `t = λv²` the integrand still has the algebraic factor
`v^{2s−1}` at `0`, and a Gauss–Legendre rule converges only algebraically on it. Changed, and nothing else:
* C2 compares the closed form (50 digits) with `λ^s Σ_j a_j/(s + j)`, `a_j` the monomial coefficients of `h_λ(λv)`
  obtained from the Legendre coefficients at 150 digits; same points, same tolerance `10⁻²⁰`.
* The reach is reported in units of height on the grid of step `0.25`; a level is a detail level (`ε` stored at every
  grid point) for `x ∈ {2, 2.5, 3, 3.5, 4}`.
Generator: `compute/sage/letter_envelope_reach/letter_envelope_reach.py`.
