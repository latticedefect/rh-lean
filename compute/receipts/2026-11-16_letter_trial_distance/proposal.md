# letter_trial_distance — proposal (registered 2026-11-16, before any computation)

Tom: "we will do that but have a second look at the math you made and take a shot", "Yes, register it". The run measures
how close the ground state of the Weil form at a level is to the explicit function of Connes's letter built from two
prolate functions, and the gap above the ground state. It proves nothing.

## The door (read in Lean)
Intake `RH.Letter.riemannHypothesis_of_gap_and_trial`
(`intake/raw/plans_2026-11-16/thesis_holonomy/LetterConvergence.lean`, 20 theorems, standard axioms): at levels `k`, a
symmetric form with a simple lowest value `ε k`, unit eigenvector `θ k` and gap `δ k > 0` on its orthogonal complement;
a trial vector `v k` whose transform is the letter's approximant, with energy at most `(ε k + η k)‖v k‖²`; a transform
bounded on the half strip `½ < Re s < 1` by `Mbar k` times the norm. If the approximants converge to `Ξ` on closed
substrips (the paper's Fact 6.4, stated in Lean, not proved) and `Mbar k · √(η k / δ k) · ‖v k‖ → 0`, RH holds. The door
uses `η` and `δ` only through `trial_close`: `‖v − ⟨θ, v⟩θ‖ ≤ √(η/δ)‖v‖`. So the quantity it turns on is the `L²` distance
from the normalised trial vector to the line of the ground state. By hand (not in Lean): for the centred transform on
`[−a, a]`, `a = ½ log x`, Cauchy–Schwarz gives `Mbar = √(√x · log x)` on the half strip.

Source: A. Connes, "The Riemann Hypothesis: Past, Present and a Letter Through Time", arXiv:2602.04022
(`literature/papers/2602.04022v1.pdf`), §6.3–6.6: the approximant `k_λ = ℰ(h_λ)` (its (17)), Fact 6.4, and the remaining
step "it still remains to show that `k_λ` is a sufficiently good approximation of `θ_x`, `λ = √x`".

## Objects (fixed before the run)
* Levels: the 201 rung-1 (`ζ`) levels `x = 1.5 + 0.0125 k`, `k = 0 … 200`, of
  `compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl` (in git; sha256
  `27ab31ff09c767e943df8524cdf93aecac710368b9bb93b522e514af37aa065c`). Nothing about the form is recomputed.
* Ground state `θ_x`: the first stored eigenvector of the even sector at level `x` (the door's form, pole term included,
  basis `P_{2i}(w/a)`, `i < 64`, on `[−a, a]`, `a = ½ log x`), normalised in `L²([−a, a], dw)`. `μ₁ ≤ μ₂`: the two lowest
  stored values of the merged spectrum of both sectors; `δ = μ₂ − μ₁`.
* Prolate functions: `λ = √x`, `c = 2πλ² = 2πx`. `h_{n,λ}(t) = ψ_n(t/λ)`, `ψ_n` the eigenfunctions on `[−1, 1]` of
  `−d/ds((1 − s²) d/ds) + c² s²` (the paper's (15) rescaled), ordered by eigenvalue, computed in the normalised Legendre
  basis of size 120 with mpmath at 50 digits. `h_{0,λ}` and `h_{4,λ}` are the first and third even ones.
* `h_λ = h_{0,λ} − (∫h_{0,λ} / ∫h_{4,λ}) h_{4,λ}` on `[−λ, λ]`, zero outside (vanishing integral).
* Trial function, in the variable `w = log u ∈ [−a, a]`: `K_x(w) = e^{w/2} Σ_{n=1}^{⌊e^{a−w}⌋} h_λ(n e^w)` (the paper's
  `k_λ(u) = u^{1/2} Σ h_λ(nu)` on `[λ⁻¹, λ]`; the sum stops at `n ≤ λ/u`).
* Inner products and norms in `L²([−a, a], dw)` by Gauss–Legendre quadrature (48 nodes) on each interval between the
  breakpoints `w = a − log n`, `n = 1 … ⌊x⌋`, at 50 digits. `‖K_x‖` is the norm of the function, not of its projection.
* `d(x) = √(1 − ⟨K_x, θ_x⟩² / ‖K_x‖²)`: the distance from the normalised trial function to the line of the ground state.
  `d_even(x)`: the same for the even part of `K_x`. `o(x) = ‖odd part of K_x‖ / ‖K_x‖`.
* `D(x) = d(x) · √(√x · log x)`: the door's `Mbar · d`.
* `η_min(x) = δ · d(x)²`: the least energy excess the Lean bound allows for this distance.
* Centred transforms `T g(s) = ∫_{−a}^{a} g(w) e^{(s − ½) w} dw` at `s = σ + iτ`, `σ ∈ {0.6, 0.75, 0.9}`,
  `τ = 0, 1, …, 30`: `E(x) = max |⟨K̂, θ⟩ Tθ(s) − T K̂(s)| / max |T K̂(s)|` over these 93 points, `K̂ = K_x/‖K_x‖`.
* Fact 6.4 on the same points: `R(x) = max |T K_x(s)/T K_x(¾) − ξ(s)/ξ(¾)| / max |ξ(s)/ξ(¾)|`, `ξ` by mpmath.
* Slopes: least-squares slope of the logarithm of a quantity against `log x` over the levels with `2 ≤ x ≤ 4` (161 levels).

## Disclosure
Seen before this registration:
* `2026-11-12_door_ground_states` (the source of `θ_x`, `μ₁`, `μ₂`): its results table read today. On rung 1, `μ₁/μ₂`
  is between about `2·10⁻³` and `6·10⁻³` on `[2, 4]` and does not fall with `x`; the ground state is even at every level;
  the second value is the odd sector's lowest. So `√(η/δ)` with `η` of the size of `μ₁` would be about `0.05` to `0.08`
  and flat: the gap data alone do not predict that `d` falls.
* `2026-11-12_prolate_harmonics` (negative): the door's four lowest states against prolate functions of the window
  `[−a, a]` in the variable `w` and a band in `τ`. A different object: here the prolate functions live in the additive
  variable on `[−λ, λ]` and enter through the summation map.
* `2026-11-12_sturm_commutator` (negative on its S, O, G parts): the door's form does not nearly commute with a prolate
  operator in `w`. Also a different object.
* `2026-10-30_cand_connes` (mixed): Connes's Sonin compression as a zero-free double of the window form; residual
  `3.8·10⁻²` at `x = 2.99`.
* `2026-10-30_ground_state`, `2026-10-30_dh_window`, `2026-11-01_parity_gap`, `2026-11-01_widen_budget`,
  `2026-11-12_breathing_ladder`, `breathing_ladder_2`, `2026-11-15_photon_lock`: ground states and lowest values of the
  window forms; none computes `ℰ` of a prolate function.
* The paper's Figure 1 (the lowest value against `1 − χ₂`) and its statement that the zeros from primes up to 13 agree
  with those of `ζ` to `2.6·10⁻⁵⁵` … `10⁻³`.
Not seen: any value of `d`, `D`, `E` or `R`; `K_x` has not been computed here at any level.

## HYPOTHESIS
* **Hd** (the trial function is close to the ground state, and closer at higher levels): `d(x) ≤ 0.3` at every level with
  `x ≥ 2`, and the slope of `log d` over `[2, 4]` is negative.
* **HD** (the door's condition on the half strip): the slope of `log D` over `[2, 4]` is negative.
* **HF** (Fact 6.4, numerically): the slope of `log R` over `[2, 4]` is negative and `R(4) ≤ R(2)/2`.

## WHAT WOULD REFUTE IT
* Rd: `d(x) > 0.5` at some level with `x ≥ 2`, or the slope of `log d` over `[2, 4]` is nonnegative.
* RF: `R(4) ≥ R(2)`.

## Verdict rule (two parts; any failed control makes its part inconclusive)
* Part T (the trial function): positive if Hd and HD hold; negative if Rd holds; inconclusive otherwise (the distance
  falls but not fast enough for the door's bound on this range).
* Part F (Fact 6.4): positive if HF holds; negative if RF holds; inconclusive otherwise.
* Reported with no verdict: `d`, `d_even`, `o`, `D`, `η_min`, `μ₁`, `μ₂`, `E`, `R` at every level; `η_min/μ₁`; the three
  slopes; `d` at `x = 2, 2.5, 3, 3.5, 4`.

## Controls
* C1 (prolate functions): for `n ∈ {0, 4}` and `x ∈ {2, 3, 4}`, `∫_{−1}^{1} ψ_n(s) e^{i c s t} ds = χ ψ_n(t)` at
  `t ∈ {0, 0.3, 0.7, 1}` with one `χ` per function, to relative `10⁻²⁵`; `χ` real, positive for both.
* C2 (basis size): `d` at `x ∈ {2, 3, 4}` with Legendre size 160 instead of 120 for the prolate functions agrees to `10⁻²⁰`.
* C3 (quadrature): `‖K_x‖²` and `⟨K_x, θ_x⟩` at `x ∈ {2, 3, 4}` with 64 nodes instead of 48 agree to relative `10⁻²⁰`.
* C4 (stored vectors): the stored ground state has unit norm for the Gram matrix `∫ P_{2i}P_{2j}(w/a) dw` to `10⁻¹⁰`
  after normalisation, and the zero of its transform nearest `γ₁ = 14.134725…` on the line agrees with the earlier run's
  stored value to `10⁻⁶` at `x ∈ {3, 4}`.
* C5 (the sum): `K_x` evaluated at 20 points by the definition and by the piecewise code agree to `10⁻³⁰`.
* C6 (the limit object): with `h` the paper's Hermite combination `h(t) = (π/2) t² (2πt² − 3) e^{−πt²}` in place of `h_λ`
  and the full sum, `T k(s)/T k(¾)` on the window `[−6, 6]` equals `ξ(s)/ξ(¾)` at the 93 points to `10⁻⁶` (Fact 6.2).

## What the run does not show
* The levels stop at `x = 4` (`λ ≤ 2`): the stored ground states. A decay that sets in later reads as inconclusive.
* The stored ground state is the lowest vector of a 64-function truncation, in double precision.
* `η`, the energy excess of the trial function, is not measured: the trial function has jumps of size about `e^{−πx}`
  at `w = a − log n`, and its energy is small only through a cancellation that a truncated smooth basis does not keep.
  Only the least excess `η_min = δ d²` compatible with the distance is reported.
* Positive verdicts are numerical statements on `[2, 4]`; they are not the door's hypotheses.

## Amendment 1 (2026-11-16, before any computation; committed with the generator)
The stored ground state is a polynomial of degree 126 in `w/a`. A 48-node rule is exact only to degree 95, so the
quadrature fixed above would not integrate `K_x · θ_x` to the accuracy control C3 asks, for a reason that has nothing to
do with the measurement. Changed, and nothing else:
* inner products and norms on each interval between breakpoints: **100** Gauss–Legendre nodes (was 48);
* C3 compares with **140** nodes (was 64);
* the transform of the stored ground state: 200 nodes on `[−a, a]`; the transform of `K_x`: the same 100 nodes per piece;
* `⟨K_x, K_x(−·)⟩` (for `d_even` and `o`) on the intervals between the breakpoints and their mirrors;
* the prolate "Legendre basis of size 120" means the functions `P̄_0 … P̄_119`, of which the 60 even ones are used
  (C2: size 160, 80 even);
* C1's `χ` is the least-squares factor over the four points; C4 checks a sign change of the stored vector's transform
  within `10⁻⁶` of the stored zero and reports the stored vector's Gram norm (its unit norm "after normalisation" was
  empty as written); C5 uses the 21 or more interior points of the pieces at `x = 3.5`;
* C6's sum over `n` runs until `n e^w > 12`, and its integral uses 100 nodes on each of `[−6,−3]`, `[−3,−1.5]`,
  `[−1.5,0]`, `[0,1.5]`, `[1.5,3]`, `[3,6]`.
Generator: `compute/sage/letter_trial_distance/letter_trial_distance.py`.
