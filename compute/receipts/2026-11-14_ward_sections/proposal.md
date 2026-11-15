# ward_sections — proposal (registered 2026-11-14, before any computation)

Tom: "grasmanian deterimintn?", "Yes, write it" (to: put the Grassmann fit in Lean and test the Ward-corrected sequence against
the sections door). Context: intake `RH.Sections` (`plans_2026-11-14/sections/`): `mellin_bound` (Mellin evaluation is bounded
by the norm of a strip, constant `mass(a, b, σ) = 1/(2(σ−a)) + 1/(2(b−σ))`), `zeta_ne_zero_of_close`, `hasMellin_grass_sub_xi`
(the Grassmann determinant over a finite set of primes applied to the sections' generator, minus the ground state `ξ`, has
Mellin transform `K Γℝ(s)(ζ(s)∏(1 − p^{−s}) − 1)`, `K = 2^{1/4}/2`), `euler_error_le`. The Bridge's `WardGrassmann`
(`R_P(s) = ∏_{p≤P}(1 − p^{−s})·exp(li(P^{1−s}))`, convergence on `Re s > ½` equivalent to RH); hints register H27, H22.

## What the earlier runs tested (read 2026-11-14)
* `grassmann_ward` (2026-10-22, a side session; `intake/raw/research/side_sessions/local_5eddc4d7-…/grassmann_ward/RESULTS.md`,
  `grassnorm*.py`): the mean of `|V_P(σ+iy)|²` in the weight `e^{−y²}`, `y ∈ [−6, 6]`. Raw `ζ` at `σ = ½`: `0.47 … 10¹²³` for
  `P = 10 … 10⁶` (`10¹⁶⁸` at `σ = .55`). With the counterterm, `P = 10⁷`, against the same mean of `|1/ζ|²`:
  `0.59160/0.59160` (`σ = .75`), `0.84824/0.84811` (`.6`), `0.96923/0.96800` (`.55`), `1.12318/1.10957` (`.5`).
  So the mean square of `R_P` itself converges to that of `1/ζ` in a Gaussian weight: the convergence asked for below is
  predicted by this run.
* `2026-10-26_ward_identity`: NEG for "the three photon-line subtractions are one identity"; the exact identity
  `1 − P^{1−s} = −(s−1) ∂ₛK_{log P}(s)`.
* `2026-10-30_deep_bridge`: raw partial Euler products on and just right of the critical line, NEG.
None of them computed `ζ·R_P − 1` in the weight `|Γℝ|²` (the norm in which the sections door measures its distance), the
door's certificate, or the inequality of `mellin_bound`.

## The question
In the norm of the sections door, how far is the Ward-corrected Grassmann product from the ground state as `P` grows, and
what height does the door's certificate reach with it?

## Objects (fixed before the run)
* `R_P(s) = ∏_{p≤P}(1 − p^{−s})·exp(Ei((1−s) log P))`, `Ei` the exponential integral continued off the negative real axis
  (`li(P^{1−s})`); raw: the product alone.
* `F_P(s) = K Γℝ(s)(ζ(s) R_P(s) − 1)`, `F_P^raw(s) = K Γℝ(s)(ζ(s)∏_{p≤P}(1 − p^{−s}) − 1)`, `Γℝ(s) = π^{−s/2}Γ(s/2)`.
* `J_σ(P) = (1/2π)∫_{−T}^{T} |F_P(σ+it)|² dt`, `T = 50`, trapezoid, step `h = 0.002`; `J_σ^raw` likewise. By Plancherel
  `J_σ = ∫₀^∞ f(u)² u^{2σ−1} du` for the function `f` with Mellin transform `F_P`.
* Lines `σ ∈ {0.5, 0.55, 0.6, 0.7, 0.75, 0.8, 0.85, 0.9, 0.95}`; `P ∈ {10², 10³, 10⁴, 10⁵, 10⁶}`.
* Strips `(a, b) ∈ {(0.6, 0.9), (0.55, 0.95), (0.7, 0.9), (0.75, 0.85)}`; `D²(a, b; P) = J_a(P) + J_b(P)`, which is at least the
  strip's norm `∫₀¹ f² u^{2a−1} + ∫₁^∞ f² u^{2b−1}`.
* Certificate height: for `σ` on the grid `a + k(b−a)/10`, `k = 1..9`,
  `T_cert(σ) = sup{t ≥ 0 : mass(a, b, σ)·D² < |K Γℝ(σ+it′)|² for all 0 ≤ t′ ≤ t}` (0 if it fails at `t′ = 0`); the strip's
  reach is the largest over the nine `σ`. Where it holds, `|ζ(s)R_P(s) − 1| < 1`, so `ζ(s) ≠ 0` (`R_P` is entire).
  The Ward-corrected function is a limit of sections, not a finite section, so this is the door's inequality evaluated at a
  limit; the Lean theorems are for finite sections.

## Hypotheses and decision rules
* **H1 (the formulation):** for every `σ ∈ {0.55, 0.6, 0.7, 0.75, 0.8, 0.85, 0.9, 0.95}`, `J_σ(P)` decreases strictly along
  the five values of `P`. POS if so for all eight; NEG if any `J_σ` increases at any step. (`σ = 0.5` is reported, no rule.)
  This tests the mean-square formulation and the numerics, not RH: the weight sees `|t| ≲ 40`, where the zeros are known.
  The slope of `log J_σ` against `log P` between `10²` and `10⁶` is reported against `1 − 2σ` (the size of the zeros' term under
  RH, `P^{½−σ}/log P`), no rule.
* **H2 (the reach):** SHORT if every strip's reach at every `P` is below `14.1347` (the first zero's height), REACH otherwise.
  Registered expectation: SHORT, because `|Γℝ(σ+it)|²` falls like `e^{−πt/2}` and `J` only like a power of `P`. The value
  of `P` at which the reach would pass `14.1347`, extrapolated from the fitted slope, is reported (descriptive).
* **H3 (raw):** BLOWUP if `J_σ^raw(P)` increases along `P` for every `σ ≤ 0.9` and `J_{0.6}^raw(10⁶)/J_{0.6}^raw(10²) > 10⁶`;
  otherwise NOT. Registered expectation: BLOWUP (the earlier run's item 1 in this norm).
* VERDICT: POS if H1 is POS and the controls pass, with the reach and H3 stated; NEG if H1 is NEG; INCONCLUSIVE if a control
  fails.

## Controls
* **C1 (the Lean inequality):** at `s = σ + it`, `σ` the midpoint of each strip, `t ∈ {0, 2, 5, 10, 14.1347, 20}`, every `P`:
  `|F_P(s)|² ≤ mass(a, b, σ)·D²(a, b; P)` (Ward), and the same with `F^raw`, `J^raw` (`euler_error_le` with Plancherel).
  PASS if it holds in all cases.
* **C2 (Plancherel and the Lean decomposition, raw):** for `S` the primes `≤ P`, `P ∈ {2, 3, 5, 7}`, `σ ∈ {0.6, 0.8}`:
  `J_σ^raw` from the `t`-integral against `∫₀^∞ (grass S P − ξ)(u)² u^{2σ−1} du`, the function computed in `u` as
  `Σ_{d | ∏S} μ(d) P(du) − ξ(u)` (the left side of `grass_periodizedReg`; `P(v)` by its series for `v ≥ 1` and by the theta
  inversion for `v < 1`). PASS if the relative difference is below `10⁻⁶` in all eight cases.
* **C3 (grid):** at `P = 10⁶`, `σ ∈ {0.6, 0.9}`: `h → h/2` and `T → 70` change `J_σ` by less than `10⁻⁶` relatively.
* **C4 (the earlier run):** the mean of `|R_P(0.75 + iy)|²` in the weight `e^{−y²}` on `[−6, 6]` at `P = 10⁷`: `0.59160` to
  `±2·10⁻⁵`.
* Pointwise table (descriptive): `|ζ(s)R_P(s) − 1|` at `s = 0.75 + it`, `t ∈ {0, 2, 5, 10, 14.1347, 20}`, `P = 10², …, 10⁷`.

## Disclosure
Read before this registration: the three receipts above (`grassmann_ward` RESULTS and `grassnorm2.py`; the index rows of
`ward_identity` and `deep_bridge`). Nothing has been computed for this test. Derived on paper, unchecked: under RH the
zeros' term of `ζR_P − 1` is of size `P^{½−σ}/log P` on `Re s = σ`, so `J_σ` should fall roughly like `P^{1−2σ}/log² P`;
the raw `J` should grow like `exp(c P^{1−σ}/log P)`, not like a power (my statement to Tom earlier today, "the pole's tail
grows like `P^{2−2a}/log² P`", is only the contribution of the scales between `1/P` and `1`; the scales far below `1/P` carry
the sieve's oscillation and dominate). The reach is expected to be a few units of height.
