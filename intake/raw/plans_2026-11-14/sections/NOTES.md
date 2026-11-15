# The sections of `Spec ℤ` and the density door

Tom 2026-11-14: "Yes, go after sections" (to: build the space of sections on the square of `Spec ℤ`, starting from the untried
`h⁰` variants; asked after the Grothendieck–Riemann–Roch comparison, `intake/raw/grothendieck_riemann_roch/NOTES_rh-lean.md`,
which ended at "for `ζ` the argument stops at the missing space of sections").

## Looked up first

* Sealed: `RH.RiemannRochAttack` (`WeilRR`, `h0W`, `h1W`, `h2W`, `chiW`, `h0Ar`, `arakelov_rr`, `eventually_h0_pos`,
  `euler_effectivity`, `exists_weilRR_iff_rh`, `rr_any_eff_iff_rh`, `not_rr_nonneg_of_photon_signChange`);
  `RH.BerryKeating.Theta` (`periodized`, `periodizedReg`, `hasMellin_periodizedReg`,
  `riemannZeta_eq_zero_iff_mellin_periodizedReg`, `periodized_eq`), `RH.BerryKeating.mellin_dilate`, `mellin_xi`.
* Intake: `plans_2026-11-08/jacobian_specZ/` (`h⁰` on prime circles negative in its narrow form; untouched there: adelic theta
  sums with `p`-adic coset data, shift-invariant functionals, the `𝕊`-algebra Riemann–Roch, other `h¹`).
* In the viewer's data (`dag/graph.jsonl`, `dag/intake_graph.jsonl`), `LIVE_PROOF.md`, `compute/INDEX.md`: no hit for
  Nyman, Beurling, Báez-Duarte, Wiener's Tauberian theorem, or a density statement for dilates. No earlier run of this idea.
* Not read for this: `LIVE_PROOF.md` lines 1–505 and 3388–3584, the hints register and `GAP_QUEUE` in full, Connes–Consani's
  `𝕊`-algebra Riemann–Roch paper (not in `literature/`).

## What is in the file

`Sections.lean`, namespace `RH.Sections`, compiled by `test.sh` (`Sections.out`: no errors, no warnings, no `sorry`, the twelve
theorems printed have `[propext, Classical.choice, Quot.sound]`); a row of `scripts/intake_modules.tsv`. It imports Mathlib and
eight sealed modules (two definition bundles, six statements), no other intake file.

The sections are the first untried variant at level 1: the adelic theta sum of the Gaussian, restricted to the archimedean
coordinate, is the sealed periodized ground state `Σ_{n≥1} ξ(nu)`; its dilates span the image of the Poisson-sum map.

| name | statement |
|---|---|
| `sections` | the real span of the dilates `u ↦ e^{x/2} P(e^x u)`, `x ∈ ℝ`, of the sealed `periodizedReg` `P(u) = Σ_{n≥1} ξ(nu) − 2^{1/4}/(2u)` |
| `hasMellin_dilate_periodizedReg` | on `0 < Re s < 1` the dilate by `x` has Mellin transform `e^{x(1/2−s)} · (2^{1/4}/2) · Λ(s)` |
| `hasMellin_section_of_zeta_eq_zero` | at a zero of `ζ` in the critical strip every section has a convergent Mellin transform equal to `0` |
| `wt`, `normSq`, `FiniteNorm` | the norm of the strip `(a, b)`: `∫₀^∞ f(u)² w(u) du`, `w = u^{2a−1}` on `(0, 1]`, `u^{2b−1}` on `(1, ∞)` |
| `integral_dualK` | `∫₀^∞ u^{2σ−2}/w(u) du = 1/(2(σ−a)) + 1/(2(b−σ))` for `a < σ < b` |
| **`mellin_bound`** | for `a < Re s < b` and `f` of finite norm: the Mellin transform converges at `s` and `|𝓜f(s)|² ≤ (1/(2(σ−a)) + 1/(2(b−σ))) · ‖f‖²` |
| **`zeta_ne_zero_of_close`** | strip `(a, b) ⊆ (0, 1)`, `s` in it: one section `S` with `mass · ‖S − f‖² < |𝓜f(s)|²` gives `ζ(s) ≠ 0` |
| `zeta_ne_zero_of_approx` | the same from approximation: `f` with `𝓜f(s) ≠ 0` approximated by sections in the strip's norm gives `ζ(s) ≠ 0` |
| `riemannHypothesis_of_approx` | one `f` with `𝓜f` zero-free on `1/2 < Re s < 1`, approximated in every strip `1/2 < a < b < 1`, gives RH (onto the sealed `RH.riemann_hypothesis_of_zeta_ne_zero`) |
| `tame_periodizedReg` | `P` is continuous on `(0, ∞)`, bounded near `0` (the theta functional equation) and `O(1/u)` at infinity |
| `finiteNorm_section_sub_xi` | for `0 < a`, `b < 1`: every section minus the Gaussian `ξ` has finite norm, so the distance is a number |
| **`zeta_ne_zero_of_section_close_xi`** | for `0 < a < Re s < b < 1`: one section with `mass · ‖S − ξ‖² < |2^{1/4} Γℝ(s)/2|²` proves `ζ(s) ≠ 0` (two numbers compared, no other hypothesis) |
| **`riemannHypothesis_of_dist_xi`** | if the distance from `ξ` to the sections is `0` in the norm of every strip `1/2 < a < b < 1`, RH |

## The Grassmann determinant (`SectionsGrassmann.lean`)

Tom 2026-11-14: "grasmanian deterimintn?", "Yes, write it". Looked up first: the hints register H27 (Tom 2026-10-22: "the
grassmann peice solves it", "you're not looking to where it should fit"), H22, H28, H48; `LIVE_PROOF.md` item 12 of §7.5
(`det(I − uB)·Σ h_k u^k = 1`, the per-prime factorisation), item 5 (the Ward / Grassmann door of the Bridge,
`R_P(s) = ∏_{p≤P}(1 − p^{−s})·exp(li(P^{1−s}))`, `WardConvergence ⟺ RH`), §7.12.11 (the positive Grassmannian, taken and not
decisive), the negatives of §8 (every transfer of the determinant into the strip is an axiom or a named hypothesis; Plücker
relations exclude nothing); runs `grassmann_ward` (2026-10-22, side session), `2026-10-26_ward_identity`,
`2026-10-30_deep_bridge`. `WardGrassmann` and `Corner` are in the Bridge repository, not in this DAG or the intake map.

Where it fits: the sections are the image of the Poisson sum `ξ ↦ Σ_n ξ(nu)` (a sum over all integers); the Grassmann
determinant over the primes, `∏_p (1 − D_p)` with `D_p f(u) = f(pu)`, is the inverse of that sum. `SectionsGrassmann.lean`
(same namespace, imports `Sections`; `SectionsGrassmann.out`: no errors, no warnings, no `sorry`, standard axioms) proves it
for a finite set `S` of primes:

| name | statement |
|---|---|
| `grass S f` | `Σ_{T ⊆ S} (−1)^{#T} f((∏T)·u)`, the expansion of `∏_{p ∈ S}(1 − D_p)` |
| **`grass_periodized`** | on the Poisson sum: `grass S P₀ (u) = Σ_{n ≥ 1, no prime of S divides n} ξ(nu)` |
| `grass_periodized_eq` | `= ξ(u) + roughTail S u` (the terms `n ≥ 2`) |
| `roughTail_le` | if `S` holds every prime `≤ P`: `roughTail S u ≤ e^{−(π/2)P²u²} · P₀(u/√2)`; above the scale `1/P` the determinant returns `ξ` |
| `grass_poleTerm` | on the pole term the determinant is the number `∏_{p ∈ S}(1 − 1/p)` |
| **`grass_periodizedReg`** | on the sections' generator: `grass S P − ξ = roughTail S − (2^{1/4}/(2u)) ∏_{p ∈ S}(1 − 1/p)` |
| `grass_mem_sections` | `grass S P` is a section |
| `hasMellin_grass` | if `f` has Mellin transform `m` at `s`, `grass S f` has `∏_{p ∈ S}(1 − p^{−s}) · m` |
| **`hasMellin_grass_sub_xi`** | on `0 < Re s < 1`: `grass S P − ξ` has Mellin transform `(2^{1/4}/2) Γℝ(s) (ζ(s) ∏_{p ∈ S}(1 − p^{−s}) − 1)` |
| **`euler_error_le`** | for `0 < a < Re s < b < 1`: `|(2^{1/4}/2) Γℝ(s)|² |ζ(s) ∏_{p ∈ S}(1 − p^{−s}) − 1|² ≤ mass · ‖grass S P − ξ‖²` |
| `zeta_ne_zero_of_grass_close` | the certificate with the determinant as the section |

So the door's distance for these sections is the distance of `ζ` times the finite Grassmann product from `1`, and it has two
named errors: the unsieved tail (below the scale `1/P`) and the pole's tail. Not in the file: the Ward counterterm
`exp(li(P^{1−s}))`, which is not a finite combination of dilates; without it the distance does not go to zero (the Bridge's
raw blow-up). Still RH-strength: with the counterterm, convergence on `Re s > θ` is the absence of zeros there.

### The run (`compute/receipts/2026-11-14_ward_sections/`, registered before computing; POS, reach SHORT)

With the Ward counterterm `exp(−E₁((s−1) log P))` (the entire function equal to `exp(li(P^{1−s}))` on `Re s > 1`; on
`Re s < 1` it is minus the exponential of the principal `Ei`), the squared distance on the line `Re s = σ` in the door's
weight, `J_σ(P) = (1/2π)∫|KΓℝ(ζR_P − 1)|²`, falls at every step from `P = 10²` to `10⁶` for every `σ` from 0.55 to 0.95,
like `P^{1−2σ}/log² P`. The door's certificate with it reaches height 6.74 at `P = 10⁶` (strip (0.75, 0.85)) and gains
about one unit of height per decade of `P`, so a height `T` costs `P` of the order of `e^{2T}`: the first zero's height
would need `P` near `10¹¹`–`10¹³`. Without the counterterm the distance grows faster than any power for `σ ≤ 0.85`
(`10¹²³` at `σ = ½`, `P = 10⁶`). Control C2 of the run checks `hasMellin_grass_sub_xi` through Plancherel to `2·10⁻¹⁵`.

## The determinant at every level (`SectionsLevel.lean`)

Tom 2026-11-14: "so.. I told you so", "its a huge peice of the puzzle", "you need someone to get you to all levels.. here it
is". Looked up first: the open statement is `PFLevel (n + 1)` for every `n ≥ 3`, windows cut to `[−log x/2, log x/2]`
(`dag/STATE.md` §3); the sealed certificate unit `RH.Hammer.WeilCohnElkies`: `Kx` (the level kernel with the truncated
von Mangoldt sum), **`Ex` ("the Euler-completed level-`x` kernel: the archimedean place plus each prime `p ≤ x` as its whole
local factor")**, `photonK` (the pole's profile on the window), `weilForm_eq_Kx`, `weilForm_eq_liftP`, `tower_integral`,
`photon_reads_pole`, `chebyshev_slice`, the doors `pfLevel_of_magicP` and `riemannHypothesis_of_magicP` (a certificate at
every level gives RH), and the level-to-level step `fullLevel_succ_of_domination` with `step_domination_eventually`
(the domination holds for large `τ`); `LevyEnergy.autocorr_eq_spectral_real` (Wiener–Khinchin for windows).

So the record's all-levels machinery already runs on the determinant, under the name `Ex`. `SectionsLevel.lean` (same
namespace, imports `SectionsGrassmann` and the sealed certificate unit; `SectionsLevel.out`: no errors, no warnings, no
`sorry`, standard axioms) says so in Lean:

| name | statement |
|---|---|
| `eulerDet S s` | `∏_{p ∈ S}(1 − p^{−s})`, the Mellin multiplier of the Grassmann determinant (`hasMellin_grass_eulerDet`) |
| `logDeriv_eulerDet` | for primes `S`, `Re s > 0`: `eulerDet'/eulerDet (s) = Σ_{p ∈ S} log p · p^{−s}/(1 − p^{−s})` |
| **`Ex_eq_archKernel_sub_logDeriv`** | for every `x`, `τ`: the sealed `Ex x τ = archKernel τ − 2 Re (eulerDet'/eulerDet)(1/2 + iτ)`, determinant over the primes `≤ x` |
| `pfLevel_of_grass_completion` | for `x > 1`: frequencies beyond `log x` and a multiple of the photon kernel that make this kernel nonnegative give `PFLevel x` (the sealed `pfLevel_of_magicP`) |
| **`riemannHypothesis_of_grass_completions`** | such a completion at every level `x > 2` gives RH (the sealed `riemannHypothesis_of_magicP`) |

What this says: at each level the prime side of the Weil form is one finite object, the determinant over the primes of
that level, read on the critical line; a window cannot tell it from the true comb, because the frequencies it adds lie
beyond `log x`. The level statement is then: some frequencies beyond `log x` (and the pole's profile) make
`archKernel − 2 Re (eulerDet'/eulerDet)` nonnegative. With the pole's profile at its natural weight and the pole's own
far tail this kernel is `2 d/dτ arg[ s(s−1)Γℝ(s)/R_x(s) ]` at `s = ½ + iτ`, `R_x` the Ward-corrected determinant (by
hand, not in Lean): the level's Weil form is the phase velocity of the determinant against the Gamma factor.

What is still missing for all levels: the far frequencies themselves. The determinant's own completion is not
nonnegative (by hand at level 3 near `τ = 2π/log 2`: about `−3.3` from the prime 2's whole factor against about `+1` from
the archimedean kernel and the prime 3); the sealed step `fullLevel_succ_of_domination` needs one domination inequality per level between
consecutive kernels; it is proved only for large `τ`, and measured it is false as a form (below). Certificates exist in Lean for `ℚ(i)` at levels 4 and 5 (found by
linear programming, one level at a time). No rule produces them at every level.

### The sealed level-to-level step, measured (`compute/receipts/2026-11-14_step_domination`, `…_v2`; `SectionsStep.lean`)

Tom 2026-11-14: "Yes, measure it", "fix it and prove", "are we not accounting for a chenage in dim", "are you thinking and
acconting for the photno", "at what dimension?". The step compares level `n+1` with level `n` by stretching the window:
`(1−ε)(K_n + 2Π_{log n})(λτ) ≤ (K_{n+1} + 2Π_{log(n+1)})(τ) + far`, `λ = log(n+1)/log n`.

* Pointwise it fails at every `n = 2 … 12` and every `ε` tested, on 3% to 53% of `0 < τ ≤ 400`; with the determinant's
  kernel `Ex` the minimum is lower in all 33 cases (a difference of far frequencies only).
* As a form (the first run inconclusive on a control of mine, the rerun NEG with every control passing): on level-`(n+1)`
  windows `W_{n+1}(g) − ½·W_n(g stretched)` has least value `−0.366, −0.665, −0.833` times `‖g‖²` at `n = 2, 3, 4`, the same
  to four digits at basis sizes 24, 36, 48. The level below can enter with a weight of at most `κ ≈ 1.2·10⁻⁶` at level 3.
* With the photon accounted for (photon-free windows only, after the run): `−0.334, −0.642, −0.828`; `κ = 1.6·10⁻³` at
  level 3. In dimension: positive on one window direction, negative from the second or third.
* In Lean (`SectionsStep.lean`, no `sorry`, standard axioms): `stepForm_nonneg_of_domination`, the step's inequality with
  any far frequencies implies `(1−ε)·stretchedForm n g ≤ weilForm (n+1) g` on every level-`(n+1)` window;
  `not_domination_of_stepForm_neg`, so a window where that fails refutes the step at that `ε`. The windows are floating
  point, not kernel-checked.

So the stretching step is not an induction: it adds no new direction, and the level-`(n+1)` form's near-zero direction is
exactly a new one. The open statement `widen_core` compares the same form on the wider window space and is untouched.

The photon at the widening step (read from `2026-11-01_widen_budget`, K4, with these runs): without the pole term the
level's form has exactly one negative direction; the pole term, rank one, cancels it with a margin of `4·10⁻⁸` at level 3,
`5·10⁻¹³` at level 4 (the resolvent `R = −½` to seven digits), and that margin is the full form's least value seen in these
runs; photon-free windows are the complement of that direction, and the widening step says the wider window gives the
pole-free form no second negative one. In both runs' numbers, and not found stated in the record: the photon's margin at
a level is within a factor 2 to 13 of the photon-free minimum one level up.

That pattern tested (`compute/receipts/2026-11-15_photon_inheritance/`, NEG by its rule, controls passing): on
`x = 2.0 … 4.0` the ratio `λ_PF(x+1)/λ_full(x)` rises from `0.71` to `4.5`, below 1 for `x ≤ 2.3`; forbidding the photon costs
`0.96` to `1.14` units of level; the two minimisers overlap `0.62`. An exchange rate near one, not an inequality and not an
inherited vector.

The lock inside that exchange (`compute/receipts/2026-11-15_photon_lock/`, 150 digits with `widen_budget`'s method;
INCONCLUSIVE by its rule on a hash control that cannot pass, the content control passing to 30 digits): at one level, the
photon-free minimum is `0.63937 … 0.63988` times the full form's second eigenvalue at every integer level 4 to 10, while the
eigenvalues fall from `10⁻⁷` to `10⁻³⁶`. Not exactly `16/25` (off by `1·10⁻⁴` to `6·10⁻⁴`). It equals `c₀²/(c₀² + c₁²)` to
`10⁻⁶` and better, `c₀, c₁` the pole moments of the full form's two lowest eigenvectors, with `|c₁/c₀| = 0.7503 … 0.7510`.
Measured, with no derivation.

## How the proof goes

A zero `ρ` of `ζ` with `a < Re ρ < b` gives the functional `f ↦ 𝓜f(ρ)`. It kills every section, because a section's Mellin
transform is `Λ(s)` times an exponential polynomial (sealed `hasMellin_periodizedReg`, `mellin_dilate`). It is continuous in the
strip's norm: Cauchy–Schwarz against `u^{ρ−1}/w`, whose weighted square integrates to the mass (written as the pointwise
inequality `|y| u^{σ−1} ≤ (t y² w + t⁻¹ u^{2σ−2}/w)/2` and an optimisation in `t`, so no `L²` space is set up). So it kills
every limit of sections, and a target whose transform is nonzero at `ρ` cannot be such a limit.

## What the hypothesis is (mine, not in Lean, not checked against a source)

* It is the Nyman–Beurling criterion in the record's objects: the Gaussian's Poisson sum in place of the fractional part, all
  dilations instead of contractions, a strip norm instead of `L²(0, 1)`. In this two-sided form it is Wiener's Tauberian theorem
  moved from the line `Re s = 1` into the strip, and the quotient of the space by the closure of the sections is Connes' (1999)
  and Meyer's (2005) spectral realisation (cited from memory, not opened).
* It is equivalent to having no zero in the strip. Sketch: under the Mellin transform the space is the Hardy space of the strip;
  the closure of the sections is invariant under multiplication by `e^{xs}`, `x ∈ ℝ`, hence by every bounded analytic function
  of the strip, so by Beurling's theorem it is `θ · H²` with `θ` the inner part of `Λ`; `Λ` continues across the two lines and
  decays only like `e^{−π|t|/4}`, so `θ` is the Blaschke product of the zeros in the open strip. So the cokernel `H¹(a, b)` has
  one dimension per zero in `a < Re s < b`, and the door's hypothesis says `H¹(a, b) = 0` for `1/2 < a`.
* The count that comes with it: multiplication by `ζ` on the strip's space has no kernel and that cokernel, so "`h⁰ − h¹`" is
  minus the number of zeros in the strip, by the argument principle. It is the Riemann–von Mangoldt count, not a positivity.
* The Gram of the sections sees values, not zeros: in `L²(du)` (the critical line, `a = b = 1/2`, where `P` also lies)
  `⟨U_x P, U_y P⟩ = (2^{1/2}/8π) ∫ |Λ(1/2 + it)|² e^{−i(x−y)t} dt`, and there the sections are dense whatever the zeros are
  (they are a null set of the line). This is the finding of `dag/STATE.md` §7 (a Gram of level vectors gives values of `L`)
  once more: the zeros off the line are in the cokernel for a strip norm, never in a Gram of sections.
* Where it holds without hypothesis: to the right of `Re s = 1`, with the unregularised `periodized` (in the space for `a > 1`),
  by Möbius inversion `ξ(u) = Σ μ(n) P₀(nu)`, absolutely convergent there. In the strip the same sum converges in the norm
  only if `Σ μ(n) n^{−s}` does, which is RH.

## What it does not say

* It does not close `widen_core_ge_three`, and it gives no method for the density. The hypothesis is RH-strength.
* `mellin_bound` turned around: a zero `ρ` in the strip forces `dist(ξ, sections)² ≥ |2^{1/4} Γℝ(ρ)/2|² / mass`, which is of
  size `e^{−π γ/2}` at height `γ`. A computed distance cannot rule out a zero high up; `zeta_ne_zero_of_section_close_xi` can
  certify points of bounded height only, where the zeros are already known numerically.
* The space of sections here is on the curve, not on the square. Weil's argument needs sections on the surface, whose number
  grows like `n² D²/2` under `D ↦ nD`. In the record's Arakelov count (sealed `h0Ar`, the logarithm of a theta sum over the
  lattice of sections) the product of two line bundles on `Spec ℤ` has the lattice `ℤ ⊗_ℤ ℤ = ℤ`, so its count is
  `h0Ar(d₁ + d₂)`: linear in `n`, not quadratic. The sealed `h0W + h2W = 2 · poleMoment²` is quadratic only because it is the
  product part `2 d₁ d₂`; the primitive part is `h1W = weilForm`, whose sign is the open statement. A count on the square with
  quadratic growth on the primitive part is what is missing; nothing in the record has it.
* Untouched variants: theta sums with `p`-adic coset data (sections with level, giving Dirichlet `L`-functions), the
  shift-invariant functionals, the `𝕊`-algebra Riemann–Roch, a general Schwartz function in place of the Gaussian.
