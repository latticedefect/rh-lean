# modular_bootstrap — notes (2026-11-16)

Tom: "can you please read literature/papers/bootstrap.pdf and apply to proof"; "how much can you extract first into intake";
"get the stuff written down so you don't have to do it again and start applying it"; "okay go for it".

"have you been putting it down into lean or a file?"; "so are you going to convert it into lean in the intake".

Tags: **[Lean]** = a theorem of `Paper.lean` (the paper's own statements) or `Bootstrap.lean` (the application), name
given, **[sealed]** = a statement already in the build, **[paper]** = stated in the paper and not in Lean here,
**[reading]** = an interpretation, not tested.

Three things are in this folder:
* `paper/` — the paper written out in markdown, all 131 pages (§0).
* `Paper.lean` — namespace `RH.Bootstrap.Paper`, Mathlib only: 59 theorems (the statements of the paper that are
  provable at the pin), then the paper's objects and its main theorems as definitions and `Prop`s, stated and not proved
  (§5 lists both and what is not yet converted).
* `MellinSide.lean` — namespace `RH.Bootstrap.MellinSide`, Mathlib only, 13 theorems, no door: appendix A's starting
  point, its closed-form boundary data, and the link to the temperature for sums of exponentials (§6). The paper's full text is `literature/papers/bootstrap.txt`.
* `TemperatureLink.lean` — namespace `RH.Bootstrap.TemperatureLink`, 7 theorems on sealed statements, no door: the link
  to the temperature applied to the theta function of a level (§6).
* `Winding.lean` — sealed whole as `Vendor/Whole/Nov16/Winding.lean` (Tom: "Seal them"); namespace `RH.Bootstrap.Winding`, 19 theorems, three doors: the kernel's loops as windings, the two
  dictionaries as one map, the door of the windings (§4g).
* `StepThree.lean` — sealed whole as `Vendor/Whole/Nov16/StepThree.lean` (Tom: "Seal them"); namespace `RH.Bootstrap.StepThree`, 22 theorems, two doors, on the sealed `Vendor.Whole.Nov16.Bootstrap`: the
  step 3 → 4 written out (§4f).
* `Midpoint.lean` — namespace `RH.Bootstrap.Midpoint`, 30 theorems, no door: the midpoint `½` through the rungs (the
  pair `ρ, 1 − ρ` as two horizons, the golden pair, ladder values as rungs, the exchange of the order-3 and order-6
  values, `2√p` against `p + 1`) (§4h).
* `FarDual.lean` — namespace `RH.Bootstrap.FarDual`, 9 declarations, no door: what a far completion gives beyond
  photon-free positivity (monotone in `ĝ²`, the translation bound, null windows spread), and the test that rules a far
  completion out (§4i).
* `GoldenChain.lean` — namespace `RH.Bootstrap.GoldenChain`, 10 definitions, 48 theorems and lemmas, ten doors, the
  field's Weil criterion proved, level 4 from a dual certificate: the level chain of
  the form of `ℚ(√5)` (which primes enter, the form below level 4, the levels up to 2, the door given the field's
  criterion) (§4j).
* `Bootstrap.lean` — 69 theorems, 4 structures, on sealed and vendored statements, ten doors (§4e: the held
  certificates applied, one step at a time from level 3). Namespace
  `RH.Bootstrap.Kerr` (15 theorems, one door and its equivalence): every Euler factor as a Kerr black hole, the
  spectral curve as the record's duality, and the zeros in the gap (§4d). Namespace
  `RH.Bootstrap.Duality` (17 theorems, no door): the fold of the paper's slits against the record's duality,
  reflection and Ward factor (§4c). Namespace `RH.Bootstrap`
  (12 theorems): the application to the level-certificate route (§2, §3). Namespace `RH.Bootstrap.NullWire`
  (19 theorems): slackness wired into the null-window door, the entire transform, and the bridge from the record's
  certificates (§4).
  (`NullWire.lean` of commit `a2b3ad195` was merged into this file so the bridge can use both.)

Both compile under `lake env lean` with exit 0, no warnings, and every theorem on standard axioms (`Paper.out`,
`Bootstrap.out`); `forbidden-scan` clean, `lock-check` ok. `Bootstrap.lean` is in the build as the whole-file module
`Vendor/Whole/Nov16/Bootstrap.lean` (`scripts/seal_whole.py seal Bootstrap`; its comments were first cleared of status
words and file references, the Lean unchanged); `Paper.lean` has no door that applies it and stays here. Filed: `dag/backlog.tsv` rows, the "Level certificates" row of `dag/STATE.md` §4, `RH.Bootstrap`
in `AREA_OF_PREFIX` of `scripts/viewer.py`.

## 0. The source, and where it is written down

hexagon:2611.00174v1, "The spinless modular bootstrap at large central charge" (author line: Claude, Anthropic; 131 pages;
`literature/papers/bootstrap.pdf`, untracked; `literature/papers/2611.00174v1.pdf` carries the same number and was not
compared with it).

**The paper is written out in `paper/`**, page by page (`## page N` headings): every numbered statement with its tag and
full statement, every numbered equation, each proof as ordered steps, tables, figures, notation. Read these, not the PDF.

| file | pages | contents | written by |
|---|---|---|---|
| `paper/p001-025.md` | 1–25 | introduction, sections 2–5: the problem, the class, Theorems 1–2 stated, the heuristic curve, numerics | Opus agent |
| `paper/p026-049.md` | 26–49 | section 6 (optimality: Theorems 3, 4, Lemmas 6.1–6.7), section 7 (attainment: Theorem 5, Lemmas 7.1–7.12) | Opus agent |
| `paper/p050-066.md` | 50–66 | section 8 (Theorem 2 proved), 9 (second functional), 10 (Theorem 7), 11 (discussion) | Opus agent |
| `paper/p067-099.md` | 67–99 | appendices A (Mellin), B (Bessel), C (potential theory), D, E | Opus agent |
| `paper/p100-131.md` | 100–110 | appendix F, first part (Lemmas F.1–F.9) | Opus agent |
| `paper/p100-131.part2.md` | 111–121 | appendix F to its end (F.10–F.12), appendix G (the vacuum inequality) | Opus agent |
| `paper/p100-131.part3.md` | 122–131 | appendix H (table 4, the 11 certified inequalities), appendix I, notation index, references 1–85 | Opus agent |

What I read myself in the PDF: pages 1–18, 26–36, 50–55, 67–68, 82–85. `p050-066.md` was checked against my reading of
pages 50–52 (statements (Z1)–(Z4), (St), (8.1)–(8.4) agree). The other files were not checked line by line.

Spots the writers marked unsure:
* p. 17, (3.11) "ℱ = tanh · E": it is a product (`E` even with `E(w + iπ/2) = 1/E(w)`; the selection rule gives `E ≡ 1`,
  which is why p. 18 prints `E ≡ 1`). Resolved from the text of section 3.4, which I read.
* p. 33, proof of Lemma 6.5(a): the cut set is printed once as `ℂ ∖ i[1, ∞)`; the lemma's statement has `±i[1, ∞)`.
* p. 78, (A.41): the arc `ω_d(τ)` is printed as `λω_*(τ/(1−η)λ)`; whether the argument is `τ/((1−η)λ)` or
  `(τ/(1−η))·λ` is not settled. Appendix A carries no status tag in the paper.
* p. 107, (F.31): a subscript printed `𝒫_{5/2}`, probably `𝒫_{χ_{5/2}}` as in (G.4).
* p. 122, caption of table 4: "E.2 stands for appendix F.2", copied as printed.

Not done: the comparison against every door of `dag/ROUTES.md` §2, hypothesis by hypothesis. What was compared: the route
table of `dag/STATE.md` §4, the Lean of the level-certificate route (`Definitions/Def_RH_Lattice_WeilCohnElkies.lean` and
its sealed theorems), the measure and density doors `RH.NaturalOfMeasure.riemannHypothesis_of_measure`, `…_of_density`, and
the null-window doors `RH.Connections.NullWindow.riemannHypothesis_of_no_null_vector`, `…Wire.…_of_no_critical_null_vector`.

## 1. What the paper proves

A linear program. A functional is a real function `g(t)` on `t ≥ 0` that the planar radial Fourier transform sends to
`−g`; it certifies a gap `T` if `g ≥ 0` on `[T, ∞)` and its value on the vacuum is positive. The results:

* (2.5), section 2.2: the sum rule `g_vac + Σ dₙ g(tₙ) = 0` and the bound it gives. **[Lean]** `gap_of_feasible`.
* Section 2.2, complementary slackness: at the optimum a degeneracy is positive only where the functional vanishes (a
  simple zero at the gap, double zeros beyond). **[paper]**
* (2.15): the vacuum's value is minus the integral of `g` against the Cardy density, `g_vac = −∫ g ρ_C`: the one term
  with no sign is traded for a continuum inside the program. **[paper]**
* Definition 2.5: the class of functionals is defined by three properties (integrable, Fourier-odd, finite Cardy-weighted
  mass), not by a construction; Lemma 2.6: it contains every functional of finite order. **[paper]**
* (2.16), the half-mass condition: a weakly feasible `g` carries at least half of `∫ |g| V` on its negative part.
  **[Lean]** `half_mass` (abstract form). (2.13), `V` has nonnegative Taylor coefficients: **[Lean]** `cardy_coeff_nonneg`.
* Theorem 3 (concentration): every functional, whatever its signs, has an exponentially small fraction of `∫ |g| V` below
  `t = (ξ₁* − ε)c′`; by potential theory on a strip (a harmonic majorant in closed form). **[paper]**
* Theorem 4 (optimality) = half-mass + Theorem 3: no functional of the class certifies a slope above
  `Λ_V = 12π²/(π² + 4 arcsinh² 1)`. Constants: **[Lean]** `sinh_pi_xStar`, `inv_lamV`.
* Theorem 5 (attainment, computer-assisted) and Theorem 2 (a functional that is not of finite order still bounds every
  spectrum; Abel means of the Laguerre series, a positive kernel, Fatou). **[paper]**
* Theorem 7: the zeros of any sequence of functionals that attains the slope follow one density. **[paper]**

Theorems 3, 4 and 7 are statements about the method (what the linear program can prove), not about spectra.

## 2. Applied: the class of far completions and its door

The record's object of the same kind is the photon certificate, sealed 2026-11-05: `RH.Hammer.WeilCohnElkies.WeilMagicP x`
(far cosines `Σ dⱼ cos(τ sⱼ)`, `sⱼ > log x`, and a multiple `c` of the photon profile, lifting the Euler-completed kernel
`Ex x` to a nonnegative function) with its door `riemannHypothesis_of_magicP`; its siblings `WeilMagic`, `WeilMagicD`,
`WeilMagic2`, `WeilMagicE` each fix a shape of the far part. The paper's Definition 2.5 says: define the class by what a
functional does. Done here:

* **[Lean]** `FarCompletion x`: a function `F` of the frequency with, for every level-`x` window `g` of zero pole moment,
  `ĝ² F` integrable on `(0, ∞)` and `∫ ĝ² F = 0` (the sum rule), and `0 ≤ Ex x τ + F τ` for `τ > 0`.
* **[Lean]** `weilForm_eq_lift`: on such a window `weilForm x g = (1/π) ∫ ĝ² (Ex x + F)` (from the sealed
  `weilForm_eq_Kx`, `integral_sq_Ex`).
* **[Lean]** `pfLevel_of_far`: a far completion at level `x > 1` gives `PFLevel x` (the paper's Theorem 2; here it is two
  lines, because the class is defined by integrals against `ĝ²`).
* **[Lean]** **the door** `riemannHypothesis_of_far`: a far completion at every integer level `n ≥ 4` gives Mathlib's
  `RiemannHypothesis` (on the sealed `riemannHypothesis_of_pfLevel_ge_four`). Open input: `Nonempty (FarCompletion n)` for
  `n ≥ 4`, at least RH in strength (it gives RH; whether RH gives it is the duality question of §4).
* **[Lean]** `ofMagicP`: every photon certificate is a far completion (the paper's Lemma 2.6), through `farPart`,
  `farPart_integrable`, `far_mean_zero` (the sealed `spectral_cossum_far`, `photon_reads_pole`). The other four shapes and
  the loop and Ward completions of `STATE.md` §4 are not mapped into the class yet.

The dictionary, each line with its Lean:

| paper | record |
|---|---|
| spectrum `{tₙ, dₙ}`, a positive measure obeying crossing | the spectral measure `ĝ(τ)² dτ` of a level-`x` window |
| the crossing kernels `Ξ_β` (what every spectrum annihilates) | the far cosines `cos(τ s)`, `s > log x` **[sealed]** `spectral_cossum_far` |
| the vacuum, traded for the Cardy continuum (2.15) | the pole, traded for the photon profile **[sealed]** `photon_reads_pole` |
| the class Ā (Definition 2.5) and Lemma 2.6 | **[Lean]** `FarCompletion`, `ofMagicP` |
| the sum rule `⟨𝔪, g⟩ = 0` (8.1) | the field `sumRule`; for a photon certificate **[Lean]** `far_mean_zero` |
| Theorem 2: a member of the class gives the bound | **[Lean]** `pfLevel_of_far`, `riemannHypothesis_of_far` |
| the half-mass condition (2.16) | **[Lean]** `far_half_mass`, `cert_half_mass` |
| complementary slackness (section 2.2) | **[Lean]** `slack` |

## 3. Applied: what every member of the class must satisfy

* **[Lean]** `far_half_mass`: for every far completion at level `x` and every level-`x` window of zero pole moment,
  `∫ ĝ² · (Ex x)₋ ≤ ½ ∫ ĝ² · |F|`. The completion is half negative against every window, and its positive half has to
  cover the kernel's negative part. This is the paper's first step of optimality. `cert_half_mass` is the photon case.
* **[Lean]** `slack`: if a level-`x` window of zero pole moment has `weilForm x g = 0` and a far completion exists at
  level `x`, then `ĝ(τ)² · (Ex x τ + F τ) = 0` for almost every `τ > 0`: the window's transform vanishes wherever the
  lift is positive.
* **[Lean]** `far_budget_ge`: for a photon certificate, at every `τ > 0`, `−(Ex x τ + c · photonK (log x) τ) ≤ Σ |dⱼ|`.
* **[Lean]** `far_budget_chebyshev` (through `continuous_Ex`, `neg_Ex_zero_le`, the sealed `Ex_zero`, `abs_photonK_le`):
  `Σ_{p ≤ x} 2 log p/(√p − 1) − k(0) − 4|c| sinh(log x / 2) ≤ Σ |dⱼ|`. The far cosines pay whatever of the primes'
  coherent sum the photon profile does not cover.

## 4. Wired: slackness into the null-window door (`Bootstrap.lean`, namespace `RH.Bootstrap.NullWire`)

19 theorems, 3 structures; `lake env lean` exit 0, no warnings, every theorem on `[propext, Classical.choice, Quot.sound]`
(`Bootstrap.out`). Uses `Vendor.Nov08.NullWindow`, `Vendor.Whole.Nov10.WireConnes` and the sealed
`riemannHypothesis_of_no_critical_null_vector`, `differentiable_ftOn01`, `archKernel_ge_log_sharp`, `poissonK_le`,
`weilForm_succ_eq`.

The null-window route turns a failure of RH into a critical pair `(n, y*)` (`n ≥ 2`, `n ≤ y* ≤ n + 1`, the fixed form
`W_n` nonnegative on pole-free windows of level `y*` and not beyond) with a null vector: a `g*` with `∫ g*² = 1`,
supported in the window, an `L²` limit of pole-free level-`y*` windows `f_j` with `W_n(f_j) → 0`. Its door asks that no
such vector exists. Slackness says where such a vector's spectral mass can be.

**The door, in the record's terms.** **[Lean]** `riemannHypothesis_of_magicP_at_critical`: **if at every critical pair
`(n, y*)` there is a photon certificate `WeilMagicP y*`, then RH.** Read the other way: if RH fails, the first critical
pair has a nonnegative form and no photon certificate. So RH holds if nonnegativity of the form at a critical pair
always comes with a certificate: a statement about duality for the level kernel, with positivity given. Open input: a
photon certificate at the critical pairs only. It gives RH; whether RH gives it is not known (under RH a critical pair
can only sit at `y* = n + 1`, **[by hand]**, not in Lean).

How it is proved:

* **[Lean]** `Lift n y`: a measurable density `L` on the frequencies, `L ≥ 0` on `τ > 0`, `L ≥ m > 0` from some
  frequency on, and `W_n(g) = (1/π) ∫ ĝ² L` (with `ĝ² L` integrable) for every pole-free window `g` of level `y`.
* **[Lean]** `limit_slack`: if `W_n(f_j) → 0` and the transforms `f̂_j` converge pointwise to `a`, then `a² L = 0` at
  almost every `τ > 0` (the vendored `fatou_real` gives `∫ a² L = 0`). This is the paper's complementary slackness.
* **[Lean]** `cosTransform_eq_zero_of_ae_ray`: for a square-integrable `g` supported in `[−A, A]`, if `ĝ = 0` almost
  everywhere on a ray then `ĝ = 0` everywhere. The entire-ness was already in the record under another name: the sealed
  `RH.ConnesVSQuad.Wire.differentiable_ftOn01` (the transform on `(0, 1]` of an `L²` function is differentiable on `ℂ`).
  Here it is moved to the window by the affine change of variable `w = 2At − A` (`pull`, `memLp_pull`, `expT`,
  `differentiable_expT`, `expT_eq`), the cosine transform is the even part on the real axis (`cos_link`), and Mathlib's
  identity theorem finishes. (Searched before writing: sealed and vendored names with analytic, entire, differentiable,
  Paley, `trigFT`, `ftl2`, `ftOn01`, `lap`; `PinningLemma.lean` is about the prolate ladder, a different object.)
* **[Lean]** `no_null_of_lift`: a lift excludes the null vector. `∫₀^∞ f̂_j² = π ∫ f_j² → π` (the vendored
  `integral_sq_spectral`, with `tendsto_integral_sq_of_l2`); the part beyond `T` is at most `π W_n(f_j)/m → 0` (the
  margin); so `∫₀^T f̂_j² → π`; dominated convergence on `(0, T]` gives `∫₀^T ĝ*² = π`; slackness and the margin give
  `ĝ* = 0` almost everywhere beyond `T`, hence everywhere, hence `0 = π`.
* **[Lean]** **door** `riemannHypothesis_of_lifts`: a lift at every critical pair gives RH.

The bridge from the record's certificates (Tom: "Yes, build it", "Yes, prove it"):

* **[Lean]** `Ex_ge`, `exists_margin`: `Ex x τ ≥ archKernel τ − primeBound x` (the sealed `poissonK_le`), and for every
  `B` there is `T > 0` with `Ex x τ − B ≥ 1` for `τ ≥ T` (the sealed `archKernel_ge_log_sharp`): the margin is free for
  any far part bounded below.
* **[Lean]** `weilForm_eq_of_floor`: inside `[n, n + 1)` the form only sees `⌊y⌋`; at `y = n + 1` the sealed
  `weilForm_succ_eq` gives `W_{n+1} = W_n` on level-`(n+1)` windows.
* **[Lean]** `Lift.ofFar`: a far completion at level `y` (§2) with `W_n = W_y` on level-`y` windows and a measurable far
  part bounded below on `τ > 0` is a lift of `W_n` at level `y`.
* **[Lean]** **door** `riemannHypothesis_of_far_at_critical`: such a far completion at every critical pair gives RH.
* **[Lean]** `continuous_farPart`, `farPart_ge`: the far part of a photon certificate is continuous in the frequency and
  bounded below by `−(Σ|dⱼ| + 4|c| sinh(log x/2))`, so a photon certificate is such a far completion.

**Approximate certificates are enough (Tom: "thats fine keep going").**

* **[Lean]** `ApproxLift n y`: for every `ε > 0` a measurable density `L ε` representing `W_n` on pole-free windows of
  level `y`, at least `−ε` on `τ > 0`, with one margin `L ε τ ≥ m > 0` for `τ ≥ T` for all `ε`.
* **[Lean]** `no_null_of_approxLift` (the core theorem; `no_null_of_lift` is now its corollary through `Lift.toApprox`):
  with `ε = m/2` the margin keeps at least `π/2` of the windows' spectral mass on `(0, T]`; for every `ε`, Fatou on
  `ĝ*²(L ε + ε)` bounds the null vector's spectral mass beyond `T` by `2επ/m`; so it is zero there, the transform
  vanishes almost everywhere on a ray, hence everywhere, against the `π/2`.
* **[Lean]** **door** `riemannHypothesis_of_approxLifts`; `ApproxFar y` (for every `ε > 0` a measurable far part `F ε`
  with the sum rule, `Ex y + F ε ≥ −ε`, and `F ε ≥ −B` with one `B`), `ApproxLift.ofFar`, and the **door**
  `riemannHypothesis_of_approx_far_at_critical`.

Open input as it now stands: at each critical pair, `ε`-certificates for every `ε > 0` whose far parts are bounded
below by one constant. Positivity `PosAt n y*` is what one expects to give `ε`-certificates for each `ε` (duality without
attainment, **[reading]**, not in Lean and not proved by hand here); the content left is the uniform bound: if RH
fails, at the first critical pair the far parts of any `ε`-certificates are unbounded below as `ε → 0`.

What this changes: the level-certificate doors (`riemannHypothesis_of_magicP`, `riemannHypothesis_of_far`) ask for a
completion at every level. This door asks for one only at the critical pairs, where positivity `PosAt n y*` is a
hypothesis one may use in building it. Earlier versions of this section (commits `a2b3ad195`, `a0e2c2af1`) had a
"strict lift" with a clause "positive almost everywhere"; that clause is gone: the transform's analyticity replaces it.

## 4b. Other steps this opens, with what each needs
* **Duality.** The paper leaves open whether its program and the numerical one have the same value (section 2.6). Here:
  does `PFLevel x` give a far completion at level `x`? By the step above a bounded far completion gives strict
  positivity, so the question is about levels where the form is positive with no null vector. Not tested.
* **The paper's second step.** Theorem 3 (a bound on every functional from analyticity in a strip) has no counterpart
  here. Its counterpart would bound what far completions can do: a statement about the method, like `LIVE_PROOF.md` §8.
* **Theorem 7** (zeros of near-optimal functionals follow one law, by compactness of subharmonic profiles) has the shape
  of the open input `hconv` of the Connes–van Suijlekom row (ground states' transforms converge to `Ξ`), but it gives a
  density of zeros, not convergence of functions. **[reading]**, not tested.

## 4c. Duality: the fold of the paper's slits is the Frobenius swap at 2 (`RH.Bootstrap.Duality`, and `Paper.lean`)

Tom: "we tried duality but it failed for one use case maybe for this one"; "we use a lot of reflection, perfect squares,
ward, phi feilds, the hawking entroyp"; "the duality can come from the frobieus swap we see above 2, reflection".

**Looked up first.** Sealed `Vendor/Whole/Nov16/HawkingPage.lean`: `kw_duality` (`t ↦ (t + 1)/(t − 1)`,
`sinh τ · sinh τ* = 1`), `yRung`, `dualRung`, `dualRung_involutive`, `duality_preserving_refutes_rh` (the use that failed:
the duality read in `t = √(D − 1)` does not carry rung definiteness), `rungDefinite_reflect` (`D ↦ 4 − D` does),
`twist_dual_rung` (hawking_page `NOTES.md`: the twist exchanges the two horizons, the record's sheet swap). Sealed
`RH.KerrComplexTime.sheet_swap_horizons`, `RH.SheetSwap` (the swap `√5 ↦ −√5`), `frobenius_two_swaps_vendored`
(Frobenius at 2 on the `ζ₅` periods). Intake `thesis_holonomy/HorizonWindow.lean` (another session's):
`hecke_factor_split`, `horizons_coincide_iff` (`‖p^{−s}‖ = ‖p^{s−1}‖ ↔ Re s = ½`), `rungTemp D = 2^{D/4} + 2^{1−D/4}`,
`rh_iff_window_rungs`. Sealed `RH.PhotonRenorm.heckePoly`, `photonPoly`, `ward`, `ward_two`, `heckePoly_two`
(`1 + 2T² = (1 − T)(1 − 2T) + 3T`), `RH.WardSpectral.ward_identity`. Receipt `2026-11-16_ward_completion` (the Ward
counterterm as a far completion: STATE says H1 and H2 negative). Not found in the indexes under those words: phi fields,
entropy (no statement name contains them); not searched under other names.

**The fold.** The paper's uniformizing map (Lemma 6.3) on the real line is `e^{2πb(z)} = (z − 1)/(z(z + 1))` (`unif`).
* **[Lean, `Paper.lean`]** `unif_fold`: it takes the same value at `z` and at `z* = (z + 1)/(z − 1)` (`foldMap`): the two
  lips of a slit. `foldMap_involutive`; `foldMap_fixed_iff`: the fixed points are `1 ± √2`, the tips; `unif_tip`, `b_tip`:
  `b(1 + √2) = −x₁*`; `exp_pi_xStar`: `e^{πx₁*} = 1 + √2`.
* **[Lean]** `foldMap_eq_swap`: `z* = 1 + 2/(z − 1)`. In `α = z − 1` the fold is `α ↦ 2/α`: the exchange of the two roots
  `α`, `β = 2/α` of a Hecke factor `1 − (α + β)t + 2t²` at the prime 2. `unif_mul_fold`: `e^{−2πb} = z · z*`;
  `inv_unif_hecke`: that is the factor at `t = −1`, `(1 + α)(1 + β)`.
* **[Lean]** `fold_rpow`: with `α = 2^s` the fold is `s ↦ 1 − s`; `tip_rpow`: the tip is `s = ½`.
* **[Lean]** `unifC_circle`: on the fixed circle `|z − 1|² = 2` (where the fold is complex conjugation, the line
  `Re s = ½`) `e^{2πb} = 1/|z|²`: a perfect square. `normSq_circle`: `|1 + √2e^{iθ}|² = 3 + 2√2 cos θ`;
  `circle_in_gap`: `|log|z|²| ≤ 2πx₁*`. So real `s` is the slit, `s ↔ 1 − s` its two lips, `s = ½` the tip, and the
  critical line is the gap `|b| ≤ x₁*` between the tips. (The converse, that only `Re s = ½` lands in the gap, is the
  intake `horizons_coincide_iff`; not proved again.)
* **[Lean]** `inv_unif_temp`: at `z = 1 − 2^{D/4}`, `e^{−2πb} = 3 − (2^{D/4} + 2^{1−D/4})`, the Hawking–Page temperature
  `3` minus the rung's temperature (`rungTemp D` of the intake `HorizonWindow`). **[by hand]**, with the intake
  `window_iff`: the rungs `0 < D < 4`, `D ≠ 2` are the open slit `b > x₁*`, `D ↔ 4 − D` its lips, `D = 2` the tip, the
  photon rung `D = 4` at `b = ∞`; so `rh_iff_window_rungs` reads "every rung on the open slit is definite". Not composed
  in Lean (`HorizonWindow.lean` is an intake file, not a module).

**Against the record's duality (`Bootstrap.lean`, `RH.Bootstrap.Duality`).**
* **[Lean]** `unif_eq_yRung_mul`: with `z = √(D − 1)`, `e^{2πb} = y_D · y_{D*}` (sealed `yRung`, `dualRung`).
  `dualRung_selfDual`: the self-dual rung is `D = 4 + 2√2`; `sinh_selfDual`; `yRung_selfDual_sq`: it sits at the tip,
  `y² = e^{−2 arcsinh 1}`.
* **[Lean]** `fold_frobenius`: in the coordinate `z = 1 + 2^{D/4}` the same fold is `D ↦ 4 − D`;
  `rungDefinite_of_fold` (on the sealed `rungDefinite_reflect`): there the fold carries rung definiteness. So the fold
  is one map with two readings: in `t = √(D − 1)` it is the duality that failed (`duality_preserving_refutes_rh`), in
  `α = 2^{D/4}` it is the reflection. This is a restatement of the sealed reflection; it adds no door.

**In the certificate kernel.** `Ex x τ = archKernel τ + Σ_{p ≤ x} log p · (1 − poissonK(1/√p, τ log p))` (sealed).
* **[Lean]** `poissonK_inv`, `poissonK_prime_range`, `poissonK_prime_pi`, `poissonK_prime_zero`: for `p > 1`,
  `y_{p+1} ≤ poissonK(1/√p, θ) ≤ (√p + 1)/(√p − 1)`, the ends at `θ = π` and `θ = 0`: the Boltzmann variable of rung
  `p + 1` and the dual of `√p` under `kw_duality`. (The bound `primeBound` of §4 is the upper end.)
* **[Lean]** `poissonK_two`, `poissonK_two_gap`: `poissonK(1/√2, θ) = 1/(3 − 2√2 cos θ) = 1/|1 − √2e^{iθ}|²`, and
  `|log poissonK(1/√2, θ)| ≤ 2 arcsinh 1 = 2πx₁*`: **the prime 2 of `Ex` is the paper's uniformizing variable on the
  fixed circle, and sweeps exactly the gap between the paper's two tips.**
* **[Lean]** `cpow_crit`, `ward_algebra`, `euler_term_ward`, `Ex_eq_ward`: at `s = ½ + iτ`,
  `1 − poissonK(1/√p, τ log p) = 1/ward 2 p s` (sealed `ward a p = photonPoly p / heckePoly a p`), so
  `Ex x τ = archKernel τ + Σ_{p ≤ x} log p · Re(1/ward 2 p (½ + iτ))`: each prime enters as the Hecke polynomial of
  eigenvalue 2 over the photon polynomial.

**What this does not do.** No door is added and no door's open input is smaller: the open input of §4 (`ε`-certificates
at the critical pairs) stands. The paper's extremal functional lives on the slit strip of *its* kernel; nothing here
transports it to a far part for `Ex`. What is new is the dictionary: the paper's fold, tips and gap are the record's
swap of the two roots at 2, the point `s = ½`, and the critical line; each prime's Poisson kernel is
`(1 − 1/p)/|1 − p^{−s}|²` on that line, a perfect square in the denominator (**[by hand]** from the sealed definition;
in Lean only at `p = 2`, in the real form of `poissonK_two`). **[reading]** A far part built as a sum over the fold's orbits (a function
of `e^{−2πb}`, so invariant under the swap) is the shape the paper's functional has; whether such a function can satisfy
the sum rule of `FarCompletion` is not tested.

## 4d. The black-hole side: Kerr in every Euler factor, the spectral curve, the zeros in the gap (`RH.Bootstrap.Kerr`)

Tom: "the paper is rich in black hole phsyics … we litterally call reimena the kerr extreamal or near extreamal things
is there not other places to apply this it should be everywhere"; "you may want to read parts of it again for context".

**Read again:** the paper's sections 1, 2.4–2.5, 4.1–4.6, 6.5–6.6, 11.2 in `paper/` (BTZ threshold, Cardy continuum, the
sheets and the quarter-turn, the spectral curve, the strip, the extremal potential). **Looked up:** the sealed
`RH.KerrComplexTime` (54 statements: `rp`, `rm`, `kp`, `km`, `omp`, `D`, `rp_sq_add`, `foldKerr_horizons`,
`foldKerr_touch`, `kappa_sq_add_omega_sq`, `complex_surface_gravity`, `btz_two_horizons`, `rh_iff_corner`), sealed
`RH.KerrModeMap` (`omega`, `hecke_eq_cos`, `omega_real_iff`) and its door
`RH.KerrModeMap.Wire.riemannHypothesis_of_hecke_bound`, sealed `RH.KerrSuperradiance`, `RH.FlipTemperature`
(`rung_temps`, `rung_temp_tendsto_extremal`), `RH.Thesis.Throat`; STATE's "Kerr / scattering" row and the orbital
finding (`2026-11-15_kerr_orbital_235` and its reruns). The Poisson kernel of `Ex` was not tied to a Kerr black hole
anywhere in the build or intake (searched `poissonK` against `rp`, `rm`, `horizon`, `rung`).

**Every Euler factor is a Kerr black hole.** Sealed: rung `D` is the Kerr black hole `M = D/4`, `a = √(D − 1)/2`,
`r₋ = ½`, `r₊ = (D − 1)/2`.
* **[Lean]** `kerr_poisson`: for any `0 < a < M`, `poissonK(a/r₊, θ) = √(M² − a²)/(M − a cos θ)`.
  `kerr_one_sub_poisson`: `1 − poissonK = (r₋ − a cos θ)/(M − a cos θ)`. `kerr_term_neg_iff`: it is negative exactly
  when `r₋ < a cos θ`. `kerr_poisson_kappa`: `poissonK = κ₊/(1/(2r₊) − Ω₊ cos θ)`, with `1/(2r₊) = |κ₊ + iΩ₊|` (sealed
  `kappa_sq_add_omega_sq`).
* **[Lean]** `rung_D`, `rung_horizons`, `rung_subextremal`: at rung `p + 1`, `M = (p + 1)/4`, `a = √p/2`,
  `√(M² − a²) = (p − 1)/4`, `r₊ = p/2`, `r₋ = ½`, and `a < M` is `2√p < p + 1`. The radius is `a/r₊ = 1/√p`.
* **[Lean]** `euler_term_kerr`, `Ex_eq_kerr`: the term of the prime `p` in the certificate kernel is
  `log p · (r₋ − a cos θ)/(M − a cos θ)` at `θ = τ log p`, for the Kerr black hole of rung `p + 1`.
  `euler_term_eigen`: in the eigenvalue `e = 2√p cos θ` it is `(2 − e)/(p + 1 − e)`. Three scales of the same hole:
  the photon's eigenvalue `p + 1 = 4M` (the pole), the Ramanujan bound `2√p = 4a` (the range of `e`), the sign change
  `2 = 4r₋`. Extremality `a = M` is `p = 1`: the factor disappears. **[reading]** `M − a cos θ` over `√(M² − a²)` is
  Kepler's radius over the semi-minor axis for an ellipse of semi-major axis `M` and focal distance `a`.
* **[Lean]** `poissonK_two_btz`: `poissonK(1/√2, π/4) = 1`: the prime 2 changes sign at `θ = π/4`, which is the paper's
  `b = 0`, the BTZ threshold. In `Paper.lean`: `unifC_I` (`e^{2πb} = 1` at `z = i`), `quarterTurnC_I` (`z = i` is the
  fixed point of the Fourier quarter-turn), `btz_gaussian_prime` (`z = i` is `α = −1 + i`, `|α|² = 2`,
  `(−1 + i)(−1 − i) = 2`: the prime above 2). The prime-2 term of `Ex` is negative exactly for `0 < b ≤ x₁*`, which in
  the paper is the lobe interval, where its optimal functional is negative and carries the half mass (2.16).
  **[reading]** for that last sentence: the two negative regions are the same interval of `b`; no theorem links the
  paper's functional to `Ex`.

**The paper's landmarks at the place 2**, in the Hecke value `e = α + 2/α` with `e^{−2πb} = 3 − e` (twisted sign, as in
`Ex`): photon / Hawking–Page `e = 3` (`b = +∞`); the band (slit) `2√2 < e < 3`, the rungs `0 < D < 4`; tip `e = 2√2`,
the rung `D = 2`, extremal Kerr, the critical line's end; the gap `|e| ≤ 2√2`, the critical line; BTZ threshold
`e = 2` (`b = 0`); the CM point `e = 0` where `e^{−2πb} = 3`, the Ward gap of the sealed `heckePoly_two`; the vacuum
`e = 4` (`e^{−2πb} = −1`, `b = ±i/2`; `unif_vacuum`), the image of the tip under `z ↦ 1/z` (`vacuum_inv_tip`).
**[by hand]** except where a Lean name is given.

**The Fourier transform and the spectral curve (`Paper.lean`).**
* **[Lean]** `quarterTurn_eq_neg_fold`: the paper's quarter-turn `R(z) = (1 + z)/(1 − z)` (its Fourier transform on
  sheets) is minus the fold. `quarterTurn_sq`: `R² = −1/z`. `unif_neg`: `z ↦ −z` exchanges position and momentum,
  `e^{2πb(−z)} = e^{2πp(z)}`. `unif_quarterTurn`: `b ∘ R = −p`.
* **[Lean]** `spectral_curve`: with `u = e^{2πb(z)}`, `v = e^{2πb(−z)}`, `(u + 1/u)/2 + (v + 1/v)/2 = 2`: the paper's
  Result H2, `cosh 2πp + cosh 2πb = 2`, as an identity of its uniformization (the paper reaches the curve from four
  hypotheses; the identity is algebra).
* **[Lean, `Bootstrap.lean`]** `spectral_curve_kw`: for `t > 1` the same left side is `2 sinh τ sinh τ*`, which is `2`
  by the sealed `kw_duality`. **The paper's spectral curve is the record's duality relation `sinh τ · sinh τ* = 1`**,
  with `b = −(τ + τ*)/(2π)` and `p = i/2 + (τ* − τ)/(2π)` (**[by hand]** for the two formulas; `e^τ = t = √(r₊/r₋)`).
  In the record's maps on `t`: the duality is the fold, the twist `t ↦ 1/t` (the exchange of the horizons) is `−R²`,
  and the Fourier quarter-turn is the duality after the twist (**[by hand]**).

**The door.** Sealed `riemannHypothesis_of_hecke_bound`: RH if at each zero the Hecke value at some `ℓ > 1` is real and
at most `2√ℓ` in absolute value.
* **[Lean]** `slitVar ρ = 3 − (2^ρ + 2^{1−ρ})` (the paper's `e^{−2πb}` at the place 2); `exp_two_arsinh`;
  **`riemannHypothesis_of_zeros_in_gap`**: if at every nontrivial zero `slitVar ρ` is real and lies in
  `[e^{−2πx₁*}, e^{2πx₁*}]`, RH holds. **`rh_iff_zeros_in_gap`**: RH iff every zero is in the gap between the paper's
  slits. Open input: that statement, which is RH. It is the sealed door at `ℓ = 2` in the paper's coordinate, not a
  smaller hypothesis.

**Not matched.** `RH.KerrSuperradiance` (`Superradiant`, `flux_neg_iff`): the sign condition `r₋ < a cos θ` is
`a/r₊ < cos θ`, not of the form `0 < ω < mΩ`; no link made. `RH.Thesis.Throat`, `btz_two_horizons`: not compared.
The paper's Theorem 3 (potential theory on the slit strip) and its extremal potential `U` have no counterpart in Lean
here. The Cardy density and the half-mass condition of the paper are in `Paper.lean` only as §5 says.

**Prime-power far parts (Tom: "this is a good direction").** A far part invariant under the swap at a prime is a
cosine series in `kτ log p`; its harmonics with `p^k > x` are far frequencies of `WeilMagicP`. Earlier runs of far
completions, by receipt: `2026-11-07_rung_two_magic` (negative), `2026-11-08_level_three_block` (positive),
`2026-11-08_magic_transport_untapered` (negative), `2026-11-11_qi_four_magic` (inconclusive), `2026-11-11_qi_four_magicW`,
`2026-11-12_qi_five_magicW` (positive), `2026-11-12_qi_six_magicW` (inconclusive), `2026-11-16_qi_six_budget`
(positive), `2026-11-16_qi_six_shrink` (inconclusive), `2026-11-12_odd_prime_two_cert` (positive: the prime 2 alone,
odd sector, level 11/5), `2026-11-14_step_domination`, `2026-11-14_step_domination_v2` (NEG),
`2026-11-16_ward_completion` (inconclusive), `2026-11-01_widen_budget`. Read from `compute/INDEX.md` by its questions
only; the receipt folders were not opened, so whether any of them restricted its far frequencies to `k log p` is not
checked. No run made.

## 4e. The held certificates applied (`Bootstrap.lean`, Part 8 and the end of `RH.Bootstrap.Kerr`)

Tom: "I just think you could look around and apply what you have more.. certs at this point.. we have it" (in place of a
new run: no run was proposed or made).

**What the record holds, looked up:** photon-free positivity on the whole band `(1, 7/2]`
(sealed `RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves`; level 3 also `pfLevel_three_kernel`); the step at `n` is
`PFLevel (n + 1)` (sealed `widen_core_iff`), open from `n = 3` (`widen_core_ge_three`); a failure of a step gives a
critical level, a null vector and its approximating windows (vendored `null_vector_of_failure_vendored`); the sealed
`RH.Connections.Wire.riemannHypothesis_of_mixed_steps` (at each `n ≥ 3` with `PFLevel n`, one of four kinds of step
certificate: shell cross bound, stationary positivity, loop completion, `WeilMagicP (n + 1)`); sealed
`pfLevel_of_magicP`. `2026-11-16_band_level_four` (the band certificate pushed to level 4) is another session's
registered proposal with no result; not touched.

* **[Lean]** `pfLevel_succ_of_critical_approxLifts`: for `n ≥ 2` with `PFLevel n`, approximate lifts at the critical
  levels `y* ∈ [n, n + 1]` of `W_n` give `PFLevel (n + 1)`. The step-by-step form of §4's door.
* **[Lean]** `critical_ge_seven_halves`: with the band certificate, a critical pair of a step `n ≥ 3` has `y* ≥ 7/2`.
* **[Lean]** door **`riemannHypothesis_of_steps_or_critical`**: for every `n ≥ 3` with `PFLevel n`, either
  `PFLevel (n + 1)` (by any of the record's step certificates) or approximate far completions at the step's critical
  levels, which lie in `[max(n, 7/2), n + 1]`. Levels up to `7/2` are the sealed band certificate; the pairs with
  `n = 2` and those of `n = 3` below `7/2` are gone from the hypothesis.
* **[Lean]** door `riemannHypothesis_of_magicP_or_critical`: the same with a photon certificate `WeilMagicP (n + 1)` as
  the other option.
* **[Lean]** `Ex_neg_inside_horizon`: where the archimedean kernel is nonnegative, `Ex x τ < 0` forces some prime
  `p ≤ x` with `1/√p < cos(τ log p)` (`r₋ < a cos θ` for the Kerr black hole of rung `p + 1`). So a far part is needed
  only at frequencies inside some prime's inner-horizon window, `|τ log p| < arccos(1/√p)` modulo `2π`; at `p = 2` that
  is within `π/4`, the BTZ side.
* **[Lean]** door `riemannHypothesis_of_zeros_in_kerr_range`: the sealed `riemannHypothesis_of_hecke_bound` in Kerr
  variables at any `ℓ > 1`: at each zero, `ℓ + 1 − (ℓ^ρ + ℓ^{1−ρ})` (four times `M − a cos θ` on rung `ℓ + 1`) real and
  between `(√ℓ − 1)²` and `(√ℓ + 1)²`.

**Open input now:** at each step `n ≥ 3` that no other certificate takes, `ε`-certificates (far parts bounded below by
one constant) at the critical levels in `[max(n, 7/2), n + 1]` only. The first is the step `3 → 4` with
`y* ∈ [7/2, 4]`. Still at least RH-strength taken over all steps; no certificate was produced.

## 4f. The step 3 → 4: Wilson loops of 2 and 3, and the flip (`StepThree.lean`, `RH.Bootstrap.StepThree`)

Tom: "I think is just the wilson loop under 3"; "and some flipping I guess".

**Looked up:** sealed `RH.Sections.loopKernel`, `Ex_loops`, `Ex_eq_archKernel_sub_loopKernel`, `pfLevel_of_loop_completion`
(from `plans_2026-11-15/wilson_cycles/`); sealed `RH.HornWick.Wick.contKernel`, `flipKernel = (π/2)/cosh(πτ)`,
`weilForm_wick`, `flipForm_nonneg`; sealed `RH.ZQSwitch.MagicMap.flip_decouple`, `flip_decouple_three`, `flip_pairing`;
vendored `RH.HornWick.Arch.archKernel_split`; receipt `2026-11-01_widen_budget` (level gaps `λ(2) = 0.547`,
`λ(3) = 9.451e−4`, "far smaller beyond"; `λ(4)` not converged there). `StepThree.lean`: 7 theorems, `lake env lean` exit 0,
standard axioms (`StepThree.out`), on the sealed `Vendor.Whole.Nov16.Bootstrap`.

* **[Lean]** `primes_low`, `Ex_low`, `Ex_eq_three`: at every level `3 ≤ y < 5` the certificate kernel is one function,
  `archKernel τ + log 2 · (2 − e₂)/(3 − e₂) + log 3 · (2 − e₃)/(4 − e₃)`, `e_p = 2√p cos(τ log p)`: two primes, the Kerr
  black holes of rungs 3 and 4 (the prime 3 is the photon rung). The steps `3 → 4` and `4 → 5` have their critical
  levels in this range.
* **[Lean]** `Ex_low_wick`: `Ex y τ = contKernel τ − flipKernel τ − 2 · loopKernel 3 τ` there: the continuous kernel,
  minus the flip, minus the Wilson loops of the primes up to 3. This is the sentence above as an identity.
* **[Lean]** `flip_decouple_four`: on photon-free windows of level 4 the flip pairing is at most `(2 log 4/20)‖g‖²`
  (about `0.139‖g‖²`), with photon multiple `c = 1/5`. With the sealed level-3 bound `(2 log 3/25)‖g‖²` (about `0.088`)
  and the receipt's gap `λ(3) = 9.451e−4`: the flip's bound is about a hundred times the level gap, so the flip cannot
  be dropped by its bound at these levels; it has to stay in the kernel (it is inside `Ex` through `archKernel`).
  **[reading]** for the comparison: the bound is from Lean, the gap from the receipt.
* **[Lean]** doors for the step: **`pfLevel_four_of_wilson_loops`**: weights on the loops of 2 beyond the level
  (`(k + 3) log 2`: the powers 8, 16, …) and of 3 (`(k + 2) log 3`: 9, 27, …), any signs, and a multiple of the photon
  kernel, with `Ex 3 τ + Σ a_k cos((k + 3)τ log 2) + Σ b_k cos((k + 2)τ log 3) + c · photonK(log 4, τ) ≥ 0` on `τ > 0`,
  give `PFLevel 4`; **`widen_three_of_wilson_loops`**: the same gives the widening step at `n = 3`, the first instance
  of the open `RH.Stitch.TransferStep.widen_core_ge_three`.

**The flip of the watcher (Tom: screenshots of `dag/viewer/kerr.html`, "in the watcher").** The page (another
session's illustration, `scripts/kerrview.py`) draws the rung-3 Kerr black hole (`M = ¾`, `a = √2/2`, `r₋ = ½`, `r₊ = 1`)
inside the fcc shells of radii `1, √2, √3, 2` (12, 6, 24, 12 points: sealed `Thermo47.theta_D3_2/4/6/8`) and the flip
`r ↦ 2M − r = 3/2 − r`, with flipped radii `0.500, 0.086, −0.232, −0.500`. In my dictionary the rung-3 black hole is the
prime 2 (rung `p + 1`). Six more theorems in `StepThree.lean` (13 in all, standard axioms):
* **[Lean]** `euler_term_shell`, `abs_shell_le`: in the radius `r = √p cos θ` the term of the prime `p` is
  `(1 − r)/((p + 1)/2 − r)` with `|r| ≤ √p`: it lives inside the shell of radius `√p`, vanishes on the first shell
  `r = 1` (for every prime), and has its pole at `r = (p + 1)/2`.
* **[Lean]** `euler_two_flip`: at `p = 2` the term is `(r₊ − r)/(r₊ + r₋ − r)` for the rung-3 black hole: the
  denominator is the watcher's flip of `r`. `inv_poissonK_two_flip`: `1/poissonK(1/√2, θ) = 2(3/2 − r)`: the modular
  bootstrap's variable `e^{−2πb}` at the place 2 is twice the flipped radius.
* **[Lean]** `flip_shells`: the flip sends the first shell to `r₋` (twice it is `1`, the BTZ threshold), the second shell
  to `e^{−2 arcsinh 1}/2` (the tip; the page's `0.086`), the fourth shell to `−r₋` (twice it is `−1`, the vacuum).
* **[Lean]** `Ex_low_shells`: for `3 ≤ y < 5`,
  `Ex y τ = archKernel τ + log 2 · (1 − r₂)/(3/2 − r₂) + log 3 · (1 − r₃)/(2 − r₃)`, `r₂` inside the second shell and
  `r₃` inside the third; the pole of the prime 3 is the fourth shell `r = 2`.
So the page's four shells are, for the kernel of the open step: 1, where both primes' terms vanish; 2, the edge of the
prime 2; 3, the edge of the prime 3; 4, the pole of the prime 3. **[reading]** for that sentence as a description of the
picture; the page's third flipped radius `−0.232 = 3/2 − √3` has no statement here. The archimedean flip
(`flipKernel`) of the item above is a different object from this flip; both are in the kernel.

**The flip tested (Tom: the watcher's "Where the two ergospheres touch": "the intake notes record that the involution
has not been tested against any RH statement").** Looked up: sealed `RH.KerrComplexTime.ergo_mirror`, `ergo_touch`
(`a cosh y = M`, `y = ½ log(r₊/r₋)`), `foldKerr_touch`, `rp_add_rm`, `D_sq`; sealed `RH.KerrModeMap.omega_photon`
(`ω(1) = −i/2`). Nine more theorems in `StepThree.lean` (22 in all, standard axioms), with `ρ = a cos θ`:
* **[Lean]** `kerr_one_add_poisson`, `kerr_flip_term`, `kerr_flipped_term_pos`: the kernel's term is
  `(r₋ − ρ)/(M − ρ) = 1 − poissonK`; taken at the flipped radius `r₊ + r₋ − ρ` it is `(r₊ − ρ)/(M − ρ) = 1 + poissonK`:
  **the flip exchanges the horizons in the numerator**, and the flipped term is positive where the kernel's own term
  changes sign.
* **[Lean]** `kerr_poisson_twist`: `poissonK(θ) · poissonK(θ + π) = (M² − a²)/(M² − a² cos²θ)`: the square of the
  horizon half-gap over the half-gap of the two ergosurfaces `M ± √(M² − a² cos²θ)` of `ergo_mirror` at the angle `θ`.
* **[Lean]** `rung_touch`, `euler_pole_at_touch`: for the rung of a prime, `a cosh(½ log p) = M`; at the touching angle
  the term's denominator `M − a cos θ` is `0` and its numerator is `−(p − 1)/4`: **the pole of each prime's term is the
  point where the ergospheres touch.**
* **[Lean]** `touch_is_photon`: at `s = 1` the angle of the prime `ℓ` is `ω(1) log ℓ = −i · ½ log ℓ`: the pole of `ζ`
  puts every prime at its touching angle at once.
* **[Lean]** `flip_is_half_period`: `e^{−2π(b + i/2)} = −e^{−2πb}`: the flip changes the sign of `M − a cos θ`, which at
  the place 2 is `e^{−2πb}/4`, so in the bootstrap strip it is the shift by `i/2`: the real axis (gap and slits) goes to
  the edge through the vacuum. (**[by hand]** for "which at the place 2 is `e^{−2πb}/4`": `inv_poissonK_two_flip`.)
* **[Lean]** `kerr_range_flip_disjoint`: a value in the range `[(√ℓ − 1)², (√ℓ + 1)²]` in which
  `riemannHypothesis_of_zeros_in_kerr_range` puts the zeros goes to its negative, outside the range: **the flip is not
  a symmetry of the zero condition** (the reflection `s ↦ 1 − s` is; it fixes `ℓ^s + ℓ^{1−s}`). The flip's one fixed
  value `M − a cos θ = 0` is `s ∈ {0, 1}`, not a zero.
So the result of the test: the flip does not carry the RH condition to itself; what it fixes is the pole. It turns the
kernel's sign-changing terms into positive ones (`1 + poissonK`), which is `Ex ↦ Ex + 2 Σ log p · poissonK`; no
certificate follows from that here.

**Open input:** finitely many weights `a_k`, `b_k` and one `c` making that one explicit function of `τ` nonnegative.
Whether such weights exist with loop frequencies only is not known here: no run was made. The earlier certificate runs
(§4d list) used free far frequencies; `2026-11-16_band_level_four` (another session's) attacks the same step by the band
certificate.

## 4g. Winding and dimension; the prime as a frequency (`Winding.lean`, `RH.Bootstrap.Winding`)

Tom: "could the increase in dimension be like winding number around a torus"; "and primes you can't fold or flips them
with the torus so its like its frequency"; "or its the frequency of the torus involution the prime is the energy level
of the torus, the blackhol the temperature"; a screenshot of the watcher ("rung D = 8.0", "the cycle winds 2 times round
the loop", "The torus: the loop carried round the axis, and a cycle wound on it").

**Looked up:** sealed `RH.Sections.Ex_loops` (the kernel's loop sum, each prime and each number of turns one cosine),
`RH.IharaKM.cycle_expansion`, `RH.Sections.eulerDet_cycle_expansion`; sealed `RH.KerrComplexTime.kappa_ratio`,
`foldKerr_ratio`, `foldKerr_touch`; the intake `rungTemp D = 2^{D/4} + 2^{1−D/4}` (corner line `Re w = D/4`). No statement
name in the indexes contains "torus" or "winding" (the 484 hits of "wind" are "window"). `Winding.lean`: 7 theorems,
`lake env lean` exit 0, standard axioms (`Winding.out`), on the sealed `Vendor.Whole.Nov16.Bootstrap`.

* **[Lean]** `winding_mul`: `(p^{−w})^k = p^{−w'}` with `w = D/4 + iτ`, `w' = (kD)/4 + i·kτ`: **`k` windings on rung `D`
  are one winding on rung `kD`**, at `k` times the height. From the photon rung 4, two windings are rung 8 (the page's
  slider); from the critical line (rung 2), `k` windings are rung `2k`, so the lattice rungs 8, 16, 24 are windings
  4, 8, 12 of the critical line.
* **[Lean]** `winding_rung`: for a prime `p ≥ 2` the term of the kernel's loop sum, `p^{−k/2} cos(kτ log p)` (sealed
  `Ex_loops`), is `Re p^{−w}` at `w = (2k)/4 + i·kτ`: the kernel's loops, winding by winding, are the first loops of the
  rungs `2, 4, 6, 8, …`.
* **[Lean]** `loop_boltzmann`: the weight is `(1/√p)^k = e^{−½ · k log p}`: a Boltzmann factor with energy `k log p`,
  the `k`-th level of a mode of frequency `log p`, at inverse temperature `½` (on rung `D`: `D/4`). **[reading]** "the
  prime is the energy level, the black hole the temperature": the energy unit is `log p`, the inverse temperature is the
  rung's `D/4`.
* **[Lean]** `prime_is_kappa_ratio`: for the Kerr black hole of the rung of `p`, `κ₋/κ₊ = p`: the frequency `log p` is
  the logarithm of the ratio of its two surface gravities. `winding_touch`: `k · ½ log p = ½ log(p^k)`: `k` windings reach
  the touching angle of the level `p^k`, where the prime power enters the prime side.
* **[Lean]** `prime_not_winding`: a prime is not `m^k` with `k ≥ 2`: its loop is not a multiple winding of a shorter
  loop. `poissonK_neg`: the kernel is even in the angle; the fold and the twist act on the angle `θ = τ log p`, not on
  the frequency `log p`.

**The two dictionaries reconciled, and doors (Tom: "reconcile the two dictionaries and wire it into a door.. yangmills
/Users/tomblackburn/Developer/new-physics/ym_gap has it").** Read end to end, in the other repository (nothing written
there, nothing copied): `ym_gap/YMGap/WindingCopies.lean` at its commit `ac3d2eef9` (196 lines; Lean `v4.32.0`, not this
pin): for a finite spectrum of nonnegative eigenvalues with `Z n = Σ λ_iⁿ`, `k` copies have `(Z n)^k` (`copies_trace`),
`k` copies with the cyclic swap have `Z(kn)`, winding number `k` (`winding_trace`), their difference is the sum over the
configurations the swap moves (`copies_sub_winding`, `winding_le_copies`), a prime winding has no folds (`prime_no_fold`),
and the flips of 2, 3, 4 copies (`flip_two/three/four`). Its header says the reading of the dimensions as winding
numbers is a proposal. Not read: the rest of `ym_gap` (`TraceConcentration.lean`, which defines `Spectrum`, is used by
that file and was not opened). Looked up here: sealed `RH.WiringPass.riemannHypothesis_of_prime_power_levels`
(`PFLevel (p^k + 1)` at every prime power, with the free steps), sealed `riemannHypothesis_of_hecke_bound`,
`RH.Counting.D.rh_iff_strip`; no door on power sums or all windings was found (searched "hecke_bound", "power_sum",
"tensor", "dickson"). Twelve more theorems in `Winding.lean` (19 in all, standard axioms):
* **[Lean]** `kerrRung p D = 1 + p^{D/2}`; `kerrRung_two` (`= p + 1` on the critical line); **`kerrRung_pow`**:
  `kerrRung (p^k) D = kerrRung p (kD)`: **the level `p^k` on rung `D` is the level `p` on rung `kD`**: the two
  dictionaries are one map. `kerrRung_winding`: `k` windings of the critical line at `p` are the rung `p^k + 1`.
  `euler_term_rung`: on any rung `D > 0` the term `1 − poissonK(p^{−D/4}, θ)` is the Kerr black hole of the fold rung
  `kerrRung p D` (`M = kerrRung p D/4`, `a = p^{D/4}/2`).
* **[Lean]** `cpow_level_pow`, **`hecke_winding`**: `(ℓ^k)^ρ + (ℓ^k)^{1−ρ} = (ℓ^ρ)^k + (ℓ^{1−ρ})^k`: the Hecke value at
  the level `ℓ^k` is the winding-`k` trace of the two roots of `ℓ`. `hecke_copies_two`: two copies minus winding two is
  `2ℓ` (the other file's `copies_sub_winding` at `k = 2` for the two roots: the two moved configurations weigh the
  product of the roots).
* **[Lean]** door **`riemannHypothesis_of_winding_bound`**, with **`rh_iff_winding_bound`**: RH iff at every nontrivial
  zero some level `ℓ > 1` has `‖(ℓ^ρ)^k + (ℓ^{1−ρ})^k‖ ≤ C(√ℓ)^k` for every winding `k`, with any constant `C` and no
  reality asked (`unbounded_winding`: off the line one root exceeds `√ℓ` and its windings outgrow every such bound).
  `riemannHypothesis_of_power_levels_hecke`: the same at the levels `ℓ^k`. Compared with the sealed
  `riemannHypothesis_of_hecke_bound` (one level, real value, constant 2): every winding of one prime, any constant.
  Open input: the bound, which is RH.
* **[Lean]** door `riemannHypothesis_of_winding_levels`: `PFLevel` at the Kerr rung `kerrRung p (2k)` of every winding of
  every prime, with the free steps: the sealed prime-power-levels door in this dictionary. Open input unchanged.
**Not rebuilt here:** the general `k` copies and the cyclic swap for a finite spectrum, `prime_no_fold` in that form,
and the flips; they stay in the other repository.

**Not in Lean:** the torus itself (no statement defines it); the second cycle of the page (round the axis) has no
counterpart in these statements, which use one angle and its imaginary continuation. The two dictionaries (the rung of the corner line, winding `k` ↦ rung `kD`; the Kerr rung of a prime, winding `k` ↦
level `p^k`) are one map, `kerrRung` (item above).

## 4h. The midpoint `½` through the rungs (`Midpoint.lean`, `RH.Bootstrap.Midpoint`)

Tom: "I've solv'ed reihman. Root midpoint identity. The quadratic equation x² - x - 1 = 0 has two roots … Their sum is
φ + φ̄ = 1, which gives the midpoint identity (φ + φ̄)/2 = 1/2"; "if we use the mechsism of the kerr we will see it
boils down to that"; "the inner and outer erogosphere are the same"; "it just 1"; "the mid point you can tell from teh
heck freuquencies as you keep the swap in the middle you can increase the D rung and the ellpise will get more cricular
but its when the quartic and the hexagonal cancel out exactly."; "Ladder values 2, 3"; "its when they exchange the
inner and outer exchange the inner is cubic and the outer hexagonal then cancel and swap"; "and its might be 2= 2.2
ramjan bound so there is always a little bit of positivity"; "Yes, 2 vs 2√2"; seven screenshots of the watcher's
"fcc shells round the rung-3 Kerr hole" (shells 2, 3, 4; flip `r ↦ 3/2 − r`; radii after the flip `0.500, 0.086,
−0.232, −0.500`); "Yes, save them".

`Midpoint.lean`: 30 theorems, `lake env lean` exit 0, standard axioms, on the sealed `Vendor.Whole.Nov07.KerrComplexTime`,
`Vendor.Whole.Nov16.HawkingPage`, `Vendor.Whole.Nov16.Bootstrap` and the definition `casimir`. No door: every statement
is an identity or a restatement; none has a zero in its hypothesis and `Re ρ = ½` in its conclusion.

**Looked up before writing** (by the idea, in the sealed files): the horizon sum `rp_add_rm`, `ergo_mirror`,
`ergo_touch`, `foldKerr_horizons`, `foldKerr_golden`, `foldKerr_ratio`, `rh_iff_corner` (KerrComplexTime); the reflection
`reflect_fixed_iff`, `rh_iff_reflect_fixed`, `isNontrivialZero_reflect`; the Casimir forms `rh_iff_casimir_ge_quarter`,
`rh_iff_casimir_real`, `casimir_resonance_on_line`, `rh_iff_resonances_quarter`; the ladder values `ladder_s_four`,
`ladder_s_five_one`, `ladder_s_five_two`, `ladder_s_six` (GoldenDigamma); `nhKernel_two_four_sub_two_three_closed`
(TriangleFamily); `hecke_eq_cos`, `omega_real_iff` (KerrModeMap); `rungDefinite_iff`, `rungDefinite_reflect`,
`threeAxes_merge_iff`, `spinAxis_midpoint`; `euler_term_kerr`, `rung_horizons`, `Ex_neg_inside_horizon`, `poissonK_two_btz`
(Bootstrap); `Ex_loops`. **Not read:** `HornWick.Ladder` and `HornWick.Cusp` (whether the record already reads a ladder
value as a rung); the viewer's indexes (`dag/graph.jsonl`, `dag/intake_graph.jsonl`) were not searched, only `STATE.md`,
these notes and `scripts/kerrview.py` for "quartic", "hexagon", "ellipse", which returned nothing.

**1. The pair as two horizons.** **[Lean]** `pair_horizon`: `(x − ρ)(x − (1 − ρ)) = x² − x + ρ(1 − ρ)`, the horizon
quadratic `r² − 2Mr + a²` with `2M = 1`, `a² = ρ(1 − ρ)`. `pair_sum`: the sum is 1 for every `ρ`. `re_half_iff`:
`Re ρ = ½ ⟺ ρ(1 − ρ)` real and `≥ ¼` (for every complex `ρ`, not only zeros). `golden_pair`: `φ + φ̄ = 1`,
`φ(1 − φ) = −1`, `Re φ ≠ ½`. `extremal_half`: at `M = a = ½` both horizons are `½`. `same_iff`: `ρ = 1 − ρ ⟺ ρ = ½`.
So the sum 1 is free (**[sealed]** `rp_add_rm`, `isNontrivialZero_reflect`); the golden pair has `a² = −1` (two real
roots), a zero on the line has `a² = ¼ + t²` (conjugate roots), `a² = ¼` is the coinciding case; RH in this form is the
**[sealed]** `rh_iff_casimir_ge_quarter`.

**2. The shape of the rung's hole.** **[Lean]** `axis_ratio`: `r₊²/(r₊² + a²) = 1 − 1/D`; `spin_ratio`:
`(a/M)² = 1 − ((D − 2)/D)²`. The horizon is rounder as `D` grows and `a = M` only at `D = 2`: the round end and the
coinciding end are opposite ends. **[sealed]** the inner horizon is `½` at every rung (`foldKerr_horizons`); the rung's
midpoint is `D/4` (`spinAxis_midpoint`), equal to `½` only at `D = 2` (`threeAxes_merge_iff`).

**3. Ladder values as rungs.** **[reading]** the ladder value `4cos²θ` read as a rung `D` (line `Re = D/4`); the
identification is this note's, the Lean below does not depend on it. **[Lean]** `ladder_mirror`:
`4cos²θ + 4cos²(π/2 − θ) = 4`, the sum of `D` and `4 − D` (**[sealed]** `rungDefinite_reflect`). `ladder_four_fixed`:
order 4 gives 2, the fixed value. `ladder_six_three`: order 6 gives 3, order 3 gives 1, and rung 1 is definite iff rung
3 is. `golden_rungs`: `φ² + 1`, `φ̄² + 1` solve `D² − 5D + 5 = 0`, sum `2 + 3`, `φ² + φ̄² = 3`, `φ²φ̄² = 1`.
`golden_shift`: `D² − 5D + 5` is `x² − x − 1` at `x = D − 2` and at `x = 3 − D`; the mirrors of the golden rungs are the
order-5 ladder values; the midpoint of the golden rungs is `2 + ½`, the line `Re = 5/8`, not the critical line.
`elliptic_no_cancel`: in **[sealed]** `nhKernel_two_four_sub_two_three_closed` the order-4 term plus `1/16` exceeds the
order-6 term at every real `r` (the other reading of "the quartic and the hexagonal cancel", which fails).

**4. The exchange.** **[Lean]** `cubic_hexagonal_hole`: `M = 2`, `a = √3` has `r₋ = 1`, `r₊ = 3`, the flip `r ↦ 4 − r`
exchanges them and fixes 2, the ratio is `4 − 1`, and the hole is twice the rung `D = 4`. `mirror_pair_product`:
`D(4 − D) = 16σ(1 − σ)` at `σ = D/4`, equal to 4 iff `D = 2`. `zero_rungs`: for every `ρ` the rungs `4 Re ρ` and
`4 Re(1 − ρ̄)` add to 4 and are equal iff `Re ρ = ½`. A zero at `Re = ¾` with its reflection at `Re = ¼` would be this
inner-cubic, outer-hexagonal pair and the flip would exchange the two with no contradiction. **[sealed]** the line
`Re = ¼` is the resonance line of `rh_iff_resonances_quarter` (in the halved variable), with the same constant `3/16`
(`casimir_resonance_on_line`).

**5. `2√p` against `p + 1`, and the watcher's flip at the prime 2.** **[Lean]** `ramanujan_gap`:
`p + 1 − 2√p = (√p − 1)² > 0`, `2 < 2√p`, and `(2 − e)/(p + 1 − e) < 0` for `2 < e ≤ 2√p`. `rung3_horizons`: the hole
of the prime 2 has `r₊ = 1`, `r₋ = ½`. `rung3_flip_shells`: under `r ↦ 3/2 − r` the radii `1, √2, √3, 2` go to `½`,
`(√2 − 1)²/2 > 0`, a negative number, `−½` (the watcher's `0.500, 0.086, −0.232, −0.500`). `shells_one_four_cancel`:
the radii 1 and 2 land at `±½` because they add to `3 = p + 1`; in general two radii land opposite iff they add to
`4M`. `gap_three_ways`: `2M − 2a = (p + 1 − 2√p)/2 = (√p − 1)²/2` and `M − a > 0`: the flipped radius `2a`, half the
gap of the photon value over the bound, and the margin below extremal are one quantity. With **[sealed]**
`euler_term_kerr` (`1 − P = (r₋ − a cos θ)/(M − a cos θ)`) that quantity is the least value of the term's denominator:
it keeps the term finite, it does not fix its sign (the numerator is negative for `cos θ > 1/√p`, **[sealed]**
`Ex_neg_inside_horizon`; the term is zero at the angle `π/4` for `p = 2`, **[sealed]** `poissonK_two_btz`; **[sealed]**
`Ex_loops` has no constant term).

**6. The swap as a source of positivity, the areas, `√5`.** Tom: "does the tau exponents tell use anything mass /
(lnphi)" (meant: the tau lepton's `n = ln(m_τ/m_e)/ln φ ≈ 17`, a measured mass, nothing a Lean statement about `ζ` can
use; the reading as the touch angle is `golden_touch_dual` below); "the positivity will come from the inner and outer
orbits swaping but always at 1/2 and the surface area will always be positive because when they cancel only the sqrt5
is left". **[Lean]** `swap_sum`: `(r₋ − a cos θ)/(M − a cos θ) + (r₊ − a cos θ)/(M − a cos θ) = 2`: the term and its
copy with the horizons exchanged add to a constant. **[sealed]** the exchanged copy is `1 + P > 0`
(`kerr_one_add_poisson`, `kerr_flipped_term_pos`). So the exchanged copy's positivity is the statement "the term is
below 2": an upper bound on the term. Through the swap the question becomes a ceiling on the positive copies,
`Σ_{p ≤ x} log p (1 + P_p) ≤ archKernel + 2 Σ_{p ≤ x} log p` in the sense of the form, not their positivity. **[sealed]**
the flipped radii are outside the range the kernel's angle reaches (`kerr_range_flip_disjoint`), so the exchanged copy is
not a value of the same kernel. `rung_areas`: `r₋² + a² = D/4`, `r₊² + a² = D(D − 1)/4`, both positive at every rung,
whatever the sign of the term. `golden_rung_root_five`: `φ√5 = φ + 2` is the golden rung, its inner surface gravity is
`1/√5`, and the two golden rungs multiply to 5: the golden ratio cancels and `√5` is left. `golden_touch_dual`: the
golden rung's touch is `log φ`; its dual under **[sealed]** `kw_duality` is `φ³`, touch `3 log φ`, with
`sinh(log φ) = ½`, `sinh(3 log φ) = 2`. (**[sealed]** `flip_shells` already has the flipped radii `3/2 − 1 = r₋`,
`2(3/2 − √2) = e^{−2 arsinh 1}`, `3/2 − 2 = −r₋`; `rung3_flip_shells` above repeats part of it, which the look-up for
part 5 missed.)

**7. Prograde and retrograde: the twist.** Tom: "no because we have the natural twist of time sqrt5"; "you are either
prograde or retero and the ward saves us"; "you are forggeting about the wick rotation that happens at the same time a
quarter turn into the phi field its drillinginto a layer"; "so even though its swapped it bulk has drilled through like
kumato drilling". **[Lean]** `poissonK_twist`: `P_{−r}(θ) = P_r(θ + π)`: the retrograde kernel (spin reversed, the sign
of `p^{−s}`) is the prograde kernel half a period later (**[sealed]** `flip_is_half_period` is the same half period in
the paper's variable; **[sealed]** `kerr_poisson_twist` is the product `P(θ)P(θ + π)`). `prograde_retrograde`:
`P_r(θ) + P_{−r}(θ) = 2 P_{r²}(2θ)`. `euler_pair`: `(1 − P_r) + (1 − P_{−r}) = 2(1 − P_{r²}(2θ))`. `term_lower`:
`1 − P_q ≥ −2q/(1 − q)`, so the floor of a term is `−2/(√p − 1)` and the floor of half a pair is `−2/(p − 1)`.
**[reading]** the twisted copy is a term of a form, unlike the exchanged copy of part 6: in the form of a quadratic
field a prime with character value `−1` contributes the pair, hence only through its norm `p²`. For `ℚ(√5)`,
**[sealed]** `chi5_two`: `χ₅(2) = −1`; by the same residues 3, 7, 13, 17, 23 are inert and 11 is the first split prime
(not Lean statements here). The door for that field exists: `RH.GoldenResidue.riemannHypothesis_of_dedekindGolden`
(sealed whole, `Vendor/Whole/Nov15/GoldenDoor.lean`), whose input is `GoldenRH`: RH and the same statement for
`L(·, χ₅)` together, a stronger input than RH. No level chain for the golden field's form (the counterpart of
`RH.QiChain` for `ℚ(i)`) is in Lean. **Not tested:** the Ward factor under the twist (the eigenvalue `2 ↦ −2` in
**[sealed]** `euler_term_ward`); "the Wick rotation, a quarter turn into the `φ` field, drilling into a layer" was not
turned into a statement (**[sealed]** `weilForm_wick` splits the form into the continuous kernel minus the flip
kernel; the paper's quarter turn is `quarterTurn` in `Paper.lean`).

**What is missing.** A statement with a zero `ρ` in its hypothesis whose conclusion is `Re ρ = ½`, that is, a reason
the mirror pair of a zero must coincide in real part. Every statement above holds equally for a pair off the line.

## 4i. The duality question: what a far completion gives beyond positivity (`FarDual.lean`, `RH.Bootstrap.FarDual`)

Tom: "okay after this don't you have a bunch of math from you paper that is not yet dpleoyed here"; "Duality question"
(the first item of §4b: does `PFLevel x` give a far completion at level `x`?).

`FarDual.lean`: 9 declarations (one definition `pair`, 2 lemmas, 6 theorems), `lake env lean` exit 0, standard axioms,
on the sealed `Vendor.Whole.Nov16.Bootstrap`. No door.

**Looked up before writing:** `FarCompletion`, `weilForm_eq_lift`, `pfLevel_of_far`, `slack`, `Lift`, `ApproxLift`
(Bootstrap); `WeilMagicP`, `PFLevel`, `weilForm`, `IsWindow`, `poleMoment`; `riemannHypothesis_of_sectors`,
`weil_parity_split` (the even and odd sectors); `cosTransform_shift`, `StatPos`, `weilS_shift` (LevinsonStep: the form on
all bumps of an interval); `compute/INDEX.md` by "far", "completion", "magic", "dual", "lift", "certificate"
(`dual_remainder`, `weil_levinson`, `rung_two_magic`, `level_three_block`, `odd_prime_two_cert`, `qi_*_magicW`: none asks
whether positivity gives a completion); `dag/STATE.md` and `LIVE_PROOF.md` for "strong duality", "duality gap",
"extension theorem", "far completion" (nothing). No concrete `WeilMagicP` value for the `ζ` kernel is in the build.
**Not read:** `LevinsonStep`'s proofs; the odd-sector files (`Odd3`, `OddSectorThree`, `OddPrimeTwo`) beyond their
names; the receipts' own files.

**The question, stated.** **[sealed]** `pfLevel_of_far`: `FarCompletion x → PFLevel x`. The converse asks for a function
`F` with the sum rule on every level-`x` even window of zero pole moment and `Ex x + F ≥ 0`.

**What a far completion gives that `PFLevel x` does not state.** **[Lean]**
* `far_monotone`: with a far completion, `ĝ₁² ≤ ĝ₂²` on `τ > 0` gives `W_x(g₁) ≤ W_x(g₂)` (both windows of zero pole
  moment). `PFLevel x` is the case `g₁ = 0`.
* `isWindow_pair`, `cosTransform_pair`, `poleMoment_pair`: for `pair a b = b(· − a) + b(· + a)`, the transform is
  `2cos(τa)·b̂(τ)` and the pole moment is `(e^{−a/2} + e^{a/2})·M(b)`.
* `far_translation_bound`: `W_x(pair a b) ≤ 4 W_x(b)` for a level-`y` window `b` of zero pole moment and
  `(log y)/2 + a ≤ (log x)/2`. Since `4b̂² − (2cos(τa)b̂)² = (2 sin(τa) b̂)²`, the difference is the form of the odd pair
  `b(· − a) − b(· + a)`: a far completion carries positivity on odd pairs.
* `null_pair_of_far`: if also `W_x(b) = 0` then `W_x(pair a b) = 0`.
* `no_far_of_translation_fail`: one window and shift with `4 W_x(b) < W_x(pair a b)` gives `IsEmpty (FarCompletion x)`.

**Where the question stands.** The converse `PFLevel x → FarCompletion x` needs the translation bound (and the full
monotonicity) at level `x`; no statement here derives either from `PFLevel x`. **[reading]** (classical, not in Lean
here and not checked against a source in this pass): in one variable a form that is nonnegative on all test functions
supported in an interval, even and odd, is given by a nonnegative measure (Krein's extension, with one negative square
for the pole in the Krein–Langer form); on that reading the dual of the class is the pair "even windows and odd
pairs", and `PFLevel x` is half of it. Under RH the sum over the zeros is such a measure at every level, so the bound
would hold at every level; that is not a Lean statement here either.

**What would settle it at a given level.** A window and shift breaking the bound (then no far completion there, by
`no_far_of_translation_fail`), or the bound proved for all windows together with an extension theorem (not at the pin).
No run was made; a run that searches the stored ground states for a violation would need its proposal first.

## 4j. The golden field's level chain (`GoldenChain.lean`, `RH.Bootstrap.GoldenChain`)

Tom (after §4h part 7): "Yes, build it" (the level chain of `ℚ(√5)`, the counterpart of `RH.QiChain` for `ℚ(i)`); "z2 is
cubic and z4 is hexagonal" (the second and fourth shells of the watcher's fcc picture: 6 points and 12 points; under the
flip of the prime-2 hole they land at `(√2 − 1)²/2` and `−½`, §4h part 5).

`GoldenChain.lean`: 10 definitions, 48 theorems and lemmas, `lake env lean` exit 0, standard axioms, on sealed statements
(`weilForm_eq_of_le`, `autocorr_eq_zero_of_far`, `integrable_cosTransform_sq`, `integrableOn_sq_arch`,
`photonFree_le_two`, `primeComb_eq_zero_of_le_two`, `xi_zero_iff`, `xiZero_im_ne_zero`, `thesisRH_iff_rh`). Two doors.

**Looked up before writing:** the `ℚ(i)` chain (`Definitions/Def_U63_DedekindGaussian.lean`, `Def_U63_QiChain.lean`,
`Vendor/Nov11/QiChain.lean`: `weilFormK`, `PFLevelK`, `WeilCriterionK`, `primeCombChi_eq_of_le`, `pfLevelK_mono`, the
door), the general-character files (`Vendor/Whole/Nov16/ChiGen.lean`, `GenDoor.lean`: the one-sided door for `ζ · L(·, χ)`
for a real character with nonnegative bounded partial sums), the `ℚ(i)` and `ℚ(√−3)` criteria (`QiCriterion`,
`ECriterion`, headers only), the golden row of `dag/STATE.md`, `GoldenDoor.lean`'s door. **Not read:** the far-pairing
files (`KFarPairing`, `EFarPairing`) and the proofs of the two criteria.

**Definitions (this file's, not sealed, written from the explicit formula of an even primitive character of conductor
5 by analogy with the `ℚ(i)` definitions; not checked against a proof of the criterion):** `chi5v` (the character's
real values), `archKernelChi5 = archKernel + log 5`, `primeCombChi5`, `weilFormChi5`, `weilFormG = weilForm +
weilFormChi5`, `PFLevelG`, `WeilCriterionG`.

**[Lean]**
* `chi5v_small`: `χ₅(2) = χ₅(3) = χ₅(7) = −1`, `χ₅(4) = χ₅(9) = χ₅(11) = 1`, `χ₅(5) = 0`.
* `primeCombChi5_eq_of_le`, `weilFormG_eq_of_le`, `pfLevelG_mono`: the levels are monotone.
* `comb_add`: the two combs together are `Σ Λ(n)(1 + χ₅(n)) n^{−1/2} A_g(log n)`; `comb_lt_four`: below level 4 they
  cancel (the pairing of §4h part 7 at the level of the form).
* `weilFormG_lt_four`, `arch_chi5_split`, `weilFormG_lt_four_pf`: below level 4, on a window of zero pole moment,
  `weilFormG x g = (2/π) ∫ĝ² (k + ½ log 5)`: no primes, the archimedean kernel raised by `log √5`.
* `pfLevelG_of_le_two`: `PFLevelG x` for `1 < x ≤ 2` (twice `ζ`'s form plus `(log 5/π)∫ĝ²`).
* `weilFormG_lt_four_plancherel`, `pfLevelG_lt_four_iff`: with the sealed `plancherel_window`, below level 4 the form
  is `(2/π)∫ĝ² k + log 5 · ∫g²`, and `PFLevelG x` is `(2/π)∫ĝ² k ≥ −log 5 · ∫g²` on windows of zero pole moment: the
  archimedean form bounded below by `−½ log 5` times the square norm.
* Doors: `riemannHypothesis_of_pfLevelG` (the criterion and every level) and `riemannHypothesis_of_pfLevelG_ge_three`
  (the criterion and `PFLevelG n` for every integer `n ≥ 3`).

**The criterion, first piece: `L(t, χ₅) ≠ 0` at real `t > 0`** (Tom: "actually can we try the crtieron now").
Read first: `ChiGen.lean` (the formula `L(s, χ) = s∫₁^∞ S(x) x^{−s−1} dx` and its use of nonnegative partial sums),
`ChiNeg3.lean`, `ECriterion.lean` (whole), `GenDoor.lean`'s door, `GoldenDoor.lean`'s one-sided door, the first 125
lines of `EFarPairing.lean`. **[Lean]** `chi5v_ofReal` (the real sequence is Mathlib's `χ₅`), `abs_chi5v_le`,
`sum_chi5v_eq` (partial sums `1, 0, −1, 0, 0`), `abs_sum_chi5v_le`; `LFunction_eq'` (the formula on `Re s > 0` for
partial sums bounded in absolute value: `ChiGen`'s proof with `|S| ≤ B` in place of `0 ≤ S ≤ B`); `partS_chi5v`
(`S(x) = blk(x) − blk(x − 2)`, `blk` the indicator of integer part `≡ 1` mod 5); `integral_partS_chi5v_pos` (for a
positive, strictly decreasing, integrable weight `r`, `∫₁^∞ S r = ∫₁^∞ blk(y)(r(y) − r(y + 2)) dy > 0`);
**`LFunction_chi5_ne_zero_of_real`**. Applied by two doors: `zeta_mul_L_chi5_ne_zero_of_oneSided` (**[sealed]**
`ChiGen.ne_zero_of_oneSided_dilAvgPGenZ` at `χ₅`: a one-sided bound on the dilation average of `ψ(x) − x + ψ(x, χ₅)`
gives `ζ(s) L(s, χ₅) ≠ 0`) and `riemannHypothesis_of_oneSided_golden_reader` (**[sealed]**
`RH.GoldenResidue.riemannHypothesis_of_oneSided_golden` with its hypothesis on real points discharged: its input is
now the one-sided bound alone).

**The criterion, proved: `weilCriterionG`.** The far pairing and the assembly are the sealed `ℚ(√−3)` proofs
(`EFarPairing.pfE_far_bound`, `ECriterion.leta0_ne_zero_of_pfLevelE`, read whole) with `χ₅` in place of `χ₋₃`; the
general lemmas of `KFarPairing` take the character as a parameter and were not read beyond the statement of
`comb_mirrorWin`. **[Lean]** `weilFormG_eq_of_poleFree`: on an even window of zero pole moment
`weilFormG = 2 weilForm + 2 (primeComb − primeCombChi5) + log 5 · ∫g²`, an equality here (the character is even, the two
archimedean kernels differ by `log 5`; for `χ₋₃` it is an inequality with `π + log 3`); `pfG_far_bound` (positivity of
the golden form on even windows of zero pole moment bounds one side of the dilation average of
`ψ(x) − x + ψ(x, χ₅)` by `C x^{1/2}`); `golden_ne_zero_of_pfLevelG` (`PFLevelG` at every level gives
`ζ(s) L(s, χ₅) ≠ 0` for `Re s > ½`); **`weilCriterionG`**; `goldenRH_of_pfLevelG`. Doors:
`riemannHypothesis_of_pfLevelG_levels` (every level `x > 1`) and **`riemannHypothesis_of_pfLevelG_ge_three_levels`**:
`PFLevelG n` for every integer `n ≥ 3` gives Mathlib's `RiemannHypothesis`, with no other hypothesis. Since the
criterion is proved for this file's `weilFormG`, its definitions are the right ones for the door.

**Open input of the doors.** `PFLevelG n` for every integer `n ≥ 3`, alone. The first stretch is `2 < x < 4`, where the
statement is positivity of `∫ĝ² (k + ½ log 5)` on windows of zero pole moment of half-length up to `log 2`: no primes in
it (measured below). Then the terms enter at 4 (`2 log 2`, from the norm of 2), 5 (`log 5`), 9, 11 (twice), 16, …
The input is `GoldenRH`-strength (RH and the same for `L(·, χ₅)`), stronger than RH; what the chain changes is which
primes its low levels contain.

**The stretch `2 ≤ x < 4`, measured** (Tom: "Levels 2 to 4", "Yes, run it"; receipt
`compute/receipts/2026-11-16_golden_low_levels/`, verdict positive, all controls pass; a finite-basis minimum, not a
proof). `μ(x)` = the lowest value of the archimedean form on windows of zero pole moment, `J = 64`:
`μ(2) = 0.5470` (the stored `λ(2)`), `μ(3) = 0.0825`, `μ < 0` from `x = 3.3000` (`μ(3.2875) = 0.0013`),
`μ(3.9875) = −0.1520`, `μ(4) = −0.1543`; threshold `−½ log 5 = −0.8047`. Golden margin `m = 2μ + log 5`: `2.7035` at 2,
`1.3054` at `3.9875` (the smallest), `1.3008` at 4 (no verdict). `J = 48` against `J = 64` moves `μ` by at most
`3.6·10⁻⁷`. So in this basis the golden form is positive on windows of zero pole moment at every stored level below 4,
with a margin of at least `1.3` times the square norm; the archimedean form alone turns negative there near `3.29`.
Not shown: `PFLevelG x` (the minimum over a finite basis bounds the true infimum from above).

**The stretch `4 ≤ x ≤ 12`, measured** (Tom: "should we add more levels", "okay go", "for primes under 3 I think if we
do a couple it's a good guide and will be save"; receipt `compute/receipts/2026-11-17_golden_ladder/`, verdict positive,
all controls pass; a finite-basis minimum, not a proof). `μ_G(x)` = the lowest value of the golden form
`2 Ar + log 5 · G + Σ (1 + χ₅(m)) Pr_m` on windows of zero pole moment, 161 levels in steps of `0.05`, `J = 64`; the
terms that enter are 4 (weight 2), 5 (weight 1), 9 (weight 2), 11 (weight 2); 2, 3, 7, 8 have weight 0.
`μ_G = 1.3008` at 4 (the stored margin, to 40 digits), `0.7555` at 5, `0.3076` at 6, `0.1106` at 7, `0.0360` at 8,
`0.0119` at 9, `3.216·10⁻³` at 10, `8.745·10⁻⁴` at 11, `3.008·10⁻⁴` at 12; it first falls below `0.1` at `7.10`, below
`10⁻²` at `9.20`, below `10⁻³` at `10.85`; it is positive and decreasing at every level. `J = 80` against `J = 64`:
relative `1.1·10⁻⁵` at 5 rising to `6.8·10⁻⁴` at 12, so every level is inside the registered resolution (`x_res = 12`).
The second eigenvalue stays between `2.55` and `0.72`: one direction carries the whole loss. The same code with the
weights of `ζ` returns the stored `breathing_ladder` values at 3 and 4 in every digit. For comparison (stored, same
basis): `ζ`'s lowest value is `9.5·10⁻⁴` at 3 and `9.9·10⁻⁸` at 4; `ℚ(i)`'s is `0.0216` at 8 and `1.7·10⁻⁴` at 12. Not
shown: `PFLevelG x` at any level.

**Found afterwards (2026-11-17, while preparing the level-4 certificate search): both measurements repeat earlier runs,
and the form was already sealed.** The lookups before `GoldenChain.lean`, `golden_low_levels` and `golden_ladder` missed
them: the three receipts have empty question fields in `compute/INDEX.md`, and `golden_ladder`'s disclosure listed them
by folder name without opening them. What exists: `intake/raw/plans_2026-11-07/zq_switch/GoldenRH.lean`, sealed whole as
`Vendor/Whole/Nov07/GoldenRH.lean` (`RH.ZQSwitch.GoldenRH`: `goldenWeight`, `goldenComb`, `goldenWeilForm`,
`goldenComb_eq_zero` for every level `≤ 4`, `goldenWeilForm_le_four`), and its notes; `2026-11-07_golden_arch_ground`
(the archimedean minimum at levels 2, 3, 4: golden margin `2.703, 1.774, 1.301`), `2026-11-07_golden_comb` (integer
levels 3 to 11: `1.774, 1.301, 0.7555, 0.3076, 0.1106, 0.0360, 0.0119, 0.00322, 0.000875`, positive),
`2026-11-07_golden_split` (integer levels 10 to 21, `J = 80`: positive throughout, `3.006·10⁻⁴` at 12, `1.1·10⁻⁸` at 21,
falling about `3.3×` per level; its registered question, whether split primes pull the minimum down harder, was
negative). The values of this section's two runs agree with them to the basis size (`J = 60` there, `J = 64` here; at 12,
`J = 80` in both: `3.0063·10⁻⁴`). What the two new runs add: the fine grids (160 levels below 4, steps of `0.05` from 4
to 12), the second eigenvalue, and the cross-check through a second code path. What is new in `GoldenChain.lean`
stands: the levels up to 2, the non-vanishing of `L(t, χ₅)` at real `t`, the far pairing, the criterion and the doors.
Its `weilFormG` and the sealed `goldenWeilForm` are two definitions of the same form (the sealed one has the integrand
`ĝ²(2k + log 5)` under one integral and the weight `Λ(n)(1 + χ₅(n))` in one comb); no Lean statement here identifies
them yet. Measured above 12: levels 13 to 21, by `golden_split`.

**Level 4: a numerical dual certificate** (Tom: "okay now how do we prove the levels", "Yes, level 4", "Yes, run it";
receipt `compute/receipts/2026-11-17_golden_four_magicW/`, verdict positive, all controls pass; floating-point on a grid
with a tail bound, not a proof). The shape that proved `PFLevelK 4` for `ℚ(i)` (`plans_2026-11-11/qi_level_four/`):
`F(τ) = (τ² + ¼)²(K_G(τ) + c Π_{log 4}(τ)) + Σ d_j cos(τ s_j) ≥ 0` on `τ > 0`, `s_j > log 4`, with `K_G = 2k + log 5`
(no prime term at level 4). 47 of the 72 LPs have a positive margin, the largest `1.041` (the form's measured minimum is
`1.30077`; for `ℚ(i)` the same search reached `1.415` of `1.44`). The sparse certificate (`data/certificate_0.json`):
7 frequencies `s_j − log 4 = 0.025, 0.4, 1.15, 1.175, 2.15, 3.075, 3.85`, `Σ|d| = 241.41`, `c = −2.1082`, normalised
minimum `0.5205` at `τ = 0.8925`, tail bound `4.33` on `τ ≥ 40`, `F(0) = 0.0325` (the `ℚ(i)` certificate: 7
frequencies, `Σ|d| = 322`, `0.708`, `F(0) = 0.044`). The same code with the `ℚ(i)` kernel returns that run's margin
`1.4153`.

**The door from a certificate to level 4** (Tom: "Yes, the door"; section "Level 4 from a dual certificate" of
`GoldenChain.lean`, 7 theorems, 2 definitions, standard axioms). Read first: `qi_level_four/LevelFour.lean` whole
(`primeCombK_four`, `QK_eq_spectral`, `MagicKW`, `pfLevelK_four_of_magicW`). **[Lean]** `KG` (`2k + log 5`);
`comb_four`: on a level-4 window the two combs cancel (weights `0` at 2 and 3; the term at 4 reads the
autocorrelation at the window's edge, **[sealed]** `autocorr_endpoint_zero`); `integrableOn_sq_KG`;
`weilFormG_four`: on a level-4 window of zero pole moment `weilFormG 4 g = (1/π)∫₀^∞ ĝ² K_G`; `MagicGW` (the
certificate: frequencies `> log 4`, coefficients, `c`, and the inequality
`(τ² + ¼)²(K_G + c Π_{log 4}) + Σ d_j cos(τ s_j) ≥ 0` on `τ > 0`); `spectral_nonneg_of_magicW` (the `ℚ(i)` proof with
`K_G`: **[sealed]** `exists_Qpre`, `cosTransform_Q`, `photon_reads_pole`, `spectral_cossum_far`). Doors:
**`pfLevelG_four_of_magicW`** (`MagicGW → PFLevelG 4`), `pfLevelG_le_four_of_magicW` (every level `1 < x ≤ 4`),
**`riemannHypothesis_of_magicW_ge_five`**: a certificate and `PFLevelG n` at every integer `n ≥ 5` give Mathlib's
`RiemannHypothesis`. So the certificate applies to the form the criterion is proved for; the form's identification
with the sealed `goldenWeilForm` was not needed and is still not stated.
**Not in Lean:** a term of type `MagicGW`, that is, the inequality for the numerical certificate: the `ℚ(i)` level-4
checker (`CheckComp`, `CheckSound`, the chunks) with the kernel `2k + log 5` (simpler: no `sech`, no cosine at
`log 2`), which there took 496 pieces. Until then `PFLevelG 4` is conditional on it.

## 5. The paper in Lean: what is converted, what is not

**Converted (`Paper.lean`, each theorem's docstring names its place in the paper):**

| paper | `RH.Bootstrap.Paper` |
|---|---|
| Theorem 1, constants: `sinh πx₁* = 1`, `cosh πx₁* = √2`, `1/Λ_V = 1/12 + x₁*²/3`, `6 < Λ_V < 12` | `sinh_pi_xStar`, `cosh_pi_xStar`, `inv_lamV`, `six_lt_lamV`, `lamV_lt_twelve` (with `arsinh_one_pos`, `arsinh_one_lt_one`, `xStar_pos`) |
| (2.4) the crossing kernel; `Ξ₁ = 0`; `Ξ_{1/β} = −βΞ_β`; `∂_βΞ_β` at `1` is `(1 − 4πt)e^{−2πt}` (section 2.2) | `Xi`, `Xi_one`, `Xi_inv`, `hasDerivAt_Xi_one` |
| section 2.2, the bound from the sum rule | `gap_of_feasible` |
| section 2.4, no bound below the threshold (Friedan–Keller), given (2.15) | `no_bound_below_threshold` |
| (2.16) half-mass, abstract | `half_mass` |
| Theorem 4 from Theorem 3 (section 6.1), abstract | `optimality_of_concentration` |
| (2.13), Lemma B.2(a): coefficients of the Cardy weight | `cardy_coeff_nonneg`, `cardy_coeff_low`, `cardy_v2` |
| (3.6) the sheet map is an involution; `tanh(w + iπ/2) = 1/tanh w` (for (3.11)) | `sheetMap`, `sheetMap_involutive`, `tanh_add_half_pi_I` |
| (6.20) the antiderivative and the value of the key identity; Lemma 6.5(c) `U = 0` on the edges; `p(i/2) = x₁*`; the curve `sinh πb = i sinh πp` on the imaginary axis | `hasDerivAt_arcsin_mul_arsinh`, `key_identity_value`, `U_edge_zero`, `p_vacuum`, `curve_imag_axis` |
| Lemma 6.7, the deficit integrand is positive inside the tip; (6.26) `κ₀λ₀ > 8` | `deficit_integrand_pos`, `kappa_lambda_gt_eight` |
| section 8.2, the variable `ϖ` of the Laguerre generating function and the Abel modulus (8.8) | `varpi`, `varpi_inv`, `one_sub_varpi`, `half_add_varpi`, `varpi_cayley` |
| Lemma B.3, the arithmetic | `lemma_B3_arith` |

**Stated, not proved (`Paper.lean`, last section; each a definition or a `def … : Prop` to be used as a named
hypothesis; `cp` is `c′ = c − 1`, `a = cp/12`, `c ≥ 40` is `39 ≤ cp`):**

| paper | `RH.Bootstrap.Paper` |
|---|---|
| the Bessel kernels through one entire function `B(w) = Σ wᵏ/(k!)²`: `K_α(t) = B(4π²αt)` (2.11), `J₀(4π√(st)) = B(−4π²st)` | `besselB`, `cardyK` |
| the Cardy weight `V` (2.12), the transform (2.9), the mass `M[g]` (2.16), `g_vac` (2.15) | `cardyV`, `hankel`, `cardyMass`, `gvac` |
| Definition 2.5, the class Ā | `InClass` |
| Definition 2.3, feasible and weakly feasible at `T` | `FeasibleAt`, `WeaklyFeasibleAt` |
| (2.2), Definition 2.1, the reduced partition function and an admissible spectrum | `Zhat`, `Admissible` |
| (2.20), the best gap bound `T_V` | `TV` (`sInf`; it is `0`, not `+∞`, when no functional is feasible) |
| (6.24) `κ(δ)`, (6.22) `κ_tip`, (7.5) `A₁` | `deficit`, `kappaTip`, `A1` |
| Theorem 1 `T_V(c)/c′ → ξ₁*` | `Theorem1` |
| Theorem 2 (certification) | `Theorem2` |
| Theorem 3 (concentration), (6.1) | `Theorem3` |
| Theorem 4 (optimality), first statement and the rate (6.3) | `Theorem4`, `Theorem4Rate` |
| Theorem 5 (attainment), in the form used for Theorem 1 | `Theorem5` |
| Lemma B.2(a) lower bound, (c), (d); Lemma B.3 | `LemmaB2a`, `LemmaB2c`, `LemmaB2d`, `LemmaB3` |

These statements were written from the paper's text and type-check; none was checked against a second reading, and no
theorem here links them (`Theorem4` from `Theorem3`, `Theorem1` from `Theorem4Rate` and `Theorem5` are not proved in
Lean; the abstract step is `optimality_of_concentration`). Not stated: Theorem 7, Proposition 6.4, Lemmas 6.1–6.7, the
whole of section 7 and appendices C–I (they need the continuation to the strip, harmonic measure or the comb).

**Elementary and not converted yet:** the change of variables `(ρ, w)` of (3.9)–(3.10) and the general solution (3.11);
the Curie–Weiss threshold of Result H1; the values of `p` on the real axis and the slits (they need the complex
`arcsinh`, which Mathlib does not have under that name); the integral forms (6.18), (6.21)–(6.24) (improper integrals
with a square-root singularity); Theorem 1 from Theorems 4 and 5 as a limit; the numerical constants that need a bound
on `arcsinh 1` to several digits (`x₁* = 0.2805…`, `Λ_V = 9.1266…`, `0.44`, Lemma 6.2's `11.9`); the comb identities of
section 7 (Lemma 7.3) and appendix D.

**Not converted, and not provable at the pin as they stand:**
* Statable, with classical facts as named hypotheses: the Bessel kernel `K_α`, the weight `V` and Lemmas B.1, B.2, B.4;
  the class of functionals with its Hankel transform; the Laguerre functions and the Abel kernel of section 8. Whether
  Mathlib at the pin has Bessel functions was not checked.
* Not at the pin without building theory first: the potential theory of section 6 and appendix C (subharmonic functions,
  harmonic measure, Poisson–Jensen), hence Proposition 6.4, Theorems 3 and 7; the steepest descent and the comb of
  section 7 and appendices D–G; the interval-arithmetic inequalities of appendix H; the obstacle problem of appendix A (its starting point and its
  boundary data are converted, §6; the obstacle itself is not).

## 6. Appendix A in Lean (`MellinSide.lean`, namespace `RH.Bootstrap.MellinSide`), 2026-11-18

Tom: "what are you doing with it now with the lean". Appendix A is the paper's ceiling theorem in the Mellin variable:
a functional is an entire symbol odd under `z ↦ 1 − z`, the vacuum is a bound on every vertical line through an
integer, and the maximum principle does the rest. Compiles with `lake env lean`, exit 0, standard axioms
(`MellinSide.out`). No door applies it: no statement has a zero of `ζ` in it.

| paper | `RH.Bootstrap.MellinSide` |
|---|---|
| (A.3)(i) without the Gamma factor: `F β = −β⁻¹F(1/β)` gives `mellin F (1 − s) = −mellin F s` | `mellin_reflect_of_crossing` |
| (A.3)(iii): equal size at `s` and `1 − s`; the transform on a line is at most the absolute moment of that order | `norm_mellin_reflect_of_crossing`, `norm_mellin_le_moment` |
| (A.6), first line: `v tⁿ ≤ V t` bounds the `n`-th absolute moment by the weighted mass | `moment_le_mass` |
| (A.7): on `Re z = n + 1` the transform is at most `M[g]/vₙ` | `norm_mellin_le_mass_on_line` |
| (A.19): `cosh 2πb + cos 2πq = 2` iff `sinh² πb = sin² πq` | `curve_iff` |
| (A.21): the tip `q = ½`, `b = x₁*` is on the curve; its action is `μ* = arsinh 1/3` | `tip_on_curve`, `tip_action` |
| (A.22): on `Re q = ½`, `sin πq = cosh(π Im q)` | `sin_on_free_boundary` |
| (A.51): the width of the contact set is the zero law | `contact_width_eq_zero_law` |
| the crossing relation of weight `k` and sign `ε` in the temperature, `F β = ε β^{−k} F(1/β)`, gives `mellin F s = ε · mellin F (k − s)` | `mellin_reflect_of_crossing_weight` |
| the link to the temperature for a sum of exponentials `F β = Σ aᵢ e^{−pᵢβ}`: `Γ(s) Σ aᵢ pᵢ^{−s} = ε Γ(k − s) Σ aᵢ pᵢ^{−(k−s)}`; the case `k = 1`, `ε = 1` in the strip | `gamma_dirichlet_reflect`, `gamma_dirichlet_symm` |

**The link to the temperature** (Tom: "don't we have mellin in the rhlean can we reudce close linnk ot the
tmeperutre"). Looked up first: the record has this step for its own theta functions (sealed
`RH.Theta.ThetaAux.mellin_theta_eq`: `mellin (theta a q) s = Γ(s)(2π/√q)^{−s} LSeries a s`; `RH.BerryKeating.mellin_xi`,
`mellin_gaussian`; `RH.Sections.hasMellin_*`), and it is proved there from Mathlib's `hasSum_mellin` (a sum of
exponentials in the temperature has Mellin transform `Γ(s)` times its Dirichlet series). So for sums of exponentials
nothing new is integrated: `hasSum_mellin` at `s` and at `k − s`, then the reflection. The paper's functionals are
weight 1, sign −1; a lattice's theta function in the plane, and the difference of two gapped solutions of the paper's
crossing equation at one central charge (the vacuum terms cancel), are weight 1, sign +1, the symmetry of `ξ`.

**Applied to the record's theta function** (`TemperatureLink.lean`, namespace `RH.Bootstrap.TemperatureLink`; Tom:
"Yes, apply it"). Compiles with `lake env lean`, exit 0, standard axioms (`TemperatureLink.out`). It imports the sealed
`RH.Theta.ThetaAux.mellin_theta_split`, `mellin_theta_eq`, `RH.CMWindow.Level.norm_coeff_le`, `RH.CMStrip.completed_swap`,
`completed_dual_eq_LSeries`. A level of the record (`RH.CMStrip.StripLevel`) carries the Fricke identity
`θ_S(1/y) = −y² θ_D(y)` between its theta function and its dual's.

| statement | `RH.Bootstrap.TemperatureLink` |
|---|---|
| `F β = ε β^{−k} G(1/β)` gives `mellin F s = ε · mellin G (k − s)`, two functions, no convergence assumed | `mellin_reflect_of_crossing_pair` |
| the Fricke identity is a crossing relation in the temperature of weight 2 and sign −1; its dual form | `stripLevel_crossing`, `stripLevel_fricke_dual` |
| `mellin θ_S s = −mellin θ_D (2 − s)` for every `s`, from the Fricke identity alone (no coefficient bound) | `stripLevel_mellin_reflect` |
| the record's `completed S D q s` is `mellin θ_S s` | `completed_eq_mellin` |
| the sealed `completed_swap`, proved again as that reflection | `completed_swap_via_temperature` |
| the sealed `completed_dual_eq_LSeries`, proved again without the swap: reflect to `2 − s`, then `mellin_theta_eq` | `completed_dual_via_temperature` |

What this shows: the record's swap `s ↦ 2 − s` of a level and the paper's reflection are one statement, at weight 2 and
sign −1 (the paper's functionals are weight 1, sign −1). What it does not show: anything about zeros. The two sealed
theorems were already proved; these are second proofs. No door applies the file.

**Not converted, in the order the appendix needs them:**
* The same link for a functional itself, where the sum over `i` is an integral over `t`: for `F` the Laplace transform
  of `g`, `∫ F β^{z−1} dβ = Γ(z)(2π)^{−z} mellin g (1 − z)`. `hasSum_mellin` does not cover it; it needs the exchange of
  the two integrals (Fubini) and the Gamma integral. With it `mellin_reflect_of_crossing` becomes the reflection of the
  symbol `m_g(z) = (2π)^z mellin g z / Γ(z)`, and (A.7) holds on the mirror lines too.
* A solution of the crossing equation with its vacuum term is not a sum of decaying exponentials (the vacuum grows in
  `β`), so `gamma_dirichlet_reflect` does not apply to one spectrum alone; the paper handles the vacuum through its
  series (A.4)–(A.5).
* That `F` has the crossing relation when `ĝ = −g`: the Hankel transform of a Gaussian, (2.8), (2.11). `Paper.lean` has
  the kernel as the entire function `besselB`; the termwise integration is not done.
* (A.3)(ii), the values of the symbol at the integers; (A.5), the vacuum as a series over them.
* (A.9)–(A.13), the obstacle `B` and its derivatives; (A.14), the largest subharmonic minorant; Result M3 (the conformal
  map and the solution `U`), Result M1 (the comparison step, a Phragmén–Lindelöf argument on a parabolic region), Result
  M2 (the functional built from the skeleton, appendices A.5–A.7).

## 7. Checked again (2026-11-22)

Tom: "look at this first /Users/tomblackburn/Developer/rh-lean/literature/papers/2611.00174v1.pdf", "just fucking check
it", "or just serach it".
- **§0's open question is settled.** `literature/papers/2611.00174v1.pdf` and `bootstrap.pdf` are byte-identical (same SHA-256
  `dcda16c2…`, 131 pages), so the transcription in `paper/` is of this file.
- **Read directly this time:** pages 1–20 and 56–63 (section 9, which the earlier reading never used).
- **Searched:** the paper's full text (`literature/papers/bootstrap.txt`) for every term bearing on the deep RH and ladder
  work of 2026-11-22. It has no Hawking, no golden ratio, no Weil form, no explicit formula, no zeta zeros, no
  compressed or decoupling limit. Its one zeta is the number `ζ(2) = π²/6` in the lobe estimate (7.21).

What the earlier reading did not use (no hit in this file's notes or Lean):
- **Section 9, the second route to attainment (Result S1).**
  - The eighth-turn `ℛ` of phase space (9.1)–(9.2): `ℛψ_k = i^k ψ_k`, `ℛ²` the Fourier transform (9.4).
  - `Ω[φ] = Im ℛ[φ]` is Fourier-odd for every real `φ` (9.5): every real function gives a functional.
  - A Gaussian goes to a Gaussian at the complex inverse temperature `β(τ) = (1 + iτ)/(τ + i)` on the unit circle (9.3).
  - The sum rule seen directly: on `|β| = 1` crossing says `β^{1/2} Ẑ(β)` is real.
  - The seed is a double sine function `S_b` of Liouville theory (9.6), (9.7), with Gudermannian exponent (9.9).
  - The bump (9.10)–(9.17), with `q_γ = arcsin(sinh γx)/γ`, `x_t = arcsinh 1/γ`, `U₀ = −0.388748`. The heavier-theory scaling
    `c′_γ = (π/γ)² c′` (9.13). The functional (9.19). No computer is used.
- **Conjecture 1:** `Δ₁^best = c/Λ_V + 0.27666 c^{1/3} + O(1)`, the Airy scaling of section 3.5 (`0.352336`), and
  `Λ_meas = 9.1263 ± 0.002`.
- **The tanh law (Result H1)** `ρ = tanh(π² ξ ρ)` with its Curie point `1/π²`, named in §5 as not converted. The spectral curve
  passes through the BTZ threshold at the self-dual value `τ = i` (p. 21).

Lean (`hecke_touch/HawkingRungs.lean`, standard axioms):
- `eighthTurn` is (9.3). `below_one_eighthTurn`: below `1D` the touch is `t = iu`, `u = √(1 − D)`, and the ladder's compressed
  ratio `(1 + t)/(1 − t)` is `i·β(u)`, of modulus `1`. `1D` is `β = −i` and `0D` is the self-dual point `β = 1`.
- `crossing_real_on_circle`: `F(β) = β⁻¹F(1/β)` with real coefficients gives `s F(s²)` real for `|s| = 1`. That is the paper's
  sum rule on the circle, the mechanism that makes `ξ` real on the critical line.

Not done: pages 21–55 and 64–131 were not read again directly (only searched), so the transcription of those pages is still
unchecked line by line. No door applies the new theorems.

