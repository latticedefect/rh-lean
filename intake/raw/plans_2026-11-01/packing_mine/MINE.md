# Sphere-packing Lean mined for the Weil-positivity core (targeted search, nothing built, nothing sealed)

Tom: "deploy a sonnet on sphere packing to go mine for closing". Sources: `intake/raw/thesis_rh/lean_rh_final/SpherePacking/`
(path abbreviated `SP/`; 829 files, Lean 4.28) and `intake/raw/plans_2026-11-01/packing/` (25-file Cohn-Elkies port, E8Theta,
MassFormula, CohnElkiesBesideWeil). The existing `packing/CONNECTIONS.md` already records the Cohn-Elkies-vs-Weil dictionary as
analogy only; nothing below overturns that. Weil side recalled: `weilForm x g = 2 M0(g)^2 + (1/pi) int_0^inf ghat^2 k - 2 sum_{n<=x} Lambda(n) n^{-1/2} A_g(log n)`
(`Definitions/Def_RH_Thesis_WeilForm.lean`).

## Verdict up front
No lemma in this tree proves, or reduces, Weil positivity at a support. The magic-function mechanism needs a (quasi)modular form
whose Laplace transform has an *exact finite-difference identity* (periodicity of phi0 under z -> z+1 produces the `sin^2(pi u/2)`
double zeros at the lattice radii). The zeta zeros are not on a lattice, and no analogous periodic/modular object is available for
the Weil distribution. Honest value: (i) sign-certificate *technology* (modular-form positivity on the imaginary axis, q-series tail
bounds, exact-integer coefficient certificates), (ii) the abstract dual-certificate shape, (iii) a clean 1-D Fourier-positivity
lemma (already shared in `CohnElkiesBesideWeil.lean`).

## (1) How Viazovska's magic function is built (exact names)
Chain, all in `SP/Dim8/MagicFunction/`:
* `g : 𝓢(R^8, C) := (pi I/8640) • a - (I/(240 pi)) • b` (`g/Basic.lean`; `g_zero : g 0 = 1`, `fourier_g_zero`). `a` is the +1 and `b` the -1
  Fourier eigenfunction: `eig_a : fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) a = a` (`a/Eigenfunction/FourierPermutations.lean`); `b` analogous (`b/Eigenfunction/`).
  Both are defined as contour integrals `I1..I6 / J1..J6` of `phi0''`, `psiI'`.. against Gaussians `exp(i pi r^2 z)`; eigenfunction property by
  the Fourier permutation of the six pieces (`PermI12*`, `PermI5*`, `PermJ12*`, `PermJ5*`, Gaussian Fourier in `b/Eigenfunction/GaussianFourier.lean`).
* Radial profile `gRadial : 𝓢(ℝ,ℂ)` with `g x = gRadial (‖x‖^2)` (`g_apply_eq_gRadial_norm_sq`, `g/CohnElkies/Defs.lean`).
* **The sign mechanism (the part worth stealing):** for `u > 2`,
  `gRadial u = (pi/2160) sin(pi u/2)^2 * int_0^inf A(t) exp(-pi u t) dt` (`gRadial_eq_integral_A`, `g/CohnElkies/IntegralA.lean`), from the
  Laplace forms `aRadial_eq_laplace_phi0_main` (`a' u = 4I sin^2(pi u/2) int t^2 phi0''(I/t) e^{-pi u t}`, `g/CohnElkies/LaplaceA/LaplaceRepresentation.lean`,
  blueprint "prop:a-double-zeros") and `bRadial_eq_laplace_psiI_main`. So `(gRadial u).re <= 0` for `u >= 2` iff the kernel `A < 0`:
  `gRadial_re_nonpos_of_two_lt`, `..._of_two_le` (`g/CohnElkies/SignConditions.lean`). The same file derives `fourier_g_nonneg` via `B > 0`.
  Final packaging: `g_cohnElkies₁ : ∀ x, ‖x‖ ≥ sqrt 2 → (g x).re ≤ 0`, `g_cohnElkies₂ : ∀ x, (𝓕 g x).re ≥ 0` (`g/CohnElkies/TheoremG1.lean`),
  `scaledMagic`, `scaledMagic_ratio` (`Dim8/ScaledMagic.lean`), `SpherePackingConstant_le_E8Packing_density` (`Dim8/UpperBound.lean`), `MainTheorem` (`Dim8/MainTheorem.lean`).
* **The kernel inequalities** `A_neg : 0 < t → A t < 0` (`IneqA.lean`) and `B_pos` (`IneqB.lean`), via `A_eq_neg_mul_FG_div_Delta`,
  `A t = -t^2 (F + c G)/Delta` on the imaginary axis, with `F := (E2*E4 - E6)^2`, `G := H2^3 (2 H2^2 + 5 H2 H4 + 5 H4^2)`, `Delta_fun`
  (`SP/ModularForms/FG/Basic.lean`) and `FG_inequality_1/2` (`SP/ModularForms/FG/Inequalities.lean:580,614`).
* **The positivity engine for those inequalities** (modular-form MLDE + monotone ratio, no numerics):
  `L10 := D F * G - F * D G` (`FG/Basic.lean`), `L₁₀_pos : ResToImagAxis.Pos L₁₀` (`Inequalities.lean:23`) from
  `antiSerreDerPos {F} {k} (hFderiv : MDiff F) (hSDF : ResToImagAxis.Pos (serre_D k F)) (hF : ResToImagAxis.EventuallyPos F) : ResToImagAxis.Pos F`
  (`SP/ModularForms/Derivative.lean:704`; integrating factor `Delta(it)^{-k/12}`); then `deriv_FmodGReal_neg`, `FmodG_strictAnti`, `FmodGReal_lt_rightLimitAt_zero`
  (strictly decreasing ratio F/G on `(0,inf)` with explicit limits) give `FG_inequality_1/2`. Defs: `ResToImagAxis.Real/Pos/EventuallyPos` (`ModularForms/ResToImagAxis.lean:134-155`), closed under `+`, `*`, positive scalar (`.add/.mul/.smul`).

**Could the mechanism build a Weil certificate? Honest answer: not directly.**
(a) Magic function = a *test function* with prescribed signs, dual to a point configuration (lattice). Weil needs a *positive-definite distribution* on `[-2L,2L]`
(equivalently a positive measure by Krein). The Laplace trick "sign-definite kernel x sin^2 factor => sign-definite function" gives sign of a Laplace transform;
Weil positivity is positivity of a quadratic form in `g`, a different type of statement.
(b) The `sin^2` double zeros come from `phi0(z+1)=phi0(z)` plus a finite-difference identity; the Weil analogue of the zero set (zeta zeros) is not periodic.
(c) The one transferable *shape*: write the arithmetic side of the Weil distribution as a Laplace/Mellin integral of an explicit kernel and prove its sign by a monotone-ratio
argument. For the archimedean kernel this is the Gauss-Binet representation of the digamma (Mathlib has `Complex.digamma`, `Analysis/SpecialFunctions/Gamma/Digamma.lean`); the prime comb has the
sign of `Lambda >= 0` so it is a negative atom sum; the difficulty is that the two have opposite sign, which is exactly the content of RH, and no MLDE is available to compare them.

## (2) Fourier interpolation / sign-uncertainty
`grep -ri "interpolation|uncertainty|Radchenko"` finds only a docstring hit in `SP/Dim24/Uniqueness/BS81/LP/Gegenbauer24/F24Coefficients.lean`. There is **no** Radchenko-Viazovska
interpolation basis and **no** Cohn-Goncalves +1/-1 sign-uncertainty lemma in the tree (the dim-12 uncertainty principle is not formalised). The ingredients such a formalisation would
need are present (Gamma(2) theta machinery: `SP/ModularForms/JacobiTheta.lean`, `ThetaDerivIdentities.lean`, `H2, H4`, Serre derivative `serre_D`, `Derivative.lean`), so this is an open
opportunity, not a ready lemma. Relevance to the core: sign-uncertainty bounds an *extremal* constant for a function with `f<=0` / `fhat>=0` type signs; Weil positivity is not an
extremal problem of that type (it is a quadratic form non-negativity). Only if one rephrases "positivity certificate at support L" as an extremal sign problem for `g * g~` would it matter.

## (3) General reusable lemmas
* `cosTransform_autocorr_of_even` / `cosTransform_autocorr_nonneg` (ported, in `packing/CohnElkiesBesideWeil.lean`): `FT(g * g~) = (FT g)^2 >= 0` for compact even `g`. This is the only
  genuinely shared piece with `weilForm`; `weilForm_eq_autocorr` writes the Weil form as a linear functional of `f = g * g~`, whose Fourier side is automatically `>= 0`. Not new.
* `SchwartzMap.poissonSummation_lattice (f) (v)` (`SP/CohnElkies/PoissonSummationGeneral.lean:293`), lattice Poisson with a **shift** `v` (a "weighted" theta). In 1-D this duplicates
  Mathlib's `SchwartzMap.tsum_eq_tsum_fourier` (`Mathlib/Analysis/Fourier/PoissonSummation.lean:220`); the new content is dimension `d` and general `ZLattice`, useful for E8/Leech theta (rank-8
  theta is still missing, per `CONNECTIONS.md` section 1), not for the Weil form. Its Weil counterpart (explicit formula / Poisson on the idele class group) is not in either library.
* Certificate arithmetic for `q`-series inequalities, `SP/Dim24/Inequalities/`: `Certificate/ZVArith.lean` (truncated integer list ring, `mulZV`, `coeffZV_mulZV`, `NVarphi=50`),
  `AppendixA/PolyOfCoeffsLemmas.lean` (`absBound`, `eval₂_polyOfCoeffs_ge_sub_absBound`, `eval₂_polyOfCoeffs_nonpos_of_forall_coeff_nonpos`),
  `AppendixA/GeometricTailBounds.lean` (`powGeomTerm`, `powGeomRatio`, `tsum_powGeomTerm_tail_le`, `..._two_mul`: **ported below**), `AppendixA/ExpBounds.lean`
  (`exp_lower_bound_range`, `exp_neg_two_pi_lt_one_div_535`), `AppendixA/QSeriesTailBounds.lean` (`powGeomTail_bound_eps`). This is exactly the "series + tail + exact rational coefficients"
  style our Weil certificates (digamma node bounds, `decide +kernel` LDL) already use; it is the most portable engineering in the tree.
* Schwartz-function estimates for Gaussians against contour integrals: `SP/MagicFunction/PolyFourierCoeffBound.lean`, `SP/Integration/*` (Fubini on `(0,1]`, differentiation under the integral,
  endpoint integrability); generic, but our Weil statements are on compactly supported windows and do not need Schwartz decay.
* Modular-form positivity via q-expansion coefficient signs: no clean "all coefficients >= 0 => positive on imaginary axis" lemma beyond `ResToImagAxis.Pos.*` closure; the Dim24
  `Ineq2`/`VarphiNeg` files prove specific q-series inequalities by table certificates (`PsiInumCoeffsTable`, `Ineq2/GeOnePsiSnumTables`).

## (4) LP / positivity duality
* Cohn-Elkies in Lean: `LinearProgrammingBound` (`SP/CohnElkies/LPBound.lean:480`, `LinearProgrammingBound'`), proved from `poissonSummation_lattice`; ported as `cohnElkies_lp`.
  Equality case: `tight_forces_fourier_re_mul_norm_expSum_sq_eq_zero_of_ne_zero`, `tight_forces_lattice_re_eq_zero_of_ne_zero`, `tight_forces_of_sub_re_eq_zero`
  (`CohnElkies/EqualityCaseVanishing.lean`, `EqualityCaseCommute.lean`): complementary slackness (an optimal packing forces `f` to vanish on the lattice differences and `fhat` on the dual).
* Delsarte (sphere codes), `SP/Dim24/Uniqueness/BS81/LP/Delsarte.lean`: `IsDelsarteDual24 f a0 : ∀ finite C on the sphere, a0 |C|^2 <= Σ_{u,v∈C} f(<u,v>)` and
  `delsarte_bound_sphere24_real : |C| <= f(1)/a0` given `f <= 0` on `[-1,s]`. Here the positive-definite (Gegenbauer) half is a **hypothesis** (the Lean proof of it lives in `Gegenbauer24/`, `Thm13Certificate.lean`).
  **Ported abstractly below** as `card_le_of_dualCertificate`.
* Transfer: LP duality for packing is *primal = point sets, dual = test function with sign constraints*. Weil positivity is *primal = quadratic form on windows, dual = positive measure
  with prescribed Fourier transform on an interval* (Krein extension). Mathlib has no Bochner/Krein positive-definite-function theory (`grep` for "Bochner's theorem|IsPositiveDefinite" finds nothing relevant),
  so the dual statement `exists mu >= 0, mu-hat = u on [-2L,2L]` cannot yet even be stated from library lemmas. Complementary slackness would read: zeros of the certificate measure's spectrum sit at the
  zeta zeros; this is the analogue of "f vanishes on lattice radii", and again hinges on the zero set being known.
  *Correction (2026-11-08, Tom: "Yes, fix the line"):* true of Mathlib, no longer of the repo. Since unit 31 the repo has Prove2me's
  Bochner theory: `IsPositiveDefinite` (`Vendor/P2M/Definitions/Def_PositiveDefinite.lean`), `Bochner.bochner_theorem` (sealed as
  `RH.P2M.Bochner.bochner_theorem`), `bochner_L1_case`, `fejerDamp_isPositiveDefinite`, `fourierTransform_nonneg`, and
  `posDef_continuous_extension` (finite-sum positivity on all of ℝ extended to integrals; not Krein's interval extension). So the
  dual on all of ℝ can be stated; that is positivity of the full Weil distribution, i.e. RH. The interval dual (`mu-hat = u` on
  `[-2L,2L]`, Krein extension) still has no Lean anywhere in the repo (repo-wide grep 2026-11-08, matching
  `plans_2026-11-03/attack_thermal/LOG.md`).

## Ported (in this folder; `lake env lean` clean, scratch `#print axioms` = `[propext, Classical.choice, Quot.sound]`)
* `GeomTail.lean`: Geometric tail bound `sum_{m>=0} (N+m+1)^k q^(N+m) <= 2 (N+1)^k q^N` when `powGeomRatio q k N <= 1/2`
  (`tsum_powGeomTerm_tail_le`, `tsum_powGeomTerm_tail_le_two_mul`), namespace `RH.Thesis.PackingMine`. Mechanical de-`module` of the source; statements verbatim.
* `DualCertificate.lean`: `card_le_of_dualCertificate`: for finite `C`, kernel `K`, `a0>0`, `0<=d`, `K u u <= d`, `K u v <= 0` (`u != v`), `a0 |C|^2 <= Σ_{u,v} K u v` imply `|C| <= d/a0`.
  Generalised from `delsarte_bound_sphere24_real` (same proof, abstracted; not verbatim).

## Top 5 things to try (ranked by realistic payoff)
1. **Reuse the certificate toolkit for the open supports x > 2**: `GeomTail.lean` + `PolyOfCoeffsLemmas`/`ZVArith` give certified tails for the series in `archKernel` (Gauss-Binet digamma
   series) and for theta-type sums, replacing ad hoc tail estimates in the Weil certificates. Pure engineering, safe, directly on the "positivity certificate at a fixed support" path.
2. **State the Krein dual explicitly** (`exists positive measure mu, FT mu = weil distribution on [-2L,2L]`) as a Prop and prove the easy direction `mu >= 0 => weilForm >= 0` using
   `weilForm_eq_autocorr` + `cosTransform_autocorr_of_even` (the Fourier-side positivity is already proved). This is the actual Cohn-Elkies/Weil-shared skeleton; the harder direction needs Bochner-Krein, absent from Mathlib.
3. **Imitate the A(t) < 0 proof pattern for a one-parameter Weil slice**: e.g. the Gaussian/heat-kernel family (de Bruijn-Newman flow in `polya/`, `debruijn/`) where the relevant function is a positive
   combination of theta pieces; use `antiSerreDerPos`-style "Serre/heat-derivative positive + eventually positive => positive" (monotone-ratio via derivative sign). Gives a *family* result, not full Weil positivity.
4. **Use `card_le_of_dualCertificate` as the abstract pair-correlation step** (Montgomery / Odlyzko / Carneiro-Chandee-Littmann-Milinovich) once zeros are in a `Finset` of reals: yields conditional counting
   bounds on zeros of a given height window. Useful only conditional on points being real; does not prove RH.
5. **Formalise Radchenko-Viazovska / Cohn-Goncalves sign uncertainty on top of the present Gamma(2) theta tree**: a long shot, and relevant only if the certificate problem is recast as an extremal sign problem; flag as research, not
   a near-term closure route.

Not recommended: porting `Dim8/MagicFunction/**` (hundreds of contour-integral files) or `MainTheorem`; none feed the Weil form.
