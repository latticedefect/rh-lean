# Pólya probability, contraction, and prime-tail swing — 2026-09-06

RH remains unproved. The missing statement is still the uniform inequality

```
D_Phi(f) >= (1/8) Var_nu(f)
```

on every even smooth compact window, where
`dnu(w) = 4 cosh(w/2) Phi(w) dw`. The accepted preceding weighted identity
identifies its difference with the Weil form and proves the all-window gap
equivalent to the project's RH proposition.

## Formal additions and verification status

All three modules are accepted: `PolyaProbability` (12 public declarations),
`PolyaContraction` (14), and `PolyaKernelComparisonObstruction` (10). All 36
passed warning-free selected-file checks and a combined isolated axiom audit.
Every complete axiom report contains only `propext`, `Classical.choice`, and
`Quot.sound`.

All 11 actual guarded Lean MCP requests passed, including full diagnostics
for all three files and the main probability, variance, integrability,
summability, contraction, and obstruction theorems. Both sessions exited zero
and the final host Lean/Lake process check was empty. Exact source, receipt,
and cache hashes are checked in the acceptance manifest. Three imports and
36 queries were added to Gate, matching the passed isolated audit; the full
Gate/project was not built.

Acceptance: `verification/September06PolyaProbabilityContraction.accepted-manifest.json`.
Recovery copy: `verification/September06PolyaProbabilityContractionRecovery/`.
Independent review: `verification/September06PolyaProbabilityContractionReview.md`.
Failed and intermediate attempts remain separately preserved.

`PolyaProbability.lean` constructs `polyaMeasure` using `volume.withDensity`.
It proves integrability and mass one of the nonnegative density, installs the
probability-measure instance, and proves that windows are integrable and in
`L²(nu)`. For an even compact window:

```
integral f dnu = 4 * poleMoment (Phi*f)
variance f nu = polyaVarianceCorrection f.
```

This supplies an actual positive probability measure for the Pólya side. It
does not identify a phase-weighted charged oscillator trace with that measure.

`PolyaContraction.lean` proves contraction of the actual full Lévy-plus-prime energy:

```
LipschitzWith 1 eta, eta(0)=0  =>  D_Phi(eta o f) <= D_Phi(f).
```

The composition need only be continuous and compactly supported. Its fixed
jump integrability, Lévy integrability, and both series' summability follow
by domination by the already finite energy of the original window. No
smoothness of the contracted function is assumed. This is the Markov
normal-contraction property on the demonstrated domain; closability, a closed
extension, a semigroup, and quantitative entropy decay are separate tasks.

`PolyaKernelComparisonObstruction.lean` tests the explicit candidate
`K(u)=exp(-u/2)/(1-exp(-2u))`. At the strictly interior pair
`a=4 log 2 > b=2 log 2 > 0`,

```
K(|a-b|)+K(a+b) = 2696/4095 < 85/8 = 4 cosh(a/2) cosh(b/2).
```

Thus the proposed direct pointwise product-kernel lower bound fails. The
module does not formalize identification of this elementary function with
the summed Lévy kernel and does not refute the integrated Pólya gap.

## What the new probes changed

The bounded probe uses at most 401 grid points and single-thread numerical
linear algebra. Combined Ritz minima cluster near `1/8`; their quadrature
errors and covariance rank truncation are not certified. A finite trial-space
minimum is not a global lower bound. Polynomial and Gaussian trial functions
also lie outside the currently proved compact-window identity domain.

Translated compact even bumps reveal the scale issue. At center `R=2`, the
approximate quotient is `0.018375` with prime-power indices through 2,
`0.023355` through 4, `0.119111` through 8, and `0.125546` through 16. These
are diagnostic floating-point values with very small tail variances.

The proposed theorem that every fixed finite prime cutoff has gap zero is
still unproved. It requires explicit estimates for the bump's normalization,
the singular small-shift Lévy integral, and the intervening and far regions.
The probe suggests that unbounded translations `log n` comparable to the
window's location matter; it does not establish that asymptotic statement.

The null-direction audit found a second domain issue. Mellin transforms of
even derivatives of Phi formally contain the factor xi, so they vanish at
the target zeros. But these derivatives are noncompact. They are not yet
proved equality modes for the full energy. Their weighted integrability,
cutoff convergence, and extension of the identity still need proof.

## Next mathematical targets

1. Control moving prime tails for arbitrary windows, rather than increase a
   fixed numerical cutoff. A candidate rate is
   `q(w) = sum_n [Lambda(n)/sqrt(n)] [Phi(w-log n)+Phi(w+log n)] /
   (4 cosh(w/2))`. Prime-number-theorem heuristics give `q(w) -> 1/8`:
   the main numerator is asymptotic to
   `exp(w/2) * integral exp(-v/2) Phi(v) dv = exp(w/2)/4`, while the
   denominator is asymptotic to `2 exp(w/2)`. This limit is not proved here;
   even its proof would not supply the global sharp inequality.
2. Make a quantitative path or operator comparison that controls both the
   central region and those tails with the sharp constant. The pointwise
   shortcut above cannot supply it.
3. For a packing/billiard route, construct the actual map from windows to
   independently controlled lattice or billiard data and prove its energy
   identity. Existing finite shell counts, positivity certificates, and
   geometric dictionaries do not yet give this map or a uniform remainder.

The vendored `StrongPNT/PNT5_Strong.lean:5911` contains `Strong_PNT` in the
sibling number-theory corpus, pinned to Lean 4.21.0; this project uses 4.28.0.
It is a candidate supplier requiring dependency, axiom, and porting checks,
not an accepted theorem in this project's current environment.

Detailed exploratory records are
`verification/September06PolyaComparisonAudit.md`,
`verification/September06PolyaComparisonProbe.py` and `.json`,
`verification/September06PolyaNullDirectionsAudit.md`, and
`verification/September06PolyaPrimeTailAudit.md`.

The root drives the research and independent review; GPT-5.6-Sol agents handle
the bounded proof and numerical assignments. Compilation is serialized, using
cached dependencies, two Lean threads, and the documented heavy-import memory
exception. Chapter 4 and previously accepted proof sources are preserved.

All three Sol agents completed their assignments and returned the compiler
lane. There is no active proof process. The next mathematical targets above
remain research work; no background continuation or RH proof is claimed.
