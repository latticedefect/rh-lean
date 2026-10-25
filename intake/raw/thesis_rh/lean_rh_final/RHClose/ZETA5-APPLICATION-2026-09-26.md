# ζ(5): implemented applications in RHClose

2026-09-26. Entry point: `import RHClose.Zeta5Application`.

## The one authorized temporary hole

The user explicitly requested using `sorry` at the already externally
proved ζ(5)-irrationality theorem, filling its local proof later.
`Zeta5Input.irrational_realZetaFive` is that single hole. Its statement is
exactly irrationality of the real series Σ n⁻⁵; `riemannZeta_five_eq`
proves agreement with Mathlib's complex `riemannZeta 5` without a hole.

External source: mo271/Zeta5, commit
`f19a1960609f7d38e7b63fd2acb05e6f60a7b741`,
`Apery.irrational_zeta5` / `Apery.irrational_five`.
That project is pinned to Lean 4.34.0-rc1; RHClose uses 4.28.0.
The external theorem's transitive local proof closure contains 209 Apery
modules and also imports `PrimeNumberTheoremAnd.Consequences`.
No full port or external proof rebuild was attempted. A direct check of
its definition file with the broad `import Mathlib` hit the 4096 MiB
import limit; the narrow-import definition bridge here passes.
This does not establish a mathematical or toolchain incompatibility.

Do not report the six downstream irrationality declarations as locally
sorry-free. Their axiom reports explicitly include `sorryAx`. Replacing
the one input proof with the compatible certified proof is the remaining
formalization task on that boundary, not a new RH hypothesis.

## 1. The actual photon series

`Zeta5Photon.photonFive` is the existing restricted divisor L-series
`LSeries (HeckeLOperator.sigmaRestricted N) 5`, not a fitted expression.
With κ_N=(1−N⁻⁵)(1−N⁻⁴), Lean proves

\[
\lambda_\gamma(5)=\kappa_N\zeta(5)\pi^4/90,
\qquad \lambda_\gamma(5)/\pi^4=(\kappa_N/90)\zeta(5).
\]

The actual `heckeL` operator action on its photon is connected by
`heckeL_five_photon`, for every supplied `HeckeTower` at prime level N.
The level factor is positive and rational. The normalized photon's
irrationality is proved equivalent to the external irrationality input;
the application is then made, including at N=167.

## 2. The actual archimedean kernel and its error bounds

Write M_p(a)=Σ_{n≥0}(n+a)⁻ᵖ. Reusing the existing `LevyEnergy.termK` and
`archKernel_series`, Lean proves for every real τ

\[
k(\tau)=k(0)+\frac{\tau^2}{4}M_3(1/4)
-\frac{\tau^4}{16}M_5(1/4)+R(\tau),
\quad 0\le R(\tau)\le\frac{\tau^6}{64}M_7(1/4).
\]

The proof establishes all three moment sums and the remainder sum as
summable; the remainder is an explicit sum of nonnegative rational
functions. These are global inequalities, not a numerical Taylor fit.

Two further exact evaluations give the coefficient:

\[
M_5(1/4)+M_5(3/4)=992\zeta(5),\qquad
M_5(1/4)-M_5(3/4)=\frac{10}{3}\pi^5.
\]

The first is even/odd series decomposition. The second uses Mathlib's
Bernoulli-polynomial sine-series theorem at x=1/4 and the exact rational
evaluation B₅(1/4)=−25/1024. Thus

\[
-M_5(1/4)/16=-31\zeta(5)-5\pi^5/48.
\]

`archKernel_zetaFive_lower` puts this explicit coefficient back into
the actual kernel bound. The irrationality consequence concerns the
coefficient after adding 5π⁵/48. It assumes no independence of ζ(5)
from powers of π or from the golden field.

## 3. The two locations are joined

`Zeta5Application.photon_archimedean_weight_five_weld` proves

\[
\kappa_N\left(-M_5(1/4)/16+5\pi^5/48\right)
=-2790\,\frac{\lambda_\gamma(5)}{\pi^4}.
\]

This equality does not depend on the external proof hole. It connects
one prime-side special value to one archimedean kernel coefficient.
`photon_and_archimedean_irrational` applies the single external input
to both sides' normalized quantities.

## 4. RH scope

The 3178-line controlling proof path was read in full before this edit,
and the actual `ClippedGlobalClose.ClippedCompleteWaveLimits` type and
its consumer were inspected. They require two all-window cofinal
comparisons for the same coefficient map: covariance and orientation
energy. The special-value identity above does not supply either
comparison or prove the all-window `1/8` inequality. No `sorry` was
added to an RH conclusion or to those transfer hypotheses.

The remaining question for this direction is whether the exact kernel
estimate and weight-five identity help construct that full comparison.
An irrational coefficient alone supplies neither its sign nor uniformity.
The new results are imported through the selected entry module above;
the large legacy umbrella and Gate were not edited or rebuilt.

## 5. Current verification

All five new modules and the independent import-only axiom audit pass
the current Lean 4.28 compiler using cached dependencies only.
There are **33 public declarations**: **27 use only the standard axiom
trio**, and **6 depend on the one authorized external `sorry`**. The
source census finds exactly one tactic `sorry` across the five modules.

Receipts are under `verification/September26Zeta5/`:
`Axioms.lean`, the complete axiom output, `axiom_manifest.json` with
source hashes and expected dependency sets, and selected-file logs.
The general archimedean import exceeded 4096 MiB and was checked in the
existing single serialized 6144 MiB lane. No compiler workers overlapped;
no full build, dependency regeneration or toolchain installation occurred.
Failed attempts remain distinct from the final accepted outputs.

For a selected recheck, use `check_selected.py MODULE --memory 6144`
from `lean_rh_final`, after confirming exclusive compiler ownership.
The source-first audit skill was used only for dependency/status auditing;
the explicit user instruction authorized the proof edits and temporary hole.
