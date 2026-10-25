# Pólya derivative null directions: bounded audit

Date: 2026-09-06. This was a read-only mathematical/API audit except for this note. No Lean,
MCP, build, numerical experiment, or source-file edit was run.

## Conclusion

Mathematically, every even derivative of the Pólya kernel is a zero-side null function. With

\[
M_g(\rho)=\int_{\mathbb R}g(w)e^{(\rho-1/2)w}\,dw,\qquad z=\rho-\tfrac12,
\]

integration by parts gives

\[
M_{g^{(k)}}(\rho)=(-z)^kM_g(\rho).
\]

Since `PolyaTransform.polyaTransform_holds` proves
`M_Phi rho = (1/2) * xi rho` for every complex `rho`, it follows that

\[
M_{\Phi^{(2m)}}(\rho)=z^{2m}\,\xi(\rho)/2.
\]

Thus `Phi^(2m)` is null at every xi zero, unconditionally. Consequently its `zeroBilinear`
pairing with any function and its diagonal `zeroForm` are exactly zero. This does **not** yet
give `weilForm x (Phi^(2m)) = 0` in the current API: the proved bridge from `zeroForm` to
`weilForm` requires a compact `IsWindow`, whereas `Phi^(2m)` is noncompact.

The derivative family therefore explains the numerical near-saturation as a threshold-null
family in a natural enlarged Schwartz/finite-energy domain. It does not prove the desired
lower bound. On the current compact-window domain the ratios
`Phi^(2m) / Phi` are not windows, so they are not literal equality cases of `PolyaGap`.

## Exact constants and signs

The sign is fixed by `Annihilator.mellinWindow_deriv'`: one derivative contributes
`-(rho - 1/2)`; an even derivative contributes the positive power
`(rho - 1/2)^(2m)`. For

\[
g_m=\Phi^{(2m)},\qquad f_m=g_m/\Phi,
\]

the pole moment, after the same justified integrations by parts, is

\[
M_{g_m}(0)=(-(-1/2))^{2m}M_\Phi(0)=4^{-m}\cdot\frac14=4^{-(m+1)}.
\]

Writing
`I_m = poleMoment (fun w => (g_m w)^2 / Phi w)`, the correction in
`PolyaWeightedIdentity` would be

\[
V_\Phi(f_m)=4I_m-16M_{g_m}(0)^2=4I_m-16^{-m}.
\]

If the existing infinite weighted identity is extended to this noncompact finite-energy domain,
zero-side nullity forces the exact equality

\[
D_\Phi(f_m)=\frac18V_\Phi(f_m)=\frac12I_m-\frac{1}{8\,16^m}.
\]

For `m = 1`, `poleMoment Phi'' = 1/16` and
`D_Phi(Phi''/Phi) = I_1/2 - 1/128`. This is the normalization seen by the exploratory probe.

More generally, for a real polynomial `P`,

\[
g_P=P(\partial_w^2)\Phi,\qquad
M_{g_P}(\rho)=P((\rho-1/2)^2)\xi(\rho)/2,
\]

so the finite span of the even derivatives is zero-side null. An improved coercive estimate
strictly above `1/8`, or inversion of the shifted form, would have to remove/quotient these
directions in the enlarged domain. Orthogonality is not required merely to state nonnegativity
at the sharp constant. For compact cutoffs these modes should instead form approximate equality
sequences, so no positive uniform margin above `1/8` should be expected.

There is an even larger formal null ideal. Bilateral convolution on the log variable satisfies
`M_(Phi ⋆ h) = M_Phi * M_h` when Fubini is justified, so every convolution `Phi ⋆ h` is also
null on the xi divisor. The project has convolution machinery for autocorrelation, but the
search found no theorem identifying `mellinWindow` of additive convolution with the product of
the two window transforms. Such convolutions are again noncompact even for compact `h`; they do
not enlarge the *proved compact-window* equality set without a separate domain/limit theorem.

The existing `RiemannHypothesis.Annihilator.annihilatorOp` is related but points in the opposite
direction: `Annihilator.lean:220-299` applies a polynomial in even derivatives to a compact
window and multiplies its Mellin transform by an explicit polynomial. It is used to kill a
chosen finite list of spectral points. Applying the same polynomial calculus to `Phi` would
preserve nullity at *all* xi zeros, but the current theorems require the input to be an
`IsWindow`, so they cannot be invoked on `Phi` directly.

Accordingly, “infinite-dimensional eigenspace” is not yet a theorem about the full Pólya energy.
What is established algebraically is a large zero-side family. Calling it an energy eigenspace
requires: membership in the full Levy and prime form domains, convergence of compact cutoffs,
and extension of the weighted identity. If those hold for all polynomial derivative modes (or
for a convolution class), `1/8` is an essential/infinitely-degenerate threshold and any
finite-block strict-margin certificate must lose its margin as the trial spaces exhaust those
modes.

## Existing API and the real analytic gap

- `RiemannHypothesis/PolyaTransform.lean:702-716` proves the entire transform identity and
  `polya_isNullOnZeros` for `Phi`.
- `RiemannHypothesis/Annihilator.lean:73-187` proves the first- and second-derivative Mellin
  multipliers for compact smooth functions.
- `RiemannHypothesis/TaperAssembly.lean:146-169` already iterates the even multiplier for every
  compact window.
- `RiemannHypothesis/ZeroSideForm.lean:87-108,215-226` defines the zero forms and proves that a
  null first leg pairs to zero. Its `zeroForm_eq_weilForm` theorem is explicitly window-only.
- `RHClose/PolyaWeightedIdentity.lean:34-77` proves
  `W(Phi*f) = D_Phi(f) - (1/8)V_Phi(f)` for compact smooth even `f`; lines 86-98 prove the
  quotient bridge only when the numerator is already compact.

The missing Lean input is a noncompact integration-by-parts package for Pólya derivatives.
`polya_smooth` and `polya_decay_two_sided` currently give smoothness and a doubly exponential
bound for `Phi`, but there is no packaged bound or Mellin-integrability theorem for its iterated
derivatives. The explicit theta series makes those estimates true, but they must be proved;
using `Annihilator.mellinWindow_deriv'` directly would silently assume compact support.

## Oscillator/lattice route

`RHClose/PolyaCasimir.lean:104-128` proves

\[
2\Phi=-\tfrac12(-\partial_w^2+\tfrac14)K=-\tfrac12A^\dagger A K
\]

for the positive theta kernel `K`. `RHClose/ThetaKernelTransform.lean:221-243` proves the
corresponding transform identity only on `Re rho > 1`. The available positive factorization
`RiemannHypothesis/Oscillator.lean:192-245` is the local form
`integral (-f''+f/4)f = integral (Af)^2`. It is not a factorization of the Pólya jump form:
the latter has the logarithmic-Gamma archimedean symbol plus discrete prime translations.
`RiemannHypothesis/Retirement.lean:360-375` already records this exact mismatch.

The sphere-packing bridge supplies the identity between the two Jacobi theta functions,
nonvanishing, and exponential estimates (`RHClose/ThetaBridge.lean`). No inspected theorem
transfers a lattice/magic-function square or a Poincaré inequality to the full Pólya energy.
Thus the Casimir identity gives the correct transform polynomial and useful decay machinery,
but no lower bound by itself.

## Bounded next target

The most honest derivative target is a small `PolyaNullDirections.lean` module with:

1. a reusable whole-line integration-by-parts lemma
   `mellinWindow_deriv_of_integrable_tendsto`, whose hypotheses explicitly require
   differentiability, Mellin integrability of `g` and `deriv g`, and vanishing of
   `g(w) * exp((rho-1/2)w)` at both ends;
2. the iterated even multiplier under corresponding derivative hypotheses;
3. `polyaEvenDeriv_isNullOnZeros`, after separately proving the needed derivative decay for
   the theta series; and
4. `zeroBilinear_polyaEvenDeriv` as the immediate use of
   `zeroBilinear_eq_zero_of_null`.

This is provable and validates the null-space claim without adding RH. The useful closing
consequence is diagnostic: any proposed factorization of
`D_Phi - V_Phi/8` on the enlarged domain must annihilate these modes. Establishing Markov
normal-contraction for the actual full Pólya jump energy is a stronger next structural result
for the lower-bound route: squared differences immediately contract under a 1-Lipschitz map,
and the existing continuous compact-support jump integrability plus domination should extend
the Levy and prime summability beyond smooth windows. It still does not supply the spectral
gap, but it would establish the Markov property on the demonstrated finite-energy domain.
Closability, construction of a closed extension, and its semigroup remain separate analytic
steps; normal contraction alone does not supply them.
