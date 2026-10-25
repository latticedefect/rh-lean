# Null-mode structure swing: translations, cuts, and factorization constraints

Date: 2026-09-06.  This is a bounded source and mathematical audit.  No Lean, MCP, Sage,
build, or numerical process was run.  Statements called “source-proved” below were inspected
in their existing Lean bodies; this pass is not a fresh certification.

Path convention: `RHROOT` means `thesis_final/16_riemann_hypothesis`, and unprefixed `sage/`,
`notes/`, and `lean_rh_final/` paths are beneath that root.

## Existing experiments already tried the obvious spectral test

The derivative-mode near-null calculation should not be repeated.  The saved instrument
`sage/272_ladder_grid.sage:1-5,62-105` compares the low finite-window eigenvectors with
`Phi`, `Phi''`, `Phi''''`, and the odd `Phi'`; its receipt records high overlaps but is a
finite numerical calculation.  More decisively, the later ledger
`RHROOT/proof.md:26345-26370` records that the four-derivative exterior pencil missed the true
lowest eigenvalue by about a factor 4900 at `x=5`.  It then identified symmetrized translates,
not a short derivative basis, as the intended family.

That translate test was registered but never completed.  `sage/275_translate_pencil_arb.sage:
1-5,92-101,134-189` defines

\[
T_a(w)=\Phi(w-a)+\Phi(w+a)
\]

and an exterior Gram pencil.  The only saved output,
`sage/_out/275_translate_pencil_arb.stdout.txt`, stops after 29 of the planned 55 pairings;
there is no final JSON result.  Moreover, interval-valued integrands evaluated at fixed
Gauss--Legendre nodes do not by themselves enclose quadrature or theta-series truncation error.
The incomplete run is evidence about neither convergence nor a certified bound.

`sage/268b_goldstone_radical_gate.sage:1-6,49-90` already checked the basic mixed relation
numerically for `Phi` against two compact test functions.  Its receipt reports residuals around
`10^-32`.  Current source supersedes the need to infer that relation from numerics:
`RiemannHypothesis/PolyaTransform.lean:702-721` proves the full Mellin identity,
`polya_isNullOnZeros`, and the unconditional cut identity for `Phi`.

## The translate orbit is unconditionally zero-side null

Put `z = rho - 1/2`.  Whenever the elementary translation change of variables is justified,

\[
M_{\Phi(\cdot-a)}(\rho)=e^{az}M_\Phi(\rho),\qquad
M_{\Phi(\cdot+a)}(\rho)=e^{-az}M_\Phi(\rho).
\]

The source-proved identity `M_Phi(rho)=xi(rho)/2` therefore gives

\[
M_{T_a}(\rho)=2\cosh(az)M_\Phi(\rho)=\cosh(az)\xi(\rho). \tag{1}
\]

Thus every real translate parameter `a` gives `IsNullOnZeros T_a`, without RH.  This is
stronger than the statement `zeroForm T_a = 0`: its Mellin factor vanishes separately at each
xi zero.  By `RiemannHypothesis/ZeroSideForm.lean:217-226`, it follows termwise that

\[
\operatorname{zeroBilinear}(T_a,h)=0 \tag{2}
\]

for every second leg `h`.  No positivity or Cauchy--Schwarz argument enters (2).

Differentiating (1) formally at `a=0` recovers the prior even-derivative family:

\[
\partial_a^{2m}T_a\vert_{a=0}=2\Phi^{(2m)},\qquad
M_{\Phi^{(2m)}}(\rho)=z^{2m}\xi(\rho)/2.
\]

The translate orbit contains more information than any fixed derivative truncation; the latter
is only its Taylor jet at zero.  Formalizing this requires decay sufficient to interchange
translation/differentiation and the Mellin integral, but the zero mechanism itself is simply
the factor `xi(rho)`.

## What mixed nullness gives, and what quadratic zero does not

`ZeroSideForm.zeroBilinear` is
`sum_rho divisor(rho) * Re(M_g(rho) M_h(rho))`, not a Hermitian sum of absolute squares
(`RiemannHypothesis/ZeroSideForm.lean:87-96`).  Off RH it can be indefinite.  Consequently:

* a bare equality `zeroForm g = 0` does **not** imply
  `zeroBilinear g h = 0` for all `h` unless positivity is already known;
* the translate and derivative conclusions avoid that circularity because their Mellin
  transforms vanish at every zero separately; and
* quotienting a symmetric bilinear space by its radical removes degeneracy but does not change
  its positive and negative directions.  Positivity of the quotient is equivalent to positivity
  of the original form on that domain.  On all compact windows that is the Weil criterion, hence
  an RH-equivalent statement rather than a new proof.

There is also no operator eigenvector yet.  Equations (1)--(2) give a weak null direction for a
form.  Writing `H f_a=0` requires a closed represented form, membership of `f_a` in the operator
domain, and the representation theorem.  The finite resolvent theorem
`RiemannHypothesis/SignResolvent.lean:127-166` assumes every eigenvalue is nonzero, so any attempt
to apply that mechanism to an operator carrying these modes must first quotient/project the
kernel or use a reduced resolvent.

## Domain obstruction for the weighted Pólya identity

Set

\[
f_a(w)=\frac{T_a(w)}{2\Phi(w)},\qquad f_0=1.
\]

Then `Phi*f_a=T_a/2`, but `f_a` is noncompact.  The exact identity
`PolyaWeightedIdentity.weilForm_eq_polyaWeightedEnergy_sub_correction` assumes
`IsWindow x f` (`RHClose/PolyaWeightedIdentity.lean:52-60`), so it cannot presently be applied
to any nonzero `a`, nor to `Phi^(2m)/Phi`.  Smallness of `a` does not fix compact support.

There is a second, less cosmetic issue.  The leading `n=1` Pólya tail suggests
`T_a(w)^2/Phi(w)` is integrable at `+infinity` only while roughly
`|a| < (log 2)/2`; beyond that threshold its dominant double-exponential exponent reverses
sign.  This tail threshold has not been source-proved here, but it warns against treating the
whole translate orbit as a variance-form domain.  A small open interval of translations may be
enough for Taylor constraints, yet even that needs a proved integrability/closed-form extension.

The proved compact result is weaker and clean: `PolyaMixedCutoff.weilFormBilinear_cutoff_tendsto_zero`
at `RHClose/PolyaMixedCutoff.lean:145-202` says expanding compact cutoffs of `Phi` pair to zero
against each fixed compact window.  It is a mixed limit, not diagonal convergence of every
translated quotient.

## Exact cut structure

For a measurable set `I`, write `I_a=cutIn T_a I` and `O_a=cutOut T_a I`.
`ZeroSideForm.zeroForm_cutIn_eq_cutOut` (`RiemannHypothesis/ZeroSideForm.lean:243-275`) proves,
for a Mellin-integrable null function,

\[
Q(I_a)=Q(O_a). \tag{3}
\]

At each zero the stronger pointwise relation is
`M(I_a)=-M(O_a)`.  Therefore, whenever the relevant zero series are absolutely summable,
polarization for two translate parameters gives the full block identity

\[
B(I_a,I_b)=B(O_a,O_b)=-B(I_a,O_b)=-B(O_a,I_b). \tag{4}
\]

This uses only nullness, integrability of the cuts, and bilinearity.  It uses neither RH nor
positivity.  Equation (3) is already source-proved for each diagonal; packaging (4) as a Lean
theorem would require the existing summability hypotheses used by `zeroBilinear_add_left` and
`zeroForm_add`, rather than silently distributing nonsummable `tsum`s.

## Falsifiable constraint on a packing or graph factorization

Suppose a proposed exact positive factorization represents the relevant bilinear form on these
cuts as

\[
B(g,h)=\langle Fg,Fh\rangle_{\mathcal H},
\]

where `F` is the claimed packing/graph feature map.  Then (2) forces `F(T_a)=0`; hence

\[
F(O_a)=-F(I_a)
\]

and its three measured block Gram matrices must satisfy the entrywise, all-shifts constraint

\[
\boxed{G^{II}_{ab}=G^{OO}_{ab}=-G^{IO}_{ab}}. \tag{5}
\]

This is a sharper falsifier than comparing only the lowest eigenvalue.  For any two or three
disclosed shifts, one failed entry of (5), beyond a rigorous error enclosure, rejects the claimed
exact factorization or its domain/normalization.  The unfinished 275 run computed an exterior
matrix and an unrelated interior `L2` matrix; it did not test (5).

For a connected weighted graph whose Dirichlet features are point-evaluation differences of the
ground-state variable `f=g/Phi`, (5) has an especially concrete infinitesimal consequence.  Every
positive edge `(i,j)` must obey, for all sufficiently small `a` in the form domain,

\[
\frac{\Phi(w_i-a)+\Phi(w_i+a)}{2\Phi(w_i)}
=\frac{\Phi(w_j-a)+\Phi(w_j+a)}{2\Phi(w_j)}.
\]

Twice differentiating at zero gives the exact necessary condition

\[
\Phi''(w_i)\Phi(w_j)-\Phi''(w_j)\Phi(w_i)=0. \tag{6}
\]

Higher even derivatives give further minors.  A proposed connected sampling graph with even one
positive edge violating (6) cannot be an exact positive factorization of the extended residual.
A factorization may evade this only by explicitly quotienting the null orbit, changing its
feature map/domain, or being signed/indefinite; those are substantive model changes and should
be stated.

The best bounded next test is therefore not another near-saturation spectrum.  It is to take the
root's concrete finite packing/graph candidate, compute `GII`, `GOO`, and `GIO` for two disclosed
symmetrized translates using the same normalization, and certify (5), or exhibit one exact/nonzero
minor of the form (6).  Passing this test would establish compatibility with the unconditional
null structure only; it would not establish positivity or RH.
