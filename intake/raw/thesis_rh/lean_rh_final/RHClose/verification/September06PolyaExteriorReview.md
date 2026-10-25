# Pólya exterior and sharp-threshold review (2026-09-06)

## Scope

This is a read-only mathematical audit except for this note. No Lean, MCP,
build, or numerical process was run. RH remains unproved. The purpose is to
identify what the accepted moving-prime results can actually feed into the
sharp inequality, and where an exterior/Schur or derivative argument still
needs new mathematics.

The exact formal target is in `RHClose/PolyaWeightedIdentity.lean:34-56`:

\[
  W(\Phi f)=D_\Phi(f)-\frac18V_\Phi(f).
\]

The probability interpretation is proved in
`RHClose/PolyaProbability.lean:23-30,90-122,196-215`: the density is

\[
  \rho(w)=4\cosh(w/2)\Phi(w),\qquad \int\rho=1,
\]

and `variance_eq_polyaVarianceCorrection` identifies `V_Phi` with variance
for every even compact window. `PolyaWeightedIdentity.polyaGap_iff_rh`
(`:102-119`) proves that the desired all-window gap is equivalent to RH.

## A stronger use of the continuum prime model

Put

\[
 J_f(u)=\int_{\mathbb R}\Phi(w)\Phi(w+u)
             (f(w)-f(w+u))^2\,dw
\]

(`WeightedJumpIdentity.weightedJump`,
`RHClose/WeightedJumpIdentity.lean:40-42`). Define the continuum replacement
of the prime energy by

\[
 E_c(f)=\int_0^\infty e^{u/2}J_f(u)\,du
       =\int_1^\infty x^{-1/2}J_f(\log x)\,dx.
\]

This is the exact `dx` model for the discrete form

\[
 D_p(f)=\sum_n\frac{\Lambda(n)}{\sqrt n}J_f(\log n),
\]

whose Lean definitions are
`PolyaPrimeEnergyLimit.fullWeightedPrimeTerm/fullWeightedPrimeEnergy`
(`RHClose/PolyaPrimeEnergyLimit.lean:31-38`). The already proved
`PolyaContinuousPrimeTail.Qcont_tendsto`
(`RHClose/PolyaContinuousPrimeTail.lean:185-213`) is the one-point rate
shadow of this continuum form.

There is an exact and useful form comparison. Let

\[
K(u)=\sum_{k\ge0}e^{-(2k+1/2)u}
     =\frac{e^{-u/2}}{1-e^{-2u}},\quad u>0.
\]

In fact the full geometric sum is not needed for the first theorem. The
`k=0` declaration already present in
`PolyaLevyEnergyLimit.fullWeightedLevyTerm` is

\[
 L_0(f)=\int_0^\infty e^{-u/2}J_f(u)\,du.
\]

For an even compact `f`, fold the line to `0<a<b`. Tonelli and the changes of
variables `(w,v)=(w,w+u)` give the following coefficients of
`Phi(a) Phi(b) (f(a)-f(b))^2`:

\[
\begin{aligned}
 D_{\rm arch}:&\quad 2\{K(b-a)+K(a+b)\},\\
 E_c:&\quad 2\{e^{(b-a)/2}+e^{(a+b)/2}\}
       =4e^{b/2}\cosh(a/2),\\
 \frac18\operatorname{Var}_\nu:&\quad
       8\cosh(a/2)\cosh(b/2).
\end{aligned}
\]

The last line uses the folded probability density
`2 rho(a)=8 cosh(a/2) Phi(a)`. Consequently

\[
 D_{\rm arch}(f)+E_c(f)-\frac18\operatorname{Var}_\nu(f)
 =S_{\rm arch}(f)\ge0,
\]

where the explicit reserve has folded kernel

\[
 2\bigl[K(b-a)-e^{-(b-a)/2}
       +K(a+b)-e^{-(a+b)/2}\bigr].
\]

Indeed, `K(u)>=e^{-u/2}`. Equivalently, before subtracting the reserve,
the two base exponentials in the archimedean kernel provide exactly the part
missing from the continuum prime coefficient:

\[
 2(e^{-(b-a)/2}+e^{-(a+b)/2})
 =4e^{-b/2}\cosh(a/2).
\]

Adding this to `4e^{b/2}cosh(a/2)` gives
`8cosh(a/2)cosh(b/2)`, with no loss in the constant. This is substantially
stronger than the false archimedean-only pointwise comparison refuted by
`PolyaKernelComparisonObstruction.not_folded_pointwise_domination`
(`RHClose/PolyaKernelComparisonObstruction.lean:105-114`). It uses the
continuum prime form as well as the archimedean form.

Equivalently, the folding calculation gives the particularly clean exact
identity

\[
 \boxed{\frac18\operatorname{Var}_\nu(f)=L_0(f)+E_c(f)}. \tag{A}
\]

All higher Lévy components are nonnegative. Thus the reserve is simply

\[
 S_{\rm arch}(f)=D_{\rm arch}(f)-L_0(f)
                 =\sum_{k\ge1}L_k(f)\ge0.
\]

The folded reserve kernel displayed above is the geometric sum of these
higher components.

Subject only to Tonelli/folding and splitting the proved summable Lévy series
at `k=0`,
the actual gap therefore has the exact decomposition

\[
 D_\Phi(f)-\frac18V_\Phi(f)
   =\underbrace{D_p(f)-E_c(f)}_{\text{von Mangoldt quadrature error}}
    +\underbrace{S_{\rm arch}(f)}_{\ge0}.                 \tag{1}
\]

This exact assembly was not found elsewhere in the corpus, but it reuses a
July continuum-prime model and the September Levy/probability machinery
itemized below.  It preserves the exact `1/8`, retains every prime cross term,
and reduces the problem to a specific arithmetic error rather than a generic
rate limit.

## Duplicate and reuse audit

A formula-and-alias search across `RHClose`, `RiemannHypothesis`,
`ClassicalRH`, the older `14_number_theory/rh_proof` tree, and the saved
Chapter 14/16 experiments found no earlier statement of the exact identity

\[
 L_0(f)+E_c(f)=\frac18\operatorname{Var}_\nu(f)
\]

for `weightedJump Phi f`.  There are, however, three substantial precursors
which should be cited and reused rather than rebuilt.

1. The earliest direct continuum-prime precursor located is
   `../sage/175b_weighted_absorb_room.sage:4-15,31-73,96-122` (2026-07-10).
   It compares

   \[
     \sum_n\frac{\Lambda(n)}{\sqrt n}A(\log n)
     \quad\hbox{with}\quad
     \int_0^L e^{u/2}A(u)\,du
   \]

   on tapered mirror carriers.  Its saved inference must not be reused:
   `../proof.md:17422-17444` records that integrating from `t=1` inserted a
   large `[1,2)` offset although the discrete sum starts at `n=2`, so the
   registered room comparison was malformed and its apparent decay was
   offset-dominated.  The ledger proposes a corrected partial-summation test
   at `../proof.md:17452-17463`; no corresponding `175c` source or receipt was
   found in the Chapter 16 Sage inventory.  This precursor uses the ordinary
   autocorrelation `A`, not the nonnegative ground-state jump `J_f`, and has
   neither `L_0` nor the probability variance.  The present
   `WeightedJumpIdentity.sqSubAutocorr_sub_pairSubCrossCorr_eq_half_weightedJump`
   (`RHClose/WeightedJumpIdentity.lean:101-106`) supplies exactly the
   diagonal-minus-autocorrelation subtraction absent there.

   The still earlier one-place trace density in
   `../../14_number_theory/proof_classical_rh.md:867-935` also contains
   the unitary dressing `e^(u/2)`.  It is a linear Connes trace formula
   against an arbitrary profile `F`, rather than the quadratic
   autocorrelation/jump form, so it fixes a normalization convention but is
   not an earlier proof of (A).

2. `../sage/255_levy_energy_identity.sage:2-19,41-55,96-130`
   (2026-09-01) is the direct Levy predecessor.  It rewrites the archimedean
   kernel with

   \[
     \rho(u)=\frac{2e^{-u/2}}{1-e^{-2u}},\qquad
     \lVert g\rVert^2-A_g(u)=\tfrac12\lVert g(\cdot+u)-g\rVert^2,
   \]

   and checks the frequency- and translation-side evaluations.  The receipt
   at `../proof.md:24933-24944` labels this computation-grade, with agreement
   to the stated quadrature errors.  It does not perform the ground-state
   substitution `g=Phi*f`, identify the normalized Pólya variance, or pair
   its base exponential with the continuum-prime exponential.  The accepted
   definitions `fullWeightedLevyTerm` and `fullWeightedLevyEnergy`
   (`RHClose/PolyaLevyEnergyLimit.lean:35-43`) are the formal source to reuse;
   their `k=0` term is precisely `L_0`.

3. The older q-lattice work supplies discretization techniques, not the
   missing positivity.  The q-lattice arch operator is built in
   `../../experiments/sage/ch14_number_theory/070b_positivity_transport.sage:70-119`;
   its receipt
   `../../experiments/sage/ch14_number_theory/_out/070b_positivity_transport.txt:6-20`
   reports relative
   error decreasing from `1.725415` at `q=2` to `0.001513` at `q=1.01` on a
   fixed 25-mode class.  The same source explicitly leaves the coupled
   interpolating family as hypothesis (c) at `:144-174`.
   `073_em_decompression_theorem.sage:8-29` derives the entrywise

   \[
     MA_q-MA=-\frac h4G+\frac{h^2}{12}(H/2-G/8)+O(h^4),
     \qquad h=\log q,
   \]

   and `074_alias_towers_and_pinch.sage` gives the related half-line Poisson
   alias decomposition.  These are useful templates for controlled
   Riemann-sum, Euler--Maclaurin, and alias-tail estimates.  Their `G/8`
   coefficient belongs to the local archimedean expansion and is not the
   Pólya variance identity above; none supplies the von Mangoldt quadrature
   sign in (1).

One earlier graph-form comparison is a recorded falsifier, not a bridge to
retry.  The sampled log-lattice map to graph Grams is in
`../../experiments/sage/ch14_number_theory/094_form_dictionary.sage:117-187`.
The saved output
`../../experiments/sage/ch14_number_theory/_out/094_form_dictionary.txt:11-25`
has soft/generic ratios
`1.0192, 0.1911, 1.4074, 1.7169, 1.1289`, correlation `0.7168`, relative
Frobenius residual `0.6973`, and bottom spectra separated by about seven
orders of magnitude.  Its final printed success paragraph at `:189-195`
contradicts those numbers.  The later authoritative ledger correction
`../../14_number_theory/README.md:6759-6795` says Shot 1 killed naive
cloud-to-cloud lattice sampling and Shot 2 recovered only bulk structure;
   the proposed replacement is a per-term ledger dictionary.

There is later form-level work, but it does not repair the rejected sampler.
The renormalized compression in
`../../experiments/sage/ch14_number_theory/077_renormalized_compression_form.sage:3-51`
uses bi-cutoff traces of cross-correlation profiles.  Its corrected ledger
status at `../../14_number_theory/README.md:4849-4906` reports an in-cone
finite instance on the codimension-two domain, but also a stable form residual
`||Q-Z||_F=0.399`, a fitted rung constant, unresolved boundary dressing, and
no all-window conclusion.  `079_rung_compression.sage:263-310` continues that
q-rung compression, again with one fitted scalar and finite matrices; it is a
different operator construction, not a recovered cloud dictionary.  Receipts
095/096 at `../../14_number_theory/README.md:6797-6896` move to de
Bruijn--Newman and Mazur--Eisenstein frames.  Receipts 100/101 at
`../../14_number_theory/README.md:7049-7119` return to the q-section and comma
operator, but leave the global resummation/identification as `Conjecture
Lambda` and then as the shallow-comma cancellation problem.  Thus no later
receipt found here supplies a repaired form map from graph squares to the
global Weil form.

The practical reuse boundary is therefore clear.  Reuse the July continuum
prime density, the September Levy decomposition, the current
`weightedJump` ground-state identity, and
`PolyaProbability.variance_eq_polyaVarianceCorrection`
(`RHClose/PolyaProbability.lean:196-215`).  Do not infer positivity from the
old raw-autocorrelation room experiment, and do not route arbitrary windows
through the rejected 094 cloud sampler.  A graph or Hecke contribution would
need the corrected per-term intertwiner and an independently proved residual
comparison.

## Why the accepted PNT estimate does not close (1)

`PolyaPrimeAbel.primeAbelDiscrepancy_eq`
(`RHClose/PolyaPrimeAbel.lean:39-101`) expresses a finite weighted quadrature
error against `psi(t)-t`. The uniform consequence
`PolyaPrimeAbelBound.exists_uniform_primeAbelDiscrepancy_bound`
(`RHClose/PolyaPrimeAbelBound.lean:89-112`) controls its absolute value by
`C/log(a)^2` times a weighted derivative integral. It supplies no sign.

For the direct weight `F(x)=x^(-1/2)J_f(log x)`, formal differentiation gives

\[
 F'(x)=x^{-3/2}\{J_f'(\log x)-\tfrac12J_f(\log x)\}.
\]

The proved `O(x/log(x)^2)` estimate therefore produces an error scale like

\[
 \int^\infty \frac{e^{u/2}}{u^2}
       (|J_f'(u)|+J_f(u))\,du.                           \tag{2}
\]

In contrast, the reserve kernel satisfies

\[
 K(u)-e^{-u/2}=\frac{e^{-5u/2}}{1-e^{-2u}}.
\]

Thus the direct absolute PNT-error estimate has a kernel of order
`e^(u/2)/u^2`, whereas the explicit reserve is only of order
`e^(-5u/2)`. Even the part carrying `J_f(u)` has this relative mismatch, and
the derivative term needs additional control. Consequently the present Abel
estimate does not give a direct pointwise domination of its absolute error by
the reserve. A structural integrated comparison special to the actual
`J_f`, using cancellations or another norm, is not ruled out.

This also gives a diagnostic limitation of the two accepted PNT asymptotics.
A nonnegative model coefficient sequence may be thinned by a relative factor
comparable to `1/log(n)^2`; its cumulative mass can retain ratio one and an
`O(x/log(x)^2)` error, while its moving prime form loses a relative `1/u^2`
at shift `u=log n`. That loss is much larger than the reserve kernel above.
This model does not alter the actual von Mangoldt function, and no explicit
test-function violation for the model is proved here. It therefore motivates,
but does not by itself prove, the claim that PNT data alone are insufficient.
The actual route still needs a zeta-specific sign, a positive identity, or a
structural estimate for `J_f` that uses more than the displayed PNT bound.

## Exterior/central Schur route

Equation (1) gives a sensible three-stage program:

1. formalize the continuum folded identity and the nonnegative reserve;
2. express the actual-minus-continuum term by quantitative Abel summation;
3. certify the remaining compact part and its coupling to the complement.

The reusable algebraic endpoint is
`RiemannHypothesis.FiniteCertificate.schur_nonneg`
(`RiemannHypothesis/FiniteCertificate.lean:78-89`). The larger theorem
`headCertificate_of_finite` (`:509-536`) demonstrates how a finite block,
complement lower bound, and cross estimate combine. Its current `quadForm`
is a different form, so it is a template rather than a direct application.

There is a sharp-threshold obstruction to stopping after asymptotics. In any
spatial core/tail decomposition, a test function supported wholly in the tail
has zero core component. Therefore a Schur argument must prove nonnegativity
of the tail diagonal block of the gap form itself. A lower bound tending to
`1/8` from below leaves that block potentially negative; no positive central
margin can repair a vector whose central component is zero. The small Pólya
mass of the tail is irrelevant because an admissible window can be rescaled
to put unit variance there. This agrees with
`September06PolyaSharpThresholdAnalysis.md` and makes its threshold warning
precise.

The best finite-certificate architecture is consequently three-way: a
spatial tail estimate for the residual in (1), a compact low-mode certificate,
and a compact high-mode/complement estimate, followed by Schur control. The
accepted normal-contraction theorem
`PolyaContraction.polyaWeightedEnergy_normalContraction_le`
(`RHClose/PolyaContraction.lean:200-209`) establishes Markov structure but no
quantitative lower bound for any of these blocks.

## Reflected-prime derivative obstruction

The derivative/Perron shortcut in
`September06PolyaSharpThresholdAnalysis.md` is algebraically correct. For a
prime shift `L>0`, folding an even function produces, on `0<a<L`, a reflected
term

\[
 r(a)(f(L-a)-f(a)),\qquad r(a)>0.
\]

Differentiation gives

\[
 r'(a)(f(L-a)-f(a))-r(a)f'(L-a)-r(a)f'(a).
\]

Hence the off-diagonal value `f'(L-a)` has coefficient `-r(a)`. Away from the
fixed point `a=L/2` and accidental collisions with another prime-shift atom,
a smooth archimedean destination kernel cannot cancel this isolated reflected
atom pointwise. The naively differentiated generator is therefore not
generically a positive jump generator on `f'`. This does not disprove an eigenfunction identity for
`Phi''/Phi-1/4`, nor a differently conjugated intertwiner; neither identity is
currently formalized. It rules out the simple order-preserving derivative
argument without an additional cancellation mechanism.

## Bounded next theorem

The most useful next formal module is a continuum comparison, with no RH or
PNT hypothesis:

```text
continuumPrimeEnergy f := integral_{u>0} exp(u/2) * weightedJump Phi f u

fullWeightedLevyTerm f 0 + continuumPrimeEnergy f
  = (1/8) * polyaVarianceCorrection f
```

for the existing even smooth compact-window domain. The immediate corollary
replaces `fullWeightedLevyTerm f 0` by `fullWeightedLevyEnergy f` and changes
equality to `<=`. It requires the probability pair-variance formula and a
folding/reflection argument, but no geometric-series theorem: the exact base
Lévy term already exists, and nonnegativity of every higher component is
the same pointwise integral argument used by the private component lemma in
`PolyaLevyEnergyLimit`; the public full-energy nonnegativity theorem is in
`PolyaWeightedIdentity.lean:62-68`. No zero-side positivity is needed.

After that theorem, define the residual in (1) and test any proposed closure
against the exact statement

```text
continuumPrimeEnergy f - fullWeightedPrimeEnergy f
  <= archimedeanReserve f.
```

That is a genuine sharp supplier. The current Abel/PNT estimates do not prove
it, and assuming it would simply hide the remaining RH-equivalent sign.

## Existing certificate machinery and an exact computational target

The continuum identity changes what a useful finite computation should test.
Instead of recomputing the ill-conditioned difference `D-(1/8)V`, form the
residual matrix directly:

\[
 R_{ij}=\bigl(D_p-E_c\bigr)(f_i,f_j)
       +\sum_{k\ge1}L_k(f_i,f_j).                       \tag{B}
\]

The cancellation (A) is then exact before numerical quadrature. For a chosen
compact even basis, a rational interval enclosure of (B), followed by an
explicit `L^T L` or LDL certificate, can feed
`RiemannHypothesis.GramWitness.quadform_nonneg_of_factor_witness`
(`RiemannHypothesis/GramWitness.lean:28`) or the generic rational checker
`ClassicalRH.Confluence.RamanujanCertificate.deligne_of_certificate`
(`ClassicalRH/Confluence/RamanujanCertificate.lean:50`). To become an
all-window theorem it still needs the complement and cross estimates in the
style of `FiniteCertificate.headCertificate_of_finite`; finite matrix PSD
alone is insufficient.

An actionable external computation is therefore:

1. use compact even polynomial/bump basis functions on `[-A,A]`;
2. evaluate (B) directly, with exact finite von Mangoldt coefficients and
   rigorous interval tails for the prime and `k>=1` Lévy sums;
3. produce a rational PSD certificate and explicit lower margin;
4. separately bound the operator norm of the residual on the orthogonal
   complement and the spatial exterior block.

The existing Hecke/Brandt and shell forms do not currently instantiate this
matrix. `HomShellArithmetic167.normalizedBrandtDirichlet_eq_quaternionShellEnergy`
(`RHClose/HomShellArithmetic167.lean:206`) is a genuine finite 15-state energy
identity, but no source constructs an energy-preserving map from arbitrary
windows to those states. `CombBridge.vonMangoldt_mul_sigma_one`
(`RiemannHypothesis/CombBridge.lean:27`) is an exact Dirichlet-convolution
identity; it provides no positivity-preserving inverse or comparison for (B).
Finally, `PointSampleTransferObstruction.primeComb_four_not_factor_through_cCoef`
(`RHClose/PointSampleTransferObstruction.lean:177`) already rules out recovering
the prime autocorrelation from the existing raw point-sample Brandt
coefficients. Thus the finite graph can help only after a new, explicit
intertwiner to the residual form is proved.
