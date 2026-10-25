# FLT and heat-flow suppliers for the pressure source bound

12 September 2026. New targeted source inspection and finite mathematical
derivation. Four upstream files (105,840 bytes) added to the pinned reading
bundle; 32 upstream files now total 709,268 bytes, with all hashes verified.
The upstream Lean 4.33 bundle was not compiled and no toolchain/dependency
change was made. The generic consequences were separately compiled in the
current Lean 4.28 checkout as recorded below.

## 1. A stronger FLT theorem below the previous wrapper

The previously selected grouped isotypic estimate has a level N among its
inputs. Its proof calls a more general squared-sum theorem which has NO
level parameter:

`AutomorphicForm.exists_forall_sum_setIntegral_norm_sq_rightConv_le_of_orthogonal_of_isCuspidalFn_of_isFundamentalDomain_slab`.

The selected theorem file, lines 21–42, fixes the number field, determinant
slab/fundamental domain, central character and its norm exponent, and one
factorizable convolution kernel g. It then asserts

\[
\exists A_g\quad\forall m,\ e_1,\ldots,e_m:\qquad
\sum_{j=1}^m\|R_g e_j\|_2^2\le A_g,
\]

for continuous cuspidal L2 functions satisfying the specified central/global
transformation laws, pairwise orthogonality, and individual norm at most one.
It also bounds the corresponding twisted-adjoint convolution sum.

Thus, if varying golden levels embed as eligible families in this SAME
ambient space with the SAME kernel, the bound already covers them. It does
not require a new constant for each family or a bounded family cardinality.
Changing the kernel, field, slab, character or measure is not covered by this
uniformity. Orthogonality of a combined family must be proved, not inferred
from its prime/tooth labels.

Proof portions inspected: `P2M/Sol/S_...` lines 793–836 give the finite Bessel
lemma from boundedness of a linear functional; lines 910–965 select constants
from a fixed geometric cover and convolution estimates BEFORE the family;
the remaining main proof applies those pointwise bounds and integrates them.
This is a selected-source inspection, not an independent audit of all imports.

An explicit possible coefficient supplier follows by Cauchy–Schwarz. For an
ambient vector h, put b_j(h)=<h,R_g e_j>. Then

\[
\sum_j|b_j(h)|^2\le A_g\|h\|_2^2.
\]

If these b_j are proved to be the orthonormal edge coordinates of the
weighted odd sources, and the window embedding satisfies
||h(f)||_2^2<=C_0||f||_*^2, the pressure estimate gives
N_P(f)+E_P(f)<=9 A_g C_0 ||f||_*^2 uniformly in P.
This states an explicit matching target. The source does not identify these
coefficients with the existing theta carrier automatically.

## 1a. Lean composition into the golden pressure form

The finite implication is now verified in the current Lean 4.28 checkout,
without importing the upstream Lean 4.33 source.
`lean_rh_final/RHClose/PressureBesselSupplier.lean:48-118` proves the dependent
tooth/mode Cauchy--Schwarz estimate and converts a bound on
`sum ||R_g e_(n,j)||^2` into the source bound
`sum |<R_g e_(n,j),h>|^2 <= A_g ||h||^2`. Lines `190-266` compose this with the
pressure pseudoinverse and preserve the crucial quantifier order: one fixed
`A_g` implies the same form bound for every finite cutoff `P`, even though the
dimensions, spectra, weights and eligible finite family may vary with `P`.

The theorem `thetaCoefficientCarrier_form_le_of_hilbertOutputBound`
(`:295-340`) then composes this with the existing odd-degeneracy carrier,
degree-zero photon removal, and positive cuspidal floor. It exposes, rather
than assumes away, the exact arithmetic matching obligation

\[
\operatorname{thetaOddSourceSq}_{P,n}(f)
=\sum_j|\langle R_g e_{P,n,j},h(f)\rangle|^2.
\]

There is now a second, cleaner Lean route at `:120-188`. If all golden vectors
form one orthonormal family and `z=R_g h`, direct Bessel plus the selected
operator bound gives

\[
\sum_{n,j}|\langle e_{P,n,j},R_g h\rangle|^2
\leq\|R_g h\|^2\leq\|g\|_1^2\|h\|^2.
\]

The tower theorem at `:268-293` permits a different orthonormal family for each
cutoff, with no cross-cutoff orthogonality premise. Theorems
`thetaCoefficientCarrier_form_le_of_orthonormalSource` (`:342-383`)
and `thetaCoefficientCarrier_form_le_of_orthonormalOperatorBound` (`:385-421`)
compose this orientation directly with the golden carrier. This route does not
need the output square-sum theorem, so it is preferable if the arithmetic
source has the displayed orientation. Lines `423-499` give the direct complex
version needed by the upstream automorphic space. It defines the real source as
the sum of squared complex moduli and
`thetaCoefficientCarrier_form_le_of_complexOrthonormalOperatorBound`
(`:457-499`) feeds it directly into the real golden carrier. All sixteen printed
declarations report only `propext`, `Classical.choice`, and `Quot.sound`. The
generic implications are therefore Lean-verified; neither source identity nor
the hypotheses needed to place each cutoff's golden family in one ambient
automorphic space are.

## 2. An explicit kernel norm bound

The second selected theorem is

`AutomorphicForm.eLpNorm_convOp_le_ofReal_integral_norm_mul_eLpNorm_restrict_canonicalTruncationDomain_of_isAutomorphicFnAt`.

Its theorem file, lines 39–53, supplies

\[
\|R_g h\|_2\le\|g\|_1\|h\|_2
\]

on the stated canonical domain, for an automorphic h, continuous compactly
supported g, and a continuous UNITARY central character. There is no level
parameter. Its proof uses translation invariance on determinant-one slices,
the central character, and integral Cauchy–Schwarz.

For example, a fixed nonnegative kernel of integral one is a contraction.
Kernels varying with level are also uniformly bounded if their L1 norms
are uniformly bounded. This is an operator-norm bound; by itself it does
not bound the sum of squared output norms over an arbitrarily large
orthonormal family. For source coefficients <R_g h,e_j>, ordinary Bessel
DOES yield sum_j |<R_g h,e_j>|^2 <= ||g||_1^2 ||h||_2^2.
Again, the weighted arithmetic source identification is required.

The two new statements are available under `Theorems/` in
`external/anthropic_flt_selected_2026_09_12/`, with matching proof files under
`P2M/Sol/`. Their URLs and hashes are in that bundle's manifest. The bundle
uses upstream Lean 4.33.1 and has not been compiled in our Lean 4.28 checkout.

## 3. Physics: integrate the dissipation instead of using a spectral gap

The existing graph-entropy derivation identifies the fluctuation norm and
Dirichlet energy. A further finite calculation gives a Bessel mechanism
without a common positive spectral gap.

Let K=D*D be a fixed finite PSD generator in its correct weighted metric,
u(t)=exp(-tK)h, and P_+ the orthogonal projection off ker K. Then

\[
\frac d{dt}\|u(t)\|^2=-2\|D u(t)\|^2,
\qquad
2\int_0^\infty\|D e^{-tK}h\|^2\,dt=\|P_+h\|^2.
\]

Proof: diagonalize K. A positive eigenvalue lambda contributes
2 lambda integral_0^infinity exp(-2 lambda t) dt=1; a zero eigenvalue
contributes zero. This is exact finite algebra/calculus. If h is centered
and the kernel consists exactly of constants, the right side is its variance.

For disjoint time intervals I_j define the trajectory sources
y_j(t)=sqrt(2) D exp(-tK)h on I_j, as elements of L2(I_j;E). Then

\[
\sum_j\|y_j\|_{L^2(I_j;E)}^2\le\|h\|^2.
\]

Thus integrated heat dissipation supplies an actual Bessel bound with
constant one, independently of the smallest positive eigenvalue. This is
stronger information than merely knowing entropy decreases. The calculation
is not yet a Lean statement here, and these trajectory sources are not the
finite prime-power edge sources until an arithmetic identification is proved.
An unverified substitution t=log n or an arbitrary reweighting would not make
that identification. A heat kernel also cannot silently replace the compactly
supported FLT kernel without checking the latter theorem's hypotheses.

This argument uses a fixed generator. For evolving Ricci conductances the
energy balance can still be integrated under the appropriate dynamical
hypotheses, but identifying the limiting projection and the arithmetic
source maps needs a separate proof.

## Next focused calculation

First try to express the actual weighted odd-degeneracy edge coordinates as
`<R_g h(f),e_(P,n,j)>` in one common automorphic L2 space: direct Bessel and the
level-free operator theorem then close boundedness with the fewest hypotheses.
If the trace/unfolding supplies the adjoint orientation instead, use
`<h(f),R_g e_(P,n,j)>` and the level-free output square-sum theorem. In either
case the kernel and embedding norms must be controlled, the combined family
must be eligible and orthogonal within each cutoff, and the upstream complex
coefficients must be matched to the real edge-coordinate norm. The physics
integral provides a second concrete norm identity against which that
representation can be tested.
Neither construction by itself establishes the required variance and energy
limits.
