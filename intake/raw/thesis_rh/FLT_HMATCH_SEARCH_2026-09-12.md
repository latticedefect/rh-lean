# Targeted FLT search for the arithmetic source identity

12 September 2026. Searched the pinned theorem/definition name indexes for
theta, Petersson, convolution, matrix coefficients, class-set transport,
Gram identities and Rankin–Selberg. Inspected seven selected theorem
statements, one definition file, and selected proof material. Seven useful
upstream files (94,800 bytes) were retained in the existing small bundle.
The bundle now has 39 upstream files totaling 804,068 bytes, all hashes
verified. No upstream or local Lean compilation was run. No message was
sent to Sol.

The target remains `hmatch` in `PressureBesselSupplier.lean`: the weighted
odd-degeneracy source square must equal the sum of squared automorphic
matrix coefficients. None of the inspected statements asserts that exact
identity for the current golden/Pólya coefficient maps.

## 1. A constructor for arithmetic correspondence data

`CerednikDrinfeld.exists_equiv_classSet_ssPlaces_degeneracy_hecke_comm`
constructs vertex and edge equivalences between definite-quaternion class
sets and supersingular places. Its outputs preserve the first degeneracy
map, edge widths, every prime edge-Hecke action, and the class-set shift /
Atkin–Lehner permutation.

This is stronger than the previously inspected
`nonempty_matching_classSetHeckeData_heckeData`, which takes the matching
equivalences as inputs. The new theorem can supply part of those inputs.

The actual hypotheses include squarefree M, distinct primes s and q',
q'>=5, s not dividing M, a definite quaternion algebra ramified as specified,
maximal/Eichler orders, a prime Hecke element, its meet-order and
normalizer/involution conditions, a valuation/residue field, an SSLevelDatum,
and finiteness. The supplied edge equivalence does not identify the
quaternionic space with the GL2 automorphic L2 space of the Bessel theorem.
It also does not supply the golden family or window coefficient maps.

Inspected source: theorem lines 26–48; proof lines 129–151 construct the
equivalences through supersingular endomorphism rings; following branches
prove degeneracy, width, Hecke and involution compatibility. The proof has
separate Hecke cases at q', at s, at primes dividing M and elsewhere.

One elementary consequence of edge-width preservation is full edge-space
isometry under the permutation: for Ux=x composed with eE inverse,
sum_e' w'_e' |Ux_e'|^2=sum_e w_e |x_e|^2. This is finite reindexing. An
identification of all adjoints and their vertex metrics is still needed to
transport the whole odd-degeneracy construction.

## 2. A proved convolution-to-matrix-coefficient identity

`AutomorphicForm.peterssonIntegral_rightConv_eq_integral_mul_peterssonIntegral_translate`
proves, in its weighted Petersson convention,

\[
\mathcal P_w(R_g\phi,Y)
=\int g(x)\,\mathcal P_w(\phi(\,\cdot\,x),Y)\,dx.
\]

It also proves the second-slot version with the conjugated kernel. The
explicit hypothesis is integrability of the corresponding product on the
product measure. I read its entire short proof: it unfolds the definitions,
applies Fubini, then factors out the kernel. This is a useful exact rewrite
for deriving the source identity once an automorphic realization is supplied.
It is not itself that realization or an integrability proof.

The pairing convention matters: this Petersson integral is linear in its
first argument, whereas Lean's Hilbert inner product is linear in its second.
The conversion must preserve the conjugations; squared moduli alone do not
justify silently changing a preceding linear-map formula.

## 3. The ribbon Gram theorem concerns a different subspace

`CerednikDrinfeld.exists_ribbonKernel_linearEquiv_ribbonGram_eq_of_equiv`
gives an integral linear equivalence preserving the ribbon Gram form, given
both degeneracy-map compatibilities and the width-preserving equivalences.

The definition `Def_CerednikDrinfeld_Ribbon.lean` is explicit:

\[
\mathcal R=\ker D_0\cap\ker D_1.
\]

Once realified in the weighted-adjoint convention A_i=D_i*, this gives

\[
\langle z,(A_0-A_1)x\rangle_E
=\langle D_0z,x\rangle_V-\langle D_1z,x\rangle_V=0
\quad(z\in\mathcal R).
\]

Thus the joint ribbon kernel is orthogonal to the odd-degeneracy image.
Its Gram-preserving equivalence does not directly provide an isometry for
that image. This is the same distinction between gradient and divergence-free
parts that mattered in the pressure calculation. It is also distinct from
degree-zero on the vertex coefficient space.

## 4. Two secondary matches and one false lead

- The Rankin–Selberg self-pair theorem constructs test data, an analytic
  pole-cancelled Petersson expression nonzero at s=1/2, and an Euler-product
  factorization in a right half-plane. This may help with a later norm/residue
  normalization. It assumes a genuine smooth cusp realization; its test
  kernel and constants are chosen after that realization. It is not yet a
  common-kernel all-level estimate or the Riemann zeta function identity.
- `exists_sesqForm_eq_peterssonIntegral_of_isGenuineCuspRealizationAt_of_isFundamentalDomain`
  builds the compatible pairing on spans of right translates, given genuine
  cusp data. It does not construct a finite Brandt-to-automorphic realization.
- The long theorem containing `thetaPairing_of_matched_paleyWiener` is about
  pseudo-Eisenstein / induced-section spectral expansions. Its hypotheses
  already include the pairing matches (`_hThetaPhi` / `_hThetaPsi`, written
  with Greek Theta in the source). Its name does not identify it with the
  needed quaternionic theta lift. The unrelated `ribbonKernel_unfold` theorem
  only doubles the vertex indexing and preserves the same kernel/Gram.

The last three explanatory statements were inspected in the temporary
search directory; only the Rankin–Selberg statement was retained in the
small persistent bundle. No whole-repository nonexistence claim is made.

## Source locations

All retained upstream sources are under
`external/anthropic_flt_selected_2026_09_12/`, with original pinned GitHub
URLs and hashes in `MANIFEST.json`. The four new theorem modules are:

- `Theorems/Thm_CerednikDrinfeld_exists_equiv_classSet_ssPlaces_degeneracy_hecke_comm.lean`
- `Theorems/Thm_CerednikDrinfeld_exists_ribbonKernel_linearEquiv_ribbonGram_eq_of_equiv.lean`
- `Theorems/Thm_AutomorphicForm_peterssonIntegral_rightConv_eq_integral_mul_peterssonIntegral_translate.lean`
- `Theorems/Thm_AutomorphicForm_RankinSelberg_exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self.lean`

The matching constructor and convolution theorem also have their proof files
retained under `P2M/Sol/`. The ribbon definition is under `Definitions/`.

Best next use: construct the finite arithmetic correspondence with its exact
metrics, then use the Petersson convolution rewrite on an explicitly supplied
automorphic realization. The source-square equality, common ambient setup,
window bound and two target limits still need that identification.

## Postscript: local Lean reduction after this search

The subsequent local Lean work changed the finite frontier in two ways.
First, `PressureBesselSupplier.complexHilbertSourceSq_eq_firstSlot` proves the
squared-modulus convention bridge, and
`thetaOddSourceSq_eq_sum_norm_thetaOddEdgeCoordinate` proves the complete
von-Mangoldt/`1/2`/edge-width normalization. Thus the old aggregate `hmatch`
is reduced to pointwise coefficients of explicit normalized odd edges.

Second, and more importantly for prime powers, `HeckeEnergyGram` proves every
through-level weighted Hecke Laplacian positive semidefinite and defines its
canonical square-root source. The exact theorem
`sum_sq_canonicalToothSource_eq_weighted_energy` covers every `n <= P`, not
only a prime level. The composed theorem
`toothResolved_form_le_of_cutoffComplexOutputBoundCanonicalSource` therefore
needs no prime-power degeneracy datum, aggregate source identity, or
orthogonality of the convolved outputs. It uses the literal finite cutoff
index and consumes a bound on `sum_a ||R_g e_a||^2`, exactly the conclusion
shape of the retained FLT output theorem.

The local module now also proves the exact raw-function bridge:
`memLp_two_normSq_toLp_eq_integral_normSq`, its finite-sum form, and
`inner_toLp_eq_integral_mul_conj`. The composed theorem
`toothResolved_form_le_of_cutoffComplexIntegralRealizationCanonicalSource`
therefore accepts the raw coefficient integrals and raw restricted-domain
output-square integrals directly. At Petersson weight zero these are exactly
the Petersson/Hilbert expressions, with the measure specialized to Haar
restricted to the fundamental domain. General Petersson weight still needs a
weighted-`L^2` normalization.

The open inputs are the pointwise ambient realization of the canonical
coordinates and the hypotheses needed to apply that FLT theorem to the chosen
unconvolved family. `MemLp` for the convolved outputs is available inside the
retained FLT solution from its weighted-adjoint theorem but must be exposed in
the final cross-toolchain weld. The two Pólya limits remain open. These
declarations were checked with Lean 4.28 and their printed axioms contain only
`propext`, `Classical.choice`, and `Quot.sound`.
