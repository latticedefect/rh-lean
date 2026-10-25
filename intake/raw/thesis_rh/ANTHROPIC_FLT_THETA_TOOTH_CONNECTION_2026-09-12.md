# Anthropic FLT degeneracy bricks connected to the theta tooth carrier

Audit and Lean receipt, 12 September 2026.

## Result

The selected Anthropic FLT source supplies a genuinely arithmetic finite
factorization for the proposed theta/Eichler--Selberg lift. Two geometric
degeneracy maps and their weighted adjoints give an odd branch whose squared
width norm is exactly the Hecke Laplacian tooth. This is stronger construction
data than the existing abstract matrix square-root adapter.

The connection is now checked in
`lean_rh_final/RHClose/ThetaDegeneracyTooth.lean`. It does **not** construct the
window coefficient maps and does **not** prove either analytic limit. RH is not
proved by this receipt.

## Source identity and scope

The local reading bundle is
`external/anthropic_flt_selected_2026_09_12/`. Its README pins the upstream
repository to commit `aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`
(`README.md:3-5`) and records that only 28 selected upstream files were fetched,
with URLs and SHA-256 values in the manifest (`README.md:7-13`). It is not a
complete buildable package; upstream uses Lean 4.33.1 and RHClose uses Lean
4.28.0 (`README.md:15-20`). Accordingly, the upstream statements and relevant
proof bodies were read, but the selected upstream package was not represented
as independently rebuilt here.

The main upstream statement is
`ModularCurve.SSLevelDatum.exists_heckeRowSums_and_adjointPair_laws`. Its exact
arithmetic assumptions are `M,s != 0`, prime `q'`, prime `s`, `q' >= 5`,
`s != q'`, `q'` not dividing `M`, `s` not dividing `M`, a valuation subring,
the residue-characteristic instance, finite supersingular place types and
decidable equality (`Theorems/Thm_ModularCurve_SSLevelDatum_exists_heckeRowSums_and_adjointPair_laws.lean:22-31`).
The outputs include:

- transpose Hecke row sums and a pair of integral adjoint maps
  (`...exists_heckeRowSums_and_adjointPair_laws.lean:32-38`);
- commuting edge/vertex Hecke families, good-prime degeneracy equivariance and
  stability of the common degeneracy kernel (`...:39-48`);
- width-weighted symmetry and good-prime row sums `ell+1` (`...:49-55`);
- the residue-prime permutation law and the exact weighted adjoint pairing
  (`...:56-64`).

The proof does not merely posit an arbitrary adjoint. It defines `padj` by the
ramification multiplicity times pullback (`P2M/Sol/S_ModularCurve_SSLevelDatum_exists_heckeRowSums_and_adjointPair_laws.lean:388-405`), proves the width/ramification identity (`...:410-423`), derives the weighted adjoint law (`...:427-434`), and proves preservation of the character lattice (`...:438-444`). The transpose row-sum proofs are at `...:492-539`, and the edge/vertex weighted symmetry proofs are at `...:543-570`.

The companion theorem supplies

\[
D_iA_i=(s+1)I,\qquad D_0A_1=T_s,\qquad D_1A_0=T_s,
\]

under the same arithmetic hypotheses and the weighted-adjoint premise
(`Theorems/Thm_ModularCurve_SSLevelDatum_degeneracyMatrix_mulVec_padj_and_edgeHecke_companion_laws.lean:20-45`). The proof's core exposes the diagonal and cross inputs explicitly (`P2M/Sol/S_ModularCurve_SSLevelDatum_degeneracyMatrix_mulVec_padj_and_edgeHecke_companion_laws.lean:293-316`).

Finally, the Atkin--Lehner statement swaps the two degeneracy legs, is
involutive, preserves the edge widths and satisfies the weighted edge-Hecke
adjoint identity (`Theorems/Thm_ModularCurve_SSLevelDatum_atkinLehnerPerm_swap_degeneracy_and_width_and_edgeHecke_adjoint.lean:19-37`).

## Local Lean connection

`ThetaDegeneracyToothData` records the real finite consequences needed by one
existing `ToothResolvedCarrier` tooth, with the transpose orientation stated
explicitly (`ThetaDegeneracyTooth.lean:242-259`). The local carrier uses
`B = H.transpose`; this is forced by the upstream transpose row sums and gives
the current Eichler relation rather than assuming matrices are symmetric.

The checked reusable results are:

- `eichlerNormSq_massScale` (`ThetaDegeneracyTooth.lean:68`): multiplying a
  width-coordinate vector by its width converts the width/Petersson norm into
  the existing reciprocal Eichler norm.
- `oddDegeneracyLift_normSq` (`:306`): the exact expansion of the prescribed
  odd degeneracy lift.
- `waveLaplacianQuadratic_massScale` (`:352`): the exact transpose and metric
  dictionary for the current tooth Laplacian.
- `waveLaplacianQuadratic_eq_half_odd_normSq` (`:403`):

  \[
  Q_n(wf)=\frac12\|A_0f-A_1f\|_{E,w}^{2}.
  \]

- `thetaCoefficientCarrier` (`:415`): assembly of any actual linear
  coefficient maps into the existing tooth-resolved carrier.
- `toothResolvedPrimeEnergy_thetaCoefficientCarrier` (`:441`) and
  `toothResolvedWeightedNormSq_thetaCoefficientCarrier` (`:460`): exact finite
  energy and norm decompositions for those coefficients.
- `eighth_primeWeight_widthNorm_le_oddEnergy` (`:476`): the explicit trial
  weight `tau_(P,q^e)=16*kappa_(P,q^e)/q`, supported spectral floor and odd
  factorization meet in the exact finite one-eighth inequality.
- `oddDegeneracyLift_antiInvariant` (`:540`) and
  `evenDegeneracyLift_invariant` (`:552`): the Atkin--Lehner parity consequence.

### Recovered photon/cuspidal dictionary

The support clause is no longer an unnamed subspace. The existing sources fit
together as follows.

- The upstream `characterLattice` is the kernel of the degree map, and
  `mem_characterLattice_iff_mulVec` identifies degree zero before and after a
  degeneracy pushforward
  (`P2M/Sol/S_ModularCurve_SSLevelDatum_exists_heckeRowSums_and_adjointPair_laws.lean:79-83`).
  The same source proves that each weighted adjoint `padj` preserves this
  lattice (`:438-444`).
- Locally, `widthDegree`, `eichlerPhotonMoment` and
  `eichlerCuspidalSupport` make the two sides explicit
  (`ThetaDegeneracyTooth.lean:81-116`). The same block defines the explicit
  rank-one photon projection and its cuspidal remainder; the photon has
  positive mass, every vector is their exact sum, and the remainder is in
  cuspidal support (`:118-179`).
  `eichlerPhotonMoment_massScale` proves

  \[
  \sum_i \frac{w_i x_i}{w_i}=\sum_i x_i,
  \]

  and `eichlerCuspidalSupport_massScale_iff` proves that source degree zero is
  exactly reciprocal-Eichler orthogonality to the all-ones photon after mass
  scaling (`:181-201`). This uses no Deligne or Ramanujan bound.
- `eichlerCuspidalSpectralFloors` specializes the formerly abstract support
  field to this explicit hyperplane (`:203-233`).
  `eighth_primeWeight_widthNorm_le_oddEnergy_of_degreeZero` then discharges
  coefficient support from the concrete equation
  `widthDegree (coeff n f)=0` (`:503-529`). The remaining `hlower` premise is
  genuinely spectral: degree zero by itself does not prove a positive gap.

This matches two older local resolutions rather than replacing them.
`InvoluteQToP.wave_photon_eigen_through_level` proves the all-ones Ward law at
every `1<=n<=P`, including prime powers and the ramified endpoint
(`InvoluteQToP.lean:152-166`), while its trace identities split each finite
wave into photon plus cusp and, conditionally on the family instance, photon
plus every golden copy plus complementary cusp (`:441-470,545-584`).
Independently, `RicciClip.kernelProj` is the exact spectral zero-mode projector;
`clip_decomposition_eq`, `kernelProj_mem_ker`, and
`clip_decomposition_support` split every vector into kernel and nonzero-mode
parts (`RicciClip.lean:134-166,258-284`). At level 167 the file proves the
kernel is precisely the photon line and the flow converges to it
(`:646-670`), but that fixed-level positivity/kernel identification uses the
level-167 Deligne certificate and must not be substituted for the all-level,
non-Deligne bridge above.

The arithmetic/analytic photon chain was also already present:
`HeckeLOperator.ward_prime_pow` and `ward_all` give the full `sigma_1` photon
coefficients, `CombBridge.vonMangoldt_mul_sigma_one` and
`DirichletCancel.vonMangoldt_unique` show that these coefficients determine
the von Mangoldt comb, and `PolyaTransform.polyaTransform_holds` together with
`ThetaKernelTransform.xi_eq_casimir_symbol_mul_mellinWindow_thetaKernel`
already identifies the Polya/theta transform with Xi. Therefore the missing
work is not to invent a photon split or a theta-to-Xi transform. It is to make
one actual coefficient map realize all these existing identities
simultaneously, with its finite energy/norm unfolding and uniform limits.

The analytic constant-mode subtraction is also already explicit.
`ClassicalRH/Confluence/HurwitzMembership.lean:102-107` removes the constant
Eisenstein term from the cosine periodization, and
`hurwitz_is_mellin_of_kernel` (`:131-147`) represents the completed Hurwitz
zeta by the Mellin transform of the theta kernel with precisely that constant
term removed. At the photon specialization `a=0`, `hurwitz_at_zero_is_riemann`
identifies the result with Riemann zeta (`:180-192`). Independently,
`PolyaCasimir.thetaKernel` is built from `psi=sum_(n>=1)`, so its constant theta
mode is already absent (`PolyaCasimir.lean:5-12,42-43`), and
`two_polya_eq_casimir_theta` applies the exact pole-killing Casimir factor
(`:104-121`). These solve the analytic *shape* of photon subtraction. They do
not yet identify the resulting Mellin coefficients with the finite Brandt
character-lattice vectors or prove the carrier norm normalization.

The companion module `GoldenPrimeToothWeight.lean` was corrected and compiled.
Its `PrimeToothSpectralFloors` now includes an explicit support predicate
(`GoldenPrimeToothWeight.lean:58-70`). A positive `kappa` lower bound on the
entire block would be false because the photon is in the Hecke-Laplacian
kernel. The local and summed one-eighth inequalities therefore require support
(`:80-123`). The normalization is an explicit basis-independent **trial**; no
uniqueness or canonicity is asserted.
For non-prime-power indices the von-Mangoldt coefficient is zero; a nontrivial
supported coefficient image therefore forces the corresponding spectral floor
and trial weight to vanish.

## Compilation and axiom audit

Both modules compiled in the RHClose checkout with the serialized continuation
budget permitted for this branch:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/GoldenPrimeToothWeight.lean
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/ThetaDegeneracyTooth.lean
```

All six printed declarations in `GoldenPrimeToothWeight.lean:208-213` and all
nineteen printed declarations in `ThetaDegeneracyTooth.lean:563-581` reported
only:

```text
[propext, Classical.choice, Quot.sound]
```

There are no `sorry`, `admit`, or declared `axiom` tokens in either source
module. Both are imported by `lean_rh_final/RHClose.lean:66-67`.

## What this adds beyond the square-root adapter

The square-root adapter proves existence of some finite linear congruence once
positive matrices have already been supplied. The new factorization instead
identifies a specific geometric map:

\[
J_-=(A_0-A_1)/\sqrt2,\qquad J_-^*J_-=(s+1)I-T_s.
\]

Its normalization, adjoint, Hecke equivariance and parity come from the
degeneracy correspondence. It therefore supplies a plausible arithmetic
realization of the finite tooth square and a concrete target for the theta
coefficients. It does not make the coefficient map or its limiting identities
automatic.

## Exact obligations still open

1. Instantiate the local data from an actual `SSLevelDatum` at every required
   golden level and tooth, cast the integral identities to the real width
   spaces, and verify the `H` versus `B.transpose` convention.
2. Treat prime powers, bad primes and ramified endpoints. The selected
   companion theorem is for the level-changing prime `s`; `s` and the residue
   characteristic `q'` are explicitly distinct. It is not already the complete
   `q^e -> P` tower.
3. Define the actual theta/autocorrelation or Eichler--Selberg linear
   coefficient maps. The old raw point sample `g(log n)` is already obstructed.
4. Prove the concrete degree-zero equation for every coefficient image,
   construct the finite block embeddings, and prove the displayed spectral
   lower bound on that explicit cuspidal hyperplane over the cofinal golden
   family. The character-lattice-to-Eichler-support identification itself is
   now Lean-checked.
5. Prove the finite-comb unfolding, including all von-Mangoldt prime-power
   weights, from those coefficients.
6. Prove the archimedean local-integral limit and its uniform dense-core bound.
7. Compose the already-existing photon projector, Ward/Dirichlet cancellation
   and theta/Polya transform with this coefficient map, and prove that the
   resulting pole/Eisenstein residual has the normalization required for the
   carrier norm to tend to Polya variance while the odd cuspidal branch carries
   energy.
8. Prove both analytic limits required by
   `GoldenToothResolvedWindowLiftEstimates`: `norm_tendsto` and
   `energy_tendsto`.

Receipt 123 only stabilizes compact-support autocorrelation contributions in
the truncated Weil form. It does not stabilize the separate positive full-
`Phi` weighted-jump energy because `Phi` has shifted noncompact tails.
Therefore the existing `fullWeightedPrimeEnergyTo_tendsto` remains necessary.

The selected automorphic estimate does not close the uniformity obligation:
its existential constant comes after the fixed level, archimedean type and
test kernel (`Theorems/Thm_AutomorphicForm_exists_forall_sum_sqrt_sum_eLpNorm_convOp_sq_le_of_orthonormal_isotypicCuspSubmodule_principal.lean:25-39`). The selected Petersson theorem proves only good-prime Hecke
self-adjointness (`Theorems/Thm_CuspForm_petersson_heckeTLin.lean:8-12`).

## Status

The finite arithmetic square has advanced: it now has a checked degeneracy-map
realization that connects directly to `ToothResolvedCarrier`, a corrected
supported one-eighth trial normalization, and an exact non-Deligne
identification of source degree zero with the local non-photon support. The
decisive remaining theorem is the single coefficient construction and
three-part unfolding (finite comb, archimedean place, normalized
pole/Eisenstein residual), followed by the spectral lower bound and uniform
dense-core limits. This is a materially narrower target, but it is still the
theorem on which RH depends.
