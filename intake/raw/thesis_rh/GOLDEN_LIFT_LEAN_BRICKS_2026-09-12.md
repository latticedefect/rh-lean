# Existing Lean pieces for the tooth-resolved lift

Source audit, 12 September 2026. This note connects existing declarations to
`GoldenToothResolvedWindowLiftEstimates.ofEnergyBlocks`. It now also records
the compiled prime-tooth normalization and the compiled degeneracy-map
factorization extracted from the selected Anthropic FLT source. The dense-core
argument below remains a mathematical derivation, not a claim that its
assembled statement is already formalized.

## Pieces to reuse

Paths in this table are relative to `lean_rh_final/`.

| Source and declaration | Contribution | Input still required |
| --- | --- | --- |
| `RHClose/PolyaProbability.lean:183`, `window_memLp_polyaMeasure`; line 198, `variance_eq_polyaVarianceCorrection` | Actual windows belong to the actual Pólya L² space; its variance is exactly the target correction. | Construct the linear centering/coordinate map on an appropriate function space. |
| `.lake/packages/mathlib/Mathlib/Probability/Moments/Variance.lean:149`, `ProbabilityTheory.variance_eq_integral` | Variance is the squared L² norm of `f − integral f`. | Measurability and L² membership; the window membership theorem supplies the latter. |
| `.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/l2Space.lean:443`, `HilbertBasis.hasSum_repr`; line 460, `HilbertBasis.hasSum_inner_mul_inner` | Finite coordinate sums converge to a vector and to its inner products. Parseval supplies covariance convergence once the carrier norm represents those coordinates. | A basis and an exhaustion of its indices; a natural-number exhaustion needs a countable indexing argument. |
| `RiemannHypothesis/SpectralBridge.lean:351`, `norm_sq_eq_sum_sq`; line 358, `inner_apply_eq_sum_sq` | In an orthonormal eigenbasis, norm and energy are respectively unweighted and eigenvalue-weighted sums of the same squared coordinates. | Actual spectral data, eigenbasis, and the map into each arithmetic block. |
| `RHClose/Interlacing.lean`, `cauchy_interlacing` | Necessary compression inequalities, using the existing Courant–Fischer machinery. | Its symmetry, contraction and codimension assumptions. This is not an inverse-compression existence theorem. |
| `.lake/packages/mathlib/Mathlib/Analysis/Normed/Operator/Extend.lean:190`, `LinearMap.extendOfNorm`; line 194, `extendOfNorm_eq`; line 229, `opNorm_extendOfNorm_le` | Extend a bounded map from a dense subspace into a complete target, retaining its bound. | Density and the norm estimate. This API does not supply either estimate automatically. |
| Same file, line 321, `LinearEquiv.extendOfIsometry` | Extend an already norm-preserving dense linear equivalence to the completions. | Both dense ranges and the exact norm identity. Useful if an exact compatible construction is found; not necessary for the approximation route below. |
| `RHClose/PolyaPrimeEnergyLimit.lean:128`, `summable_fullWeightedPrimeTerm`; line 174, `fullWeightedPrimeEnergyTo_tendsto` | The actual prime-power tail tends to zero as the arithmetic level tends to infinity. | `IsWindow x f`, `1 < x`, and divergence of the chosen levels. |
| `RHClose/GoldenEnergyAdapter.lean:47`, `adapter_congruence`; line 85, `adaptedLift_energy` | The matrix square-root adapter constructs the golden subtraction for every vector. | Positive definite energy Gram and positive semidefinite shifted Gram. It matches the shifted energy, not covariance automatically. |
| `RHClose/ToothResolvedCarrier.lean:253`, `GoldenToothResolvedWindowLiftEstimates.ofEnergyBlocks` | Packages the blocks, fixed linear maps, gap and two limits into Sol's interface. | The concrete arithmetic block data and the two limits. |
| `RHClose/GoldenPrimeToothWeight.lean:80`, `eighth_primeToothNormTerm_le`; line 112, `eighth_weightedNorm_le_toothResolvedPrimeEnergy` | The explicit trial weight `tau_(P,q^e) = 16 kappa_(P,q^e)/q` turns supported per-tooth spectral floors into the exact finite one-eighth gap. | A positive-support/cuspidal predicate is essential because the photon is a zero mode; uniform floors and support of every coefficient image remain inputs. The weight is a trial, not a uniqueness or canonicity claim. |
| `RHClose/PressureToothEstimate.lean:44-216` | Cancels the possibly shrinking positive spectral floor: a local pressure/source energy bound gives `N+E <= 9 sourceSq`; summing and applying a uniform Bessel bound gives the level-uniform form bound (1). Lines 112-216 identify the existing odd degeneracy branch as the concrete source normalization and use degree zero to discharge photon support. All seven printed declarations compile with only the standard trio. | Instantiate the degeneracy data and positive cuspidal floors at every tooth/level and construct the linear theta/Eichler--Selberg coefficient maps. Its source-energy equality is not by itself an independent Bessel bound. |
| `RHClose/PressurePseudoinverse.lean:39-373` | Constructs the linear inverse-square-root/Moore--Penrose solve from an independent source, proves exact retained-source energy and contraction, sums over varying teeth, cancels shrinking floors, and transports the result to an actual symmetric operator. All sixteen printed declarations compile with only the standard trio. | Identify the actual arithmetic source and prove the two target limits for the solved carrier. |
| `RHClose/PressureBesselSupplier.lean:48-499` | Formalizes both level-free FLT orientations: Cauchy--Schwarz from `sum ||R_g e_j||^2 <= A_g`, and direct Bessel from an orthonormal family plus `||R_g h|| <= C||h||`. Its tower theorems allow dimensions, spectra, weights and finite families to vary with `P` while keeping the same external constant. A final complex-Hilbert theorem feeds squared complex moduli directly into the real carrier. All sixteen printed declarations compile with only the standard trio. | In one fixed automorphic ambient space, prove either `thetaOddSourceSq = sum_j |<R_g e_(P,n,j),h(f)>|^2` or the direct form `sum_j |<e_(P,n,j),R_g h(f)>|^2`, with exact weights, plus the relevant within-cutoff family hypotheses, window embedding, and two limits. |
| `RHClose/ThetaDegeneracyTooth.lean:68`, `eichlerNormSq_massScale`; line 196, `waveLaplacianQuadratic_massScale` | Gives the exact width-to-reciprocal-Eichler coordinate and transpose dictionary. | Instantiate it from the integral supersingular data and identify the local tower orientation. |
| Same file, line 150, `oddDegeneracyLift_normSq`; line 247, `waveLaplacianQuadratic_eq_half_odd_normSq` | The prescribed odd degeneracy branch factors the current Hecke tooth energy as one half of an edge-width norm. This is arithmetic construction data beyond an arbitrary matrix square root. | Actual degeneracy data at every required tooth, including prime powers/bad primes, and the coefficient image in the positive support. |
| Same file, line 259, `thetaCoefficientCarrier`; lines 285 and 304, the energy and norm identities | Reduces both finite carrier forms to concrete theta/Eichler--Selberg coefficient statements. | The coefficient maps themselves, their unfolding, and their two limits. |

The prior `RH-BRICK-CONNECTIONS-2026-09-06.md` and
`verification/September06ExistingComparisonReuse.md` were also read. The
094 fitted sampler and 070b inverse-compression experiment already exist;
their saved outcomes do not supply the required uniform comparison.

## A less restrictive assembly: dense-core convergence

Exact agreement of the lift from one level to the next is **not necessary**.
One linear map at each level, convergence on a dense linear core, and a uniform
bound suffice. This avoids treating compatible nested finite lifts as the only
possible route.

Write, on the linear space of admissible windows,

\[
 V(f)=\operatorname{Var}_{\mu}(f),\qquad
 D(f)=D_{\mathrm{Levy}}(f)+D_{\mathrm{prime}}(f).
\]

Use the positive form seminorm
\(\|f\|_*^2=V(f)+D(f)\), quotient by its nullspace, then complete if needed.
The full energies are the existing nonnegative weighted jump forms; their
integrability/summability on windows is supplied by the Pólya energy-limit
modules. Constructing this particular quotient/completion and proving density
of a proposed explicit core are still tasks. No one-eighth lower bound on the
target is assumed in defining this seminorm.

Let the same linear map \(U_k\) define the two positive quadratic forms

\[
 N_k(f)=\operatorname{toothNorm}_k(U_kf),\qquad
 E_k(f)=\alpha_k\operatorname{toothEnergy}_k(U_kf).
\]

Assume positivity (in particular nonnegative weights and scales), a dense
linear core \(\mathcal C\), and a constant \(C\geq0\), independent of the level,
such that

\[
 N_k(f)+E_k(f)\leq C\|f\|_*^2 \quad\text{for every }k,f.\tag{1}
\]

Suppose for every \(g\in\mathcal C\),

\[
 N_k(g)\longrightarrow V(g),\qquad E_k(g)\longrightarrow D(g).\tag{2}
\]

Then both limits hold for every window. Here is the full extension argument.
For either quadratic form \(Q_k=N_k\) or \(Q_k=E_k\), its associated symmetric
bilinear form obeys Cauchy–Schwarz because \(Q_k\geq0\). Equation (1) gives

\[
 |Q_k(f)-Q_k(g)|
 =|B_k(f-g,f+g)|
 \leq C\|f-g\|_*\|f+g\|_*.
\]

For its target \(Q=V\) or \(Q=D\), the same estimate holds with constant 1.
Given \(f\) and a core vector \(g\) with \(\|f-g\|_*<\delta\),

\[
 |Q_k(f)-Q(f)|
 \leq (C+1)\delta(2\|f\|_*+\delta)+|Q_k(g)-Q(g)|.
\]

First choose \(\delta\) to make the first term small, then use (2) for that
fixed \(g\). This proves the limit. The uniform bound also makes all maps
respect the common nullspace; the extension API above handles completion.

Finally, `fullWeightedPrimeEnergyTo_tendsto`, composed with the diverging
arithmetic levels, gives

\[
 \operatorname{goldenPolyaLevelEnergy}_k(f)\longrightarrow D(f).
\]

Subtract this from \(E_k(f)\to D(f)\) to obtain exactly Sol's `energy_tendsto`.
The other limit is exactly `norm_tendsto`. The adapter and constructor then
apply once the finite one-eighth gap and represented blocks are supplied.

This full-prime-tail theorem cannot be replaced by receipt 123. That receipt
proves exact stabilization of compact-support autocorrelation contributions in
the truncated Weil form on a fixed compact family. The positive full-`Phi`
weighted jump energy has noncompact shifted tails. Consequently
`fullWeightedPrimeEnergyTo_tendsto` remains a separate required analytic input.

## What the selected FLT source actually adds

The selected supersingular source gives two degeneracy maps and explicit
weighted adjoints, with

\[
 D_iA_i=(s+1)I,\qquad D_0A_1=D_1A_0=T_s.
\]

It also supplies width-weighted symmetry, transpose row sums, preservation of
the character lattice, and an Atkin--Lehner permutation swapping the two
degeneracy legs. In `ThetaDegeneracyTooth.lean` these identities imply

\[
 \frac12\|A_0f-A_1f\|_{E,w}^{2}
 = (s+1)\|f\|_{V,w}^{2}-\langle T_sf,f\rangle_{V,w},
\]

and the odd/even branches are respectively anti-invariant/invariant under the
swap. Unlike `GoldenEnergyAdapter`, this factor is prescribed by an arithmetic
correspondence rather than selected after forming a Gram matrix.

The port is deliberately an interface theorem, not yet an instance of the
upstream structures. The source bundle is incomplete and uses Lean 4.33.1,
whereas this checkout uses Lean 4.28.0. Its hypotheses must still be discharged
and its integer maps cast into the local real coordinates. In particular the
source's level-changing prime `s` is distinct from its residue characteristic
`q'`; neither may be silently renamed as the golden level prime. The companion
theorem is stated for a prime `s`, not the full prime-power tower.

The previously selected grouped automorphic L2 wrapper fixes a level. A stronger
theorem used inside its proof has no level parameter: after fixing the number
field, determinant slab/fundamental domain, central character and one
factorizable convolution kernel, it chooses one constant before every finite
eligible orthogonal normalized cusp family. This can supply the needed
uniformity if all golden-level vectors are embedded in that same ambient space
with the same data and their combined orthogonality is proved. It does not
provide that embedding or the arithmetic coefficient identification. The
selected Petersson theorem proves good-prime Hecke self-adjointness, not a
window-to-cusp coefficient map or Parseval/unfolding identity. See
`FLT_PHYSICS_BESSEL_SUPPLIERS_2026-09-12.md`.

## Exact remaining three-part unfolding

For a proposed coefficient family `coeff n`, the finite Lean identities now
reduce the missing work to these three places.

1. **Finite comb.** Prove that the theta/autocorrelation or
   Eichler--Selberg coefficients produce the full von-Mangoldt prime-power
   energy, including recurrences and bad/ramified terms, and that they land in
   the supported cuspidal blocks. The old raw point sampler `g(log n)` is ruled
   out by the existing point-sample obstruction.
2. **Archimedean place.** Identify the limiting archimedean local integral
   with `fullWeightedLevyEnergy`, with a level-uniform bound on the dense core.
3. **Pole/Eisenstein residual.** Isolate and cancel/normalize the photon
   channel so that the coefficient norm tends to variance while the cuspidal
   odd branch carries the positive prime energy. The support restriction in
   `PrimeToothSpectralFloors` is precisely where this separation must enter.

The last support sentence can now be made exact. The upstream character
lattice is `ker(degree)` and its weighted adjoints preserve it.
`ThetaDegeneracyTooth.lean:181-233` proves that mass scaling sends
`sum_i x_i=0` exactly to reciprocal-Eichler orthogonality to the all-ones
photon, and packages that hyperplane as `eichlerCuspidalSpectralFloors`.
`eighth_primeWeight_widthNorm_le_oddEnergy_of_degreeZero` (`:503-529`) therefore
discharges the formerly opaque support premise from the concrete degree-zero
equation. A positive spectral floor on this hyperplane is still an input:
degree zero excludes the photon, but it does not exclude additional zero
modes without a kernel-simplicity theorem.

This should be composed with existing bricks, not rebuilt: `RicciClip` already
has the exact kernel projector and photon-plus-nonzero-mode decomposition;
`InvoluteQToP` already has the all-`n<=P` Ward law and photon/cusp/golden trace
splits; `CombBridge` plus `DirichletCancel` already shows the `sigma_1` photon
determines the von Mangoldt comb; and `PolyaTransform`, `PolyaCasimir`, and
`ThetaKernelTransform` already provide the Pólya/theta/Xi transforms. What
remains is the one actual coefficient map that makes these identities agree
with the finite energy and norm forms, including the normalized photon
residual and uniform limits.

The same coordinate identity has an existing thermodynamic interpretation:
for `Z=sum_i 1/w_i`, `pi_i=1/(Zw_i)`, and `v=wx`, degree zero is exactly
`sum_i pi_i v_i=0`. The entropy Hessian is the width norm divided by `Z`, while
the quadratic dissipation is the odd-degeneracy energy divided by `2Z`.
`RICCI_THERMO_THETA_CONNECTION_2026-09-12.md` records the derivation and the
reason entropy monotonicity alone does not supply the required uniform gap.

After these are proved on a dense core, the uniform form bound extends both
limits to every window. Nothing in the new finite factorization by itself
proves RH.

## Concrete next estimate

For the trial weights \(\tau_{P,q^e}=16\kappa_{P,q^e}/q\), the positive-support
block inequality establishes a finite gap. The compiled
`PressureToothEstimate.lean` proves that a toothwise source-energy contraction
and a uniform summed Bessel bound establish (1), with constant `9C`, even when
the positive spectral floors shrink with the level. It further identifies the
existing odd degeneracy lift as the concrete edge normalization and gets
support from the degree-zero coefficient equation.

Two further compiled modules now remove the abstract construction gap.
`PressurePseudoinverse.lean:39-373` constructs the linear Moore--Penrose
inverse-square-root solve in spectral coordinates and on an actual symmetric
operator, proves exact retained-source energy and contraction, and obtains the
all-tooth `9 * sourceNormSq` estimate. `PressureBesselSupplier.lean:48-293`
turns fixed-kernel Hilbert matrix coefficients into a genuine independent
source estimate and states the same-constant, every-cutoff conclusion, allowing
all finite spectral data and the eligible family to vary with `P`. Lines
`120-188` prove the cleaner direct-Bessel route from an orthonormal family and
the level-free operator bound `||R_g h|| <= C||h||`; `:268-293` gives its
varying-`P` form without cross-cutoff orthogonality. Theorems at `:295-421` join
both orientations to the odd-degeneracy carrier,
conditional on the corresponding exact arithmetic source-square identity. The
complex form at `:423-499` removes any informal realification by using the real
sum of squared complex moduli directly. The sixteen pseudoinverse declarations
and sixteen supplier declarations compile
with only `propext`, `Classical.choice`, and `Quot.sound`.

This does not establish (2), construct the coefficient/window maps, instantiate
the all-level degeneracy/floor data, prove the fixed-ambient FLT hypotheses, or
prove the source-square identity. Importantly, the prior equality
`thetaOddSourceSq = energyTerm` is a normalization identity, not by itself an
independent Bessel bound.
The Lean definition is total on every `n<=P` by using the least prime divisor;
at non-prime-power indices the von-Mangoldt coefficient vanishes, so a
nontrivial supported image requires the corresponding floor/weight to vanish.
The next useful calculation is therefore a single explicit arithmetic
coefficient/edge-source map on a proposed dense core proving
either `thetaOddSourceSq = sum_j |<R_g e_(P,n,j),h(f)>|^2` or
`thetaOddSourceSq = sum_j |<e_(P,n,j),R_g h(f)>|^2` in one common automorphic
space, including the exact complex squared-modulus normalization. The
second orientation is preferable if available because ordinary
Bessel plus the selected operator-norm theorem closes the estimate directly.
The fixed-data eligibility, within-cutoff orthogonality and window-embedding
bound must also be proved. The new theorem will then supply (1) automatically.
Testing more finite spectra alone cannot supply this.

Parseval in the covariance space alone is insufficient: convergence in L²
need not imply convergence of the jump energy. A basis of the combined form
space makes approximation control both forms, but does not identify that basis
with the prime-power blocks. That identification is the arithmetic work.

Likewise, the earlier finite mixing construction starts from a target already
satisfying \(D\geq V/8\). It cannot be used to prove that same inequality.
The dense-core formulation above does not assume it; successfully supplying
its arithmetic estimates and finite gap would imply it.
