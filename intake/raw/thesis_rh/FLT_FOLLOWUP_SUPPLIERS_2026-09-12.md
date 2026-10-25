# Additional FLT and local suppliers

Source audit, 12 September 2026. Four additional theorem statements (70,817
bytes) were added to the existing pinned FLT reading bundle. No proof dependency
tree was downloaded or compiled. All 28 upstream file hashes now verify.

## 1. Actual arithmetic laws, not only consequences of assumed laws

`ModularCurve.exists_ssLevelDatum_heckeLaws_cartierAnchor_edgeHecke_and_vertexHecke`
constructs an `SSLevelDatum` together with its `HeckeLaws`, transpose row sums
and Hecke-compatible character-lattice/toric-monodromy identifications. Its
inputs include suitable primes, a valuation above the residue prime, and
finite supersingular-place types. It does not require `X.HeckeLaws` as an
input. This is relevant to supplying the geometric side of Sol's local data.

`CerednikDrinfeld.classSetHeckeLaws_of_isEichlerOrder_meetOrder` proves the
class-set Hecke laws from definite quaternion algebra, maximal/Eichler orders,
an appropriate prime Hecke element and finite class sets. This can justify the
nonzero arithmetic branch of `classSetHeckeData`, whose definition otherwise
has a fallback zero branch.

`CerednikDrinfeld.nonempty_matching_classSetHeckeData_heckeData` packages a
matching of the class-set and supersingular Hecke systems. It still takes the
edge/vertex equivalences, width compatibility, Hecke intertwining and
Atkin–Lehner compatibility as hypotheses. Use it as a consumer; do not claim
that it constructs those equivalences.

These are source-verified statements, not imported inhabitants of our
`ThetaDegeneracyToothData` or our cofinal golden family. The integral-to-real
transport, identification with our matrices, prime powers and distinguished
golden sectors still need explicit treatment.

## 2. Exact kernel/involution relation

`CerednikDrinfeld.heckeKernelMap_classSetHeckeData_apply_eq_neg_comp_classSetShift`
identifies the level-changing Hecke action on the ribbon kernel as minus the
class-set shift. With the supplied involution law, this gives the algebraic
relation `U_q = -W` on that particular kernel, hence `U_q²=I` there.

This may help identify support and parity. It is not an identification of the
whole kernel with our positive support: the source's level-changing prime q
and quaternion ramification/residue prime q' are distinct. In particular it
does not automatically supply our ramified endpoint `T_P`.

## 3. Local spectral machinery can supply level-dependent floors

There is no need to demand one positive lower bound shared by every level in
order to define the selected weights: `tau_(P,n)=16*kappa_(P,n)/q` already
allows the floor to depend on P and n.

For any actual finite positive semidefinite tooth, diagonalize it in the
Eichler inner product (or whiten the metric first). On its nonempty positive
spectral support define

\[
\kappa_{P,n}=\min\{\lambda_i:\lambda_i>0\}.
\]

Finiteness makes this minimum positive, and spectral coordinates give

\[
\langle v,K_{P,n}v\rangle
=\sum_{\lambda_i>0}\lambda_i|v_i|^2
\geq\kappa_{P,n}\sum_{\lambda_i>0}|v_i|^2.
\]

If the positive support is empty, use support `{0}` and floor zero. The
weighted operator K must include the von-Mangoldt coefficient, consistently
with `PrimeToothSpectralFloors.lower_bound`.

Exact existing source pieces in `lean_rh_final/`:

- Mathlib `Analysis/InnerProductSpace/Spectrum.lean:280,305`:
  `LinearMap.IsSymmetric.eigenvectorBasis`, `apply_eigenvectorBasis`.
- Mathlib `Analysis/Matrix/PosDef.lean:34,74`:
  `Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg` and
  `posDef_iff_eigenvalues_pos`.
- `RiemannHypothesis/SpectralBridge.lean:351,358,370,384`:
  `norm_sq_eq_sum_sq`, `inner_apply_eq_sum_sq`,
  `repr_eq_zero_of_mem_span`, `rq_ge_of_support`.

The displayed floor construction is a mathematical assembly of these APIs;
it has not been newly formalized here. Defining it for a supplied family of
actual finite matrices is distinct from obtaining a common lower constant.
Neither removes the need to prove that the intended theta coefficients lie
in the chosen support or that the normalized coefficient maps have a bound
uniform in level. Shrinking floors can still affect that latter estimate.

## Search outcomes to keep separate

The FLT theorem named `SSHeckeV2.exists_theta_ker_iff_range_resFnFun_and_apply_weilOfKaehler`
was inspected but not added to the bundle. Its theta is a characteristic-p
linear map into a dual differential space, defined via residues. Its name
does not make it the analytic windowed Petersson theta lift we need.

The older local `ClassicalRH` Eichler–Selberg/Jacquet–Langlands route contains
explicit axioms, and `RiemannHypothesis/BrandtTowerWitness.lean` retains
scaffold assumptions. They are provenance and target dictionaries, not
unconditional suppliers for the present proof. No whole-corpus absence of
the desired analytic lift is asserted by this focused search.

Best immediate reuse: the FLT arithmetic-law constructors for the geometric
data, and the local finite spectral machinery for supported floors. Continue
to aim the coefficient-map work at the existing three-part unfolding and its
uniform form bound.
