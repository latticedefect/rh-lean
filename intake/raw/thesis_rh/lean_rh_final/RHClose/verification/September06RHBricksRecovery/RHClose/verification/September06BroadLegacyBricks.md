# Broad legacy Lego-brick audit — 2026-09-06

This is a source-level, read-only inventory.  No declaration below was rebuilt
or axiom-printed in this audit.  “Reusable” means that the statement is concrete
enough to investigate as an import or port; it does not certify that its full
dependency cone meets the current gate.

## Strongest overlooked bricks

1. **Lattice Poisson summation.**
   `14_number_theory/rh_proof/refs/Sphere-Packing-Lean/SpherePacking/CohnElkies/Prereqs.lean:56`
   has `PoissonSummation_Lattices` for a Schwartz map on Euclidean space, a
   lattice basis and its dual.  Its output is the exact primal-lattice sum =
   covolume-scaled Fourier dual sum identity.  This is absent as a generic
   theorem in RHClose; current explicit-formula work should import/re-export it
   rather than build an analogous sum swap.  Natural connections are
   `RiemannHypothesis/WeilForm.lean`, `RHClose/PolyaWeightedIdentity.lean`, and
   any lattice model of the prime/zero transform.

2. **Equality forces pointwise zeros.**
   `.../CohnElkies/EqualityCaseVanishing.lean:648`
   `tight_forces_of_sub_re_eq_zero` turns equality in the LP bound into
   vanishing at distinct-center differences.  This is stronger than a mere PSD
   or energy equality.  The v428 tree already wraps related content in
   `ClassicalRH/Confluence/LPBoundEngine.lean:68-101`; before proving a new
   “zero forcing” lemma, reuse that wrapper or this source theorem.  It connects
   directly to equality cases of `PolyaWeightedIdentity`, but supplies no map
   from prime logarithms to packing centers by itself.

3. **Fourier parity eigenfunctions.**
   `.../Dim8/MagicFunction/a/Eigenfunction/FourierPermutations.lean:61`
   proves `eig_a : FT a = a`; the companion
   `.../b/Eigenfunction/FourierPermutations.lean:86` proves `eig_b : FT b = -b`.
   Dimension 24 counterparts occur at
   `Dim24/MagicFunction/A/Eigen/Eigenfunction.lean:23` and
   `Dim24/MagicFunction/B/Eigen/PermJ5.lean:251`.
   These are exact operator eigen-identities, already surfaced in v428 through
   `PackingCell`, `MagicSpecialValues`, and `UncertaintyDictionary`.  They are
   better inputs for parity/operator comparisons than recreating abstract
   two-sector algebra in RHClose.

4. **Serre derivative equivariance.**
   `.../ModularForms/Derivative.lean:522`
   `serre_D_slash_equivariant (k) (F) (hF : MDiff F)` states exact compatibility
   of the Serre derivative with the weight-shifted slash action.  It packages
   the derivative anomaly cancellation, and can connect current transform and
   operator modules to modular-form certificates.  The v428
   `SplitSquareDictionary.lean:53-79` only exposes specialized S-transform and
   E2 anomaly statements; the generic equivariance is a genuinely underused
   import.

5. **Log derivative converts product to additive coefficients.**
   `.../ModularForms/Eta.lean:117` gives
   `eta_logDeriv (z : UpperHalfPlane) : logDeriv eta z = (pi*i/12)*E2 z`.
   This is an exact multiplicative-to-additive transform analogous in shape to
   the von-Mangoldt log derivative.  Current `PolyaMellin`/explicit-formula code
   has no equivalent eta bridge.  It can connect to
   `RiemannHypothesis/ArchKernelZetaResidue.lean` and modular transform models,
   but not directly identify zeta with eta.

6. **Monotone modular ratio with a sharp endpoint constant.**
   `.../ModularForms/FG/Inequalities.lean:104`
   `FmodG_antitone : AntitoneOn FmodGReal (Ioi 0)` combines with the right-limit
   theorem in the same module to give the sharp `18/pi^2` comparison.  This is
   actual analytic monotonicity, stronger than finite symbolic coefficient
   checks.  It can feed current cutoff/profile construction or operator
   comparison modules when an explicit positive modular profile is acceptable;
   no current RHClose equivalent was found.

7. **Rank-one PSD criterion and determinant update.**
   `lean_rh_v428/ClassicalRH/Confluence/RankOneCriterion.lean:99-158` contains
   `psd_add_rank_one`, `det_add_vecMulVec`, `det_add_smul_vecMulVec`, and
   `rank_one_criterion`.  Assumptions include PSD/Hermitian base matrices and,
   for determinant formulas, an invertible determinant.  Outputs are exact
   PSD and determinant comparisons.  These should connect directly to current
   finite Gram/covariance certificates and replace bespoke one-negative-mode
   matrix arguments.  Search found no RHClose port under these names.

8. **Concrete rational certificate implies Deligne bound.**
   `lean_rh_v428/ClassicalRH/Confluence/RamanujanCertificate.lean:50`
   `deligne_of_certificate` consumes a `TowerSystem.BrandtSystem` plus a rational
   certificate/bound and outputs the desired spectral bound; `:96` constructs
   `B167Certificate`, and `:119` states `deligne_psd_167'`.  This is the closest
   existing bridge from exact computation to an operator inequality.  It can
   connect to present finite PSD/certificate experiments.  Its evidence needs
   special scrutiny because the file uses computed certificate data and its
   dependency/gate status was not checked here.

9. **Exact arithmetic-geometry self-similitude witness.**
   `lean_rh_v428/ClassicalRH/Confluence/GoldenLeechWitness.lean:97-109` proves
   `sigma_preserves_gram`, `sigma_order_five`, `golden_relation`, and
   `theta_gram_symmetric` for explicit 24-by-24 integer matrices.  The output is
   a certified order-five Gram isometry and a golden polynomial relation.
   These are concrete algebraic witnesses suitable for current lattice/operator
   comparisons.  They are not generic FLT/Hecke results, and the `decide
   +kernel` proof mechanism must be accepted by the current gate before reuse.

10. **Theta transforms from lattices, including rank four.**
    `lean_rh_v428/ClassicalRH/Confluence/ThetaEngine.lean:34-78` supplies a
    rank-24 S-transform, periodicity, self-dual transform, and rootless Leech
    consequences.  `QuaternaryTheta.lean:246` gives
    `thetaSeries4_transform_S` under `DiscreteTopology` and lattice hypotheses;
    `FrickeDressing.lean:59-147` adds dilation, a Fricke pre-transform, and
    `brandt_class_self_similitude`.  These are exact transform/arithmetic-
    geometry adapters absent from RHClose.  They can connect Brandt/Hecke data
    to the transform side without inventing a new theta kernel.

11. **Explicit Mellin/Hurwitz membership.**
    `lean_rh_v428/ClassicalRH/Confluence/HurwitzMembership.lean:139-159` proves
    `hurwitz_is_mellin_of_kernel` and `hurwitzZetaEven_gamma_eq_mellin` for
    `1 < re(s)`.  `DressingIdentity.lean:76-145` supplies summability, a dressed
    Dirichlet identity, the Hurwitz-zeta form, and a boundary value.  These are
    ready-made analytic transform identities that can connect current Mellin
    modules to shifted/arithmetic kernels.  They do not extend to the critical
    strip without the continuation machinery in their dependency chain.

12. **Symmetric limiting-sum interface.**
    `lean_rh_v428/ClassicalRH/Confluence/SymmetricSumInterface.lean:25-69`
    gives algebra for `limUnder`, agreement with `tsum` under summability, and
    conversion between symmetric `Icc` and `Ico` truncations for even terms.
    This is a direct reusable endpoint/convergence adapter for zero sums and
    trace expansions.  Current RHClose develops several cutoff-limit arguments
    separately; exact reuse should be checked before adding another symmetric
    truncation API.

## Existing wrappers versus absent ports

The v428 `ClassicalRH/Confluence` tree already wraps much of Sphere-Packing-Lean:
`LPBoundEngine`, `PackingCell`, `MagicSpecialValues`, `ThetaEngine`, and
`UncertaintyDictionary` are current-version adapters, so importing those is
preferable when their statements suffice.  The generic Serre equivariance, eta
log derivative, and F/G monotonicity live in the imported Sphere-Packing
library. Hurwitz Mellin membership, the rank-one criterion, and the
symmetric-limit interface already exist in the active project under
`ClassicalRH/Confluence`; the v428 copies are byte-identical. Use those active
declarations directly. Absence of an `RHClose` alias is not a port gap and does
not justify a thin re-export.

Several tempting files are scaffolds rather than bricks.  For example,
`RigidityTemplate.lean` exposes template propositions; `ExplicitFormulaAxiom`
contains implication interfaces around an explicit-formula assumption; and old
`RHProof/CCMDiscretization.lean` declares `gramPoint_tendsto_atTop` as an axiom.
They must not be cited as completed suppliers without axiom inspection.

## Toolchain and evidence limits

The old `14_number_theory/rh_proof/refs/strongpnt` checkout declares Lean 4.21
while its manifest points at the v4.28 Mathlib commit; it should be treated as
archival source.  The Sphere-Packing-Lean reference is described by the local
inventory as sorry-free, but this audit did not independently compile it.
The `lean_rh_v428` tree is closest to the active toolchain, yet some files use
`decide +kernel`, templates, or explicit assumptions.  Every selected reuse
still needs a narrow import check and `#print axioms` in the active project.

The ignored `thesis_final/16_riemann_hypothesis/lean_clean` tree is a distinct
Lean **4.31.0** project with Mathlib `v4.31.0` commit
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`; it is newer than the active
4.28 project and cannot be imported directly.  Its 728 Lean files are mostly a
vendored Sphere-Packing copy. Its project-owned `ClassicalRH` layer was compared
against active modules:

* `ClassicalRH/ChebyshevIhara.lean:72-258` develops the exact recurrence and
  proves `ihara_eq_scaledU`, a walk/Chebyshev identity, and
  `ramanujan_iff_chebyshev_in_range`. This is an existing bridge from Hecke
  eigenvalues to polynomial functional calculus. The active
  `ClassicalRH/ChebyshevIhara.lean` is byte-identical, so use it directly.
* `ClassicalRH/MarkovReflection.lean:37-126` proves transpose-square PSD,
  even-power PSD, stochastic normalization, a row-sum PSD bound, and Ward-to-
  reflection implications. The active file repairs the central PSD proof; its
  final RH implication remains axiomatic.
* `ClassicalRH/KestenMcKay.lean:31-176` supplies density nonnegativity but only
  axiomatizes the closed-form potential, and its convergence proof contains
  `sorry`. The active module is a later corrected development, analyzed below.

Other lean_clean entry points (`EulerTransfer`, `WeilExplicit`, `WeilProof`,
`WeilFromPhysics`, `RH`) contain very strong zeta nonvanishing or RH-named
conclusions.  Source names alone are not evidence: several are implication
chains around assumed sieve/physics/positivity inputs.  They require theorem-by-
theorem axiom and assumption audits before any reuse.  Use the active Chebyshev/Ihara and repaired finite PSD pieces directly, not the final RH wrappers.

## Search coverage

The audit used the full no-ignore inventory
`/private/tmp/rh-brick-files-all-20260906.txt` after the initial default search
was found to omit ignored source trees.  It read
`14_number_theory/rh_proof/LIBRARY_INVENTORY.md`, its session
handoff/README listings, declaration indexes across `RHProof/lean`, all top-level
StrongPNT files, the referenced Sphere-Packing-Lean theorem locations, and all
declarations under `lean_rh_v428/ClassicalRH/Confluence`.  It also searched the
active `RiemannHypothesis` and `RHClose` trees for matching theorem names and
statement fragments involving Fourier transforms, Poisson sums, trace,
convolution/summation, PSD/rank-one updates, Mellin/Hurwitz transforms, theta
transforms, certificates, and lattice isometries.  This is broad source
coverage, not a dependency-complete audit of every theorem body in the roughly
828-file Sphere-Packing-Lean reference.
It also indexed the 728-file `lean_clean` tree and inspected its non-vendored
`ClassicalRH` declarations and toolchain manifest.  Reported tree counts from
the full inventory are: `lean_clean` 728 Lean files, `lean_rh_v428` 89,
and `rh_proof` 879 (including references).

## Deeper comparison: KM, Chebyshev/Ihara, and Markov/PSD

There is **no missed corrected Kesten--McKay probability density or proved
closed-form potential** in `lean_clean`.  The legacy and active definitions of
`kmDensity` are the same unnormalized formula
`(q+1)*sqrt(4q-x^2)/((q+1)^2-x^2)` (`lean_clean/.../KestenMcKay.lean:26-29`,
active `ClassicalRH/KestenMcKay.lean:30-33`).  Legacy
`serre_weak_convergence` at `:58-66` omits the Jacobian after scaling
`x ↦ x*sqrt q`, is universally quantified over arbitrary bounded eigenvalue
families, and is explicitly an axiom.  Its `serre_log_potential` at `:87-101`
ends in `sorry`; its closed form and positivity are separate axioms at
`:150-161`.  Thus the legacy file supplies neither a corrected measure nor an
actual proof of the potential formula.

The active file fixes two structural errors but not the mass normalization.  It
replaces universal convergence by the system-specific Prop
`SerreWeakConvergence` (`:68-75`) and inserts the required `sqrt q` Jacobian.
It proves the scaled/unscaled change of variables (`:188-210`) and proves
log-potential convergence (`:564-634`) only from both explicit hypotheses
`hconv : SerreWeakConvergence ...` and
`hUI : TraceFormulaUniformIntegrability ...`.  The closed form remains the axiom
`km_log_potential_formula` at `:701-705`.  The current density is still too
large: `RHClose/KestenMcKayNormalizationObstruction.lean:68-78` proves that a
constant test would force scaled mass at most one, while `:83-146` proves at
`q=2` that the same mass is at least two; consequently `:150-157` proves no
system can satisfy the current `SerreWeakConvergence 2`.  The source comment
claiming total mass `2*pi` is not used in that obstruction.  A corrected API
must divide the density/weight by its actual total mass and reprove the target
normalization; neither compared tree contains that construction.

`ChebyshevIhara.lean` in `lean_clean` and active `ClassicalRH` is byte-identical
(`cmp` succeeds).  Its substantive outputs remain the recurrence and exact
identity `ihara_eq_scaledU` (`:184`), the square-root/Chebyshev form (`:198`),
and `ramanujan_iff_chebyshev_in_range` (`:253`).  There is no overlooked stronger
legacy variant and no porting gap; use the active module directly.

`MarkovReflection.lean` differs materially.  The legacy
`row_sum_bound_psd` body ends in `sorry` at legacy `:87-102`.  Active
`ClassicalRH/MarkovReflection.lean:94-168` proves the same statement by a direct
quadratic-form/AM-GM argument, using nonnegative entries, row sums bounded by
`C`, Hermitian symmetry to obtain column bounds, and `[NeZero n]`.  This active
proof is strictly stronger evidence than the legacy source, though comments at
active `:197-203` still incorrectly say one sorry remains.  Both versions still
declare the final bridge `rh_from_markov` as an axiom (legacy `:139`, active
`:205`), so only the finite PSD/reflection lemmas are reusable as completed
tools; the RH conclusion is not.
