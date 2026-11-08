# V185 actual composite phase regularity

**Lean candidate: author build and exhaustive axiom audit pass; independent review pending.**

`CompositePhaseRegularity.lean` proves one coherent pointwise unit for arbitrary
real vectors `b i j : VecR` and `v : ClockEuclidean`. Its objects are unchanged:

    P = V180.orthonormalCompositePolynomial b i j
    Q = V180.orthonormalInputPolynomial
    C = V181.compositeCrossGradientVector b i j

Here `C_r = P * ∂_r Q - Q * ∂_r P`, evaluated at `v`. The new proofs establish
global `P(v) ≥ 0` and `Q(v) ≥ 0`; either evaluated profile being zero forces
`C(v) = 0`; hence `C(v) ≠ 0` implies both evaluated profiles are strictly
positive. The proof uses the actual V180 evaluation identities and the generic
`fieldNormPoly_nonneg`. Each profile zero is a local minimum, and
`IsLocalMin.hasFDerivAt_eq_zero` applied to the existing generic polynomial
differential supplies the vanishing derivative. No whole-sphere profile
nonmatch premise enters these pointwise implications.

The exact degree-eight homogeneity suppliers give the polynomial identity

    ∑ r : Fin 8, X r * V181.compositeCrossGradient b i j r = 0.

This is Euler cancellation with the same degree on both original profiles.
Evaluation proves `inner ℝ v (C(v)) = 0` everywhere, including all zero strata.
The proof uses `IsHomogeneous.sum_X_mul_pderiv` directly on V180's actual
polynomials; old pair-specific Fermat and Euler endpoints supply no composite
conclusion.

On the explicit premise `C(v) ≠ 0`, positivity discharges precisely the two
nonzero premises of `V181.physicalCompositePhase_hasFDerivAt_inner`. The result
is the ambient derivative of the original function

    fun w : ClockEuclidean => V179.physicalCompositePhase b i j (unweigh w)

with covector

    (8 * P(v) * Q(v))⁻¹ • innerSL ℝ (C(v)).

The corresponding real Euclidean representing vector
`(8 * P(v) * Q(v))⁻¹ • C(v)` is orthogonal to `v`. This radial identity is
algebraically valid everywhere; interpreting it as the derivative still
requires the displayed `C(v) ≠ 0` premise. The logarithmic differential is
reused from V181, not rederived or asserted at the zero vector locus.

The sphere endpoints quantify over every `n,m ≥ 1`, every `b : ShellIndex m`,
every `i j : ShellIndex n`, and every `y : ClockSphere`. V180's exact sphere
evaluation supplies the two denominator profiles

    sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y))
    sphereFieldNorm y.

Nonnegativity, zero-profile implication, positivity, the ambient derivative at
the sphere point, and radial orthogonality are stated using these actual
profiles and physical parameters. The existing
`V181.physicalCompositePhase_restrict_sphere` identifies the ambient function's
restriction with `V179.compositePhase`; it is the function-restriction supplier
and is not duplicated in this unit. No manifold derivative is claimed.

The frozen V180 realization evaluates the composite profile as

    fieldNormPoly ((normSq i)⁻¹ • star j (star i
      ((normSq b)⁻¹ • V134.outer b (unweigh v)))).

`V134.outer b u = star b (star h (star (octConj b) u))` retains both appearances
of `b`. The two inverse norm factors and literal `R_j` after `R_i` after `A_b`
order remain. At every shell specialization the parameters are exactly
`physicalVec k = (1/12 : ℝ) • castZ k`. There is no replacement with an old
single-pair profile, no generic-real isometry premise, and no modification of
the source normalizations.

The fresh final check compiles six targets at their original source paths:
V177 `OuterCorrelation`, V179 `CompositePhase`, V180 `CompositePolynomial`,
V181 `CompositeDifferential`, the new module, and `Audit`. V182–V184 are not
compiled or imported as candidate dependencies; V184 is pinned frontier
context only. `check.py` verifies all 251 unchanged upstream source/object/log
identities, all 15 immutable input pins, the released source identities, the
pinned Lean 4.28.0 executable/version, and dependency Git heads. The saved
NEXT_TASK hash is historical task-selection evidence rather than a compiler
input.

The final build uses the offline image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
read-only repository mounts, a fresh isolated output directory, and default
proof limits. The checker also supports the native pinned Lake environment;
the recorded author execution is Docker. Exact commands, environment records,
source/object/log hashes and complete final logs are retained in `evidence/`.
Fresh compiled objects remain in `.build/v185-author-final` and are excluded
from the source freeze.

The exhaustive audit selects every environment constant by defining module,
including generated and private names, without a namespace filter. It finds
16 constants: 15 source-public theorems, zero private declarations, and one
generated simplifier constant. All use only `propext`, `Classical.choice` and
`Quot.sound`. There are no admissions, custom axioms, native proof shortcuts,
raised resource limits, or compiler warnings in the final build.

This unit supplies pointwise regularity away from the evaluated cross-gradient
zero set. Derivatives at `C = 0`, almost-everywhere or measure-zero conclusions,
oscillation estimates, uniform cost, height bounds, baseline sign, independent
signed control, and all three RH obligations remain separate and open. The
existing actual-height connection is unchanged. Independent review and root
integration, followed by the focused commit and verified normal push, remain
required before any successor.
