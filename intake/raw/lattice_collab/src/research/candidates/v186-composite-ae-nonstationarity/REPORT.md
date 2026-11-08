# V186 actual composite AE nonstationarity

**Lean candidate: author build and exhaustive axiom audit pass; independent review pending.**

This is one bounded original-sphere measure and ambient-differential unit.
For every actual `n,m ≥ 1`, every `b : ShellIndex m` and ordered
`i j : ShellIndex n` outside the independent whole-sphere predicate
`V158.outerProfileMatch n hn m hm b i j`, it proves

    sphereMeasure {y : ClockSphere | C(y) = 0} = 0,

where `C(y)` is unchanged V181 `compositeCrossGradientVector` at the physical
parameters `physicalVec b.1`, `physicalVec i.1`, `physicalVec j.1` and `y.val`.
The original probability sphere measure is retained, rather than a chart or
normalized replacement.

The zero set is measurable by V184 continuity and the closed equality locus.
For every positive epsilon it is contained in the norm sublevel. Explicit
finite-measure monotonicity gives its real measure at most

    K * ((m:ℝ)^8 * (n:ℝ)^8 * epsilon)^(1/3840).

One uniform K is selected from V184 before taking the limit. The new theorem
`composite_sublevel_bound_tendsto_zero` proves the exact expression tends to
zero as epsilon tends to zero from above. It uses continuity of real rpow
with the nonnegative exponent and its strictly positive value to evaluate
zero to that power. Closed order passes the constant zero-set real measure
through this limit. Nonnegativity gives equality; the explicitly finite
measure permits conversion back from real measure to ENNReal measure. The
null-set conclusion is then exactly rewritten as AE `C ≠ 0`.

The separate `compositeMap_measurePreserving` is literal transport of existing
V177 shell-map preservation, its actual shell-conjugate inverse, and the fixed
unit sphere rotation. It retains

    R_j ∘ R_i ∘ R_b ∘ H ∘ R_b⁻¹.

Transporting existing `sphereFieldNorm_ae_pos` proves positivity of

    P(y) = sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y))
    Q(y) = sphereFieldNorm y

for **all** actual triples, without a nonmatch assumption. This is supplier
reuse, not a new off-profile restriction or a discovery of profile positivity.

The final endpoint `actual_compositePhase_ae_nonstationary` states, on one AE
locus under the nonmatch premise, `C ≠ 0`, `P > 0`, `Q > 0`,

    G = (8 * P * Q)⁻¹ • C ≠ 0,
    innerSL ℝ G ≠ 0,

and the exact ambient `HasFDerivAt` of

    fun w : ClockEuclidean => V179.physicalCompositePhase
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) (unweigh w)

at `y.val`, with derivative `innerSL ℝ G` and `inner ℝ y.val G = 0`.
The nonzero vector uses the nonzero denominator and `C`; the covector uses
injectivity of `innerSL`. V185 supplies the derivative and radial identity.
The unchanged `V181.physicalCompositePhase_restrict_sphere` is the exact
function-restriction supplier identifying this ambient extension with
`V179.compositePhase` on the sphere; no duplicate restriction theorem is added.

Physical k/12, both occurrences of b, both inverse norms, and the literal
ordered composition remain in the imported actual definitions. No arbitrary
real-parameter zero-set nullness is claimed. Nonzero C is sufficient for this
nonstationarity conclusion, and is not claimed necessary for differentiability:
V181 already permits regular stationary points where C vanishes and P,Q do not.

No manifold derivative, cutoff/integration-by-parts estimate, escape cost,
oscillatory decay, uniform cost/height, baseline sign, independent signed
reader, or RH implication is supplied. The uniform transfer, independent
signed one-height inequality, and exact RH implication remain separate.

## Verification

Fresh author build `.build/v186-author-final` passed all twelve targets from
frozen V177/V179/V180/V181/V182/V183/V184/V185 sources and this unit. The checker
verified all 251 unchanged upstream source/object/log identities and all four
pinned mathlib source hashes. The offline image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`;
Lean is 4.28.0 at `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, with unchanged
default proof limits and no network access.

The exhaustive defining-module audit covers **16 constants: 12 source public,
zero source private, four generated**. Every constant is selected by the Lean
environment's defining-module index, without a namespace filter; every selected
constant receives a transitive axiom audit. Only `propext`, `Classical.choice`
and `Quot.sound` occur. All eleven non-audit compiler logs are empty. Evidence
contains the exact compiler commands, source/object/log hashes, complete audit
and classified declaration inventory. `DIAGNOSTICS.md` records the bounded
iteration repairs; failed attempts remain under ignored `.build`.

`FREEZE.json` fixes the proof, checker, packet and retained evidence for a fresh
independent nonauthor intended-object review. No theorem promotion or successor
is authorized by this author result. Root integration, focused commit and
verified normal push remain after independent review.
