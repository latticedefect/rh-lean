# V179 actual composite total-log phase

**Lean candidate; final author build passes; independent review pending.**

For every `n,m ≥ 1`, every actual outer index `b`, every ordered return pair
`i,j`, every sphere input `y` and every real height `t`,
`outerIntegrand_eq_phase` identifies V177's actual integrand with
`exp(I * t * compositePhase(y))`, where the independently defined phase is

```
(log Q(y) - log Q(returnMap n hn i j (outerMap m hm b y))) / 8.
```

`outerCorrelation_eq_phase_integral` identifies V177's independently defined
correlation with the integral of this exponential over the original
`sphereMeasure`. The sign follows from conjugation of the input clock.
These are universal exact identities. There is no empirical, statistical,
sampled or finite-test premise.

The independent `physicalCompositeProfile b i j v` is
`fieldNormPoly (V151.collisionLinear b i j v)` on all `VecR` inputs.
`physicalCompositePhase` is the corresponding difference of total logarithms.
`compositeProfile_eq_physical` and `compositePhase_eq_physical` restrict them
exactly to actual `physicalVec b.1`, `physicalVec i.1`, `physicalVec j.1` and
`unweigh y`. V162's existing `collisionMap_physical` supplies this restriction,
preserving physical `k/12` and literal `R_j ∘ R_i ∘ A_b` order. No coordinate
transport proof is duplicated. The phase is measurable and its exponential is
integrable by the actual V177 integrability theorem.

Every formula uses total `Real.log`, including zero field norms. No
nonvanishing or positivity premise excludes any input, and no logarithm of a
ratio is asserted. V119 supplies a reusable conjugation/exponential proof
pattern; its two single-shell endpoints and quantitative statements are not
substituted for the actual composite map. NaturalReturn's nonzero-norm ratio
theorem is not used.

The final fresh combined build compiles the original frozen V177 source,
`CompositePhase.lean`, then `Audit.lean`, using pinned Lean 4.28.0, pinned
packages and an offline Docker image at default proof limits. All 251 upstream
source/object/log identities are verified. Both mathematical logs are empty;
the complete defining-module audit covers nine public source declarations,
zero private source helpers and two generated constants. All transitive axioms
belong to `propext`, `Classical.choice`, `Quot.sound`. The three logs, commands,
package pins, build result and complete declaration classification are retained
under `evidence/`. One decisive failed transport diagnostic is retained without
its redundant large build record.

Source SHA-256:
`96e2e9fa1b4694d54f4c483305719431c19547c0559dce793b99843b92cb29ff`.

Polynomial/cross-gradient results, differentiability at zeros, nonvanishing/AE
transport, separation, quantitative height bounds, atom classification, signed
control, uniform transfer and RH implications remain outside this unit.
Next: fresh independent review, root registration and focused local commit.
No successor or live build job remains.
