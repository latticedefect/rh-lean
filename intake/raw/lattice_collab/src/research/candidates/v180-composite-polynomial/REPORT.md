# V180 actual composite polynomial profiles

**Lean candidate; final author build passes; independent review pending.**

`CompositePolynomial.lean` defines the input polynomial independently as
`fieldNormPoly (fun r => X r)`. Its composite polynomial is the field norm of
the basis-column polynomial for V151's actual `collisionLinear b i j`.
`inputPolynomial_eval` and `compositePolynomial_eval` identify their evaluation
on every real PB vector with the exact input field norm and V179's independent
`physicalCompositeProfile`. `compositePolynomial_eval_order` exposes both
inverse norm factors and the literal `star j (star i (normalized outer))` order.
The V164 unnormalized pair-variable polynomial is not used as this endpoint.

Both polynomials are homogeneous of degree eight and have total degree at most
eight, for all real b,i,j without nonzero, unit, isometry or shell hypotheses.
Zero profiles remain included; neither exact degree eight nor nonvanishing is
asserted. The linear coordinate proof reuses V133's exact coordinate expansion.
The five private homogeneous helpers reproduce the explicitly credited
ProfilePolynomials private algebraic method and supply a public homogeneous
field-norm theorem; all helpers are audited.

`orthonormalInputPolynomial` and `orthonormalCompositePolynomial` are exactly
`diagonalPolynomialScale clockCoordinateScale` applied to the physical
polynomials. Their evaluation uses the existing exact `unweigh` identity,
and their homogeneity and total-degree bounds follow from the public diagonal
substitution supplier. Physical and orthonormal sphere evaluation theorems
restrict to every positive outer/return shell, every actual b and ordered i,j,
and every sphere input. V179's source-matched physical restriction (ultimately
V162's `collisionMap_physical`) preserves physical k/12 and the literal
R_j after R_i after A_b map. There are no empirical or sampled premises.

The final fresh combined build compiles original frozen V177 OuterCorrelation,
original frozen V179 CompositePhase, the new CompositePolynomial, then Audit.
It uses pinned Lean 4.28.0, pinned Mathlib packages, network-none Docker,
read-only source and a fresh output directory at default proof limits.
All 251 upstream source/object/log identities match. All three mathematical
logs are empty. Exhaustive defining-module inspection audits 25 public source
constants, 5 private helpers and 6 generated constants (36 total),
with only propext, Classical.choice and Quot.sound in their transitive axioms.
Full logs, build result, commands, tool/package hashes and declaration
classification are retained under evidence/. The one failed elaboration
attempt is retained as a precise diagnostic without a redundant build record.

Source SHA-256:
`f944617c20e89c6f08d621b1b4dab3e35272fd25ec603c4d3c90d4ac30e0eb81`.

No cross-gradient, phase differential, zero-set rigidity, coefficient gap,
denominator, separation estimate, shell/height estimate, nonvanishing, sign,
uniform transfer or RH implication is claimed. RH remains open.
Next: independent review, root registration, focused commit and verified normal
push before a successor proof unit. No build or successor job remains live.
