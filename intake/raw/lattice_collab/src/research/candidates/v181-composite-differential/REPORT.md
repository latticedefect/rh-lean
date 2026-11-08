# V181 actual composite cross-gradient and differential

**Lean candidate; final author build passes; independent review pending.**

`CompositeDifferential.lean` uses V180's exact orthonormal input polynomial Q
and normalized composite polynomial P. For arbitrary real b,i,j it defines
C_r = P * partial_r Q - Q * partial_r P. Every coordinate is homogeneous of
degree fifteen and has total degree at most fifteen, including zero
polynomials. No unit, nonzero, shell or empirical premise enters these laws.

`compositeCrossGradient_eval` identifies each evaluated coefficient using the
existing Euclidean polynomial differentials on standard coordinate vectors.
The continuous linear covector is the sum of these coefficients times the
orthonormal projections; `compositeCrossGradientCovector_eq` proves it equals
P(v) dQ(v) - Q(v) dP(v). The vector is the same evaluated coefficient tuple,
and `compositeCrossGradientCovector_eq_inner` identifies its real Euclidean
inner-product covector. No weighted PB coordinate is treated as orthonormal.

`physicalCompositePhase_eq_polynomial` proves that V179's actual physical
phase composed with unweigh is (log Q - log P)/8 everywhere, retaining the
total-log zero strata. `physicalCompositePhase_hasFDerivAt` proves its Frechet
derivative is C/(8*P*Q) at each explicitly nonzero evaluated Q and P. The
companion `_inner` theorem states the identical derivative using the evaluated
Euclidean vector. These proofs reuse `euclideanPolynomial_hasFDerivAt` and
the log/sub/constant scalar pattern of PhaseDifferential, without substituting
its single-rotation endpoint for the actual composite endpoint.

`physicalCompositePhase_restrict_sphere` identifies the restriction as a
function with V179's actual sphere phase for every positive outer/return shell,
actual physical k/12 outer index and ordered return pair. Its V179/V180
suppliers preserve both inverse norm factors and literal R_j after R_i after
A_b. This is a function restriction, not a tangent derivative statement.

The first and final fresh combined build compiles original frozen V177
OuterCorrelation, original frozen V179 CompositePhase, original frozen V180
CompositePolynomial, the new CompositeDifferential, then Audit. It uses pinned
Lean 4.28.0, pinned Mathlib packages, network-none Docker, read-only source and
a fresh output directory at default limits. All 251 unchanged upstream
source/object/log identities match. All four mathematical logs are empty.
The exhaustive defining-module audit covers 14 public source constants and
14 generated constants (28 total, no private source helper), including generated
simp proofs; only propext, Classical.choice and Quot.sound occur transitively.
The source, commands, hashes, package heads, environment, full logs and complete
declaration classification are retained in evidence/. No failed compiler
attempt occurred. An initial Docker socket restriction was resolved by the
authorized escalation before compilation. A canonical packet-path bookkeeping
issue was repaired by the coordinator; recovery again passes 67 manifests and
6,080 unchanged files. No existing proof or frozen release was edited.

Source SHA-256:
`e958acf6ebf29d53547c997060c851bf8a7b9674f0b79be528f9f135f8843418`.

No derivative at a zero profile, almost-everywhere nonvanishing, zero-set
measure or rigidity, coefficient gap, denominator bound, separation, decay,
uniform cost, height estimate, baseline sign, signed reader control, uniform
transfer or RH implication is claimed. All three RH duties remain open.
Next: independent review, root registration, focused commit and verified
normal push before a successor proof unit. No author build or successor job
remains live.
