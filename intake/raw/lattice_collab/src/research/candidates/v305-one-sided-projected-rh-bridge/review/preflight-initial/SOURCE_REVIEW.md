# V305 independent source review — provisional PASS

Reviewer: `/root/v305_independent_acceptance`, fresh nonauthor. No mathematical
source is edited. Final acceptance awaits the independent build and axiom evidence.

The frozen author manifest `dd5742e16a5b276082e201c43e37d85208271680f6495db967ec684256c40ab9`
has 143 matching files. The reviewed four source hashes are in REBUILD_PLAN.json.
The author audit is `69b111284cc6e2ddc14335f007793d89bdb2ecc4763819ecd671b42def8c383a`.
Accepted upstream V298 and the unchanged 114-manifest/9219-file provenance are reused.

The exact endpoint is `DesertTargetAudit.V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound`:
explicit real sigma, sigma=1 or -1, and exactly OneSidedProjectedTwoWidthBound sigma
imply root Mathlib RiemannHypothesis. The premise quantifies every positive real
epsilon, then C>=0 and X0>=256, then every real x>=X0 and each width 2 or 4.
No arithmetic bound is proved. It does not accept the older absolute H or close
original S, moving-height I, or unconditional RH.

Source checks: OneSidedProjectedMellin lines18–21 retain the literal projected
Dtilde, ordinary arithmetic log mean, f=vonMangoldt−1 and sharp half-open ceil
block. All natural indices/prime powers remain. Its lines25–53 transfer the sign
using the proved actual-f error; lines57–89 discharge Fubini from integrability,
and lines93–154 supply initial convergence without H. Its compact split uses
Iio A/Ici A, with the boundary in the tail.

NonnegativeMellinBoundary checks all auxiliary and public source: signed
holomorphy uses a smaller real exponent for a log majorant; the real convergence
infimum is strictly above b in a counterexample. The entire relation extends
by the identity theorem; P(c) nonzero gives a local quotient. Taylor coefficients
are exact signed log moments, and their nonnegative shifted series plus Tonelli
force convergence at c−rho/8, a contradiction. This is analytic infrastructure,
with no novelty claim or additional arithmetic supplier.

RealZetaNonvanishing checks all private eta helpers: locally uniform paired-series
convergence on Re>0, continuation of (s−1)eta=(1−2^(1−s))Z from Re>1, and strict
positive real paired terms. At r>=1 the accepted zetaReg nonvanishing is used.
This proves only positive-real nonvanishing, not a nonreal zero-free assumption.

OneSidedProjectedRH checks all source: h=1_[A,infinity)(C x^epsilon−sigma Y) is
nonnegative; P=(s−b)Z and Q are entire, retaining the n=1 finite correction and
compact J. The initial relation is multiplied through, so no off-real division
by zeta is presumed. Supplier A yields tail convergence; sigma²=1 recovers signed
Y. Choosing epsilon<(Re s−1/2) gives holomorphy on Re>1/2. Accepted two-width
multiplier coverage and the actual-zeta ODE implication then give actual RH.
No missing analytic premise, object substitution or circular H use was found.

Smallest adequate reproduction: fresh all42 frozen targets plus two small
reviewer modules (44 total), one thread/default limits/16GB/1800s/shared90GB.
ExpectedSurface checks literal definitions, the fully expanded premise and
supplier types. Fresh V305Audit inventories all candidate constants, including
private/generated names, once each; ExpectedAudit inventories only the disjoint
surface constants. The retained V298 runner is adapted, not generalized. No
new runner/harness code has been executed. Root must obtain engineering review
and separate runtime admission first. Mathlib/native packages remain the pinned
cache trust boundary, not rebuilt; used defining module source/object identities
are verified. Root owns eventual acceptance and integration.
