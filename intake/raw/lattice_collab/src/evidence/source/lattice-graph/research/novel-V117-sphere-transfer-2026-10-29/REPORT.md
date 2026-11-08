# V117: metric and sphere-chart algebra

Two missing algebraic steps in the existing uniform-transfer argument are
now proved over the project's actual objects.

The original-coordinate cross-gradient transports to the correct Euclidean
metric with all derivative factors accounted for. Every noncolliding pair
from the complete norm-n shell retains a coefficient of magnitude at least
`(6^16*12^16)^(-1)*n^(-8)`. The actual profile evaluation and Euclidean radial
orthogonality are proved in `MetricPolynomialSeparation.lean`.

Both hemisphere charts are connected to the existing `ClockSphere` in
`StereographicPolynomial.lean`. Their exact numerator/denominator identities
turn a homogeneous degree15 component into a seven-variable polynomial of
degree at most30. `ActualStereographic.lean` specializes this to the actual
cross-gradient and physical shell profiles. The inverse charts are proved
to lie in the unit ball, so their coordinates lie in the box used by V116.

The fresh current-module build and complete named transitive axiom audit are
reproduced by `sh check-all.sh`. Previously audited V115/V116 prerequisites
are reused; their source/evidence manifests are checked unchanged. The two
workers independently reviewed one another's source. See `VALIDATION.json`,
`REVIEW-metric.md`, `REVIEW-stereographic.md` and `PROOF_STATUS.md`.

These are formalizations of the existing route, not a new cancellation
discovery. The next missing steps are a quantitative numerator coefficient
bound and an actual sphere/chart measure comparison. Only then can the
proved box sublevel estimate yield the target sphere estimate. Cutoff/IBP,
uniform transfer, the signed bound and the exact RH implication remain open.

Persistent coordination is in `../rh-coordination/`, entered through the
workspace `AGENTS.md`. It preserves distinct proof statuses and the remaining
RH dependency map across active-session restarts and compaction.
