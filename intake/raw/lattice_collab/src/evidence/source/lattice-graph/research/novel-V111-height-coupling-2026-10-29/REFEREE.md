# V111 independent verification and scope

The three construction branches were reviewed across authors. The root's
angular-front proof was reviewed independently by both the Mellin and kernel
review agents. Their saved reviews are listed below.

## Complete signed clock histogram: independently reproduced

The root's `verify_clock.py` does not import the author's multiplication or
clock-response code. It reads the multiplication table from the original
`Generations/Octavians24.lean`, using the separately written V110 parser.
It rechecks integral lattice membership, exact norms, distinctness and the
2160/6720 shell counts. These counts match the established E8 shell formula.

The program then evaluates all 14515200 paths in each ordering. It computes
the field norm through Q(√3), whereas the author's program uses Q(√2).
All intermediate coordinate products and norm squares have explicit safe
int64 bounds. The two full resulting histograms give **exactly the same
10845 signed atoms and every coefficient** as `clock/signed_histogram.json`.
All output octonion norms are30. This is not just agreement of low moments
or a modular hash.

Independent rational calculations from that complete histogram verify:

- moments0,1,2,3 vanish and the fourth moment equals the V110 value;
- the mean atom is1/181440, mean square30739/65840947200, total absolute
  coefficient mass1787/30240;
- the prime5 exponent in the derivative certificate is exactly30, enough
  to prove the derivative is nonzero by unique factorization;
- an independent Python-bisect implementation of the dyadic row bounds
  gives B=22912331525/9865003008 and B/9949664≤S/2;
- both displayed opposite-sign Peano-kernel witnesses agree exactly.

Results are in `clock_independent.json`. The kernel agent independently
reviewed the analytic steps: finite exponential sums, the uniform-center
window estimate, derivative, and four integrations by parts. See
`kernel/REVIEWS.md`. No modification was needed.

## Spherical Mellin coefficient: independently reproduced

The kernel agent rebuilt the ungrouped625-term expression without importing
the author's coefficient arrays or symbolic package. Seventeen exact
evaluations prove equality after clearing a common degree16 denominator.
The harmonic projection recurrence, h's norm, its balanced value, the
imaginary-axis nonvanishing and the Stirling constant all check. The
reproduction script and results are `kernel/mellin_review.py/json`.

The overlap with h is nonzero at every nonzero height. That statement must
not be promoted to an everywhere nonzero commutator response: other angular
components can cancel after applying the commutator. Both notes preserve
this distinction.

## Angular-front bound and operator normalization: reviewed

`mellin/FRONT_REVIEW.md` and `clock/REVIEW-kernel-front.md` independently
check the three-coordinate product measure, branch coefficients, tensor
space inclusion and the constant16π³ in the angular-front bound. The
result is a necessary lower scale for retaining clock mass, not a matching
sufficiency theorem or a proof of concentration in a narrow band.

The norm-transfer agent independently checked the weight36 Hecke matrix,
interpolation coefficients, root intervals and rational constant bounds
in `kernel/KERNEL.md`. The bound below219 is for

    B_p=A_p/(p^16 sqrt(240(p³+1))) on H32,

or equivalently the spherical rotation sum divided by sqrt(shell size).
The unnormalized homogeneous A_p does not have norm below219. The Ω_j
are coefficient operators and are not asserted to be spectral projections.

The three-channel formula and finite four-prime extraction obstruction are
correctly limited to a common linear reader. They do not rule out every
readout or a growing-degree construction.

## Formal scope

The new Lean sources cover coefficient-bound induction, its elementary
weight inequalities, the product/scaling identities, the imaginary-axis
polynomial certificate and exact rational constants. The analytic spherical
projection, modularity/Deligne inputs, asymptotics, finite enumeration and
window-integral theorem remain separately reviewed paper proofs and exact
computations. No claim that all these inputs were formalized is made.

No pointwise bound on the desert magnetization has been established.
