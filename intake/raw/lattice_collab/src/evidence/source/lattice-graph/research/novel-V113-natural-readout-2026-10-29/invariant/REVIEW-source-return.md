# Independent review of the plane kernel and uniform natural return

Dimensions/invariant branch, 2026-10-29. Reviewed `../SOURCE_KERNEL.md`,
`../readout/NATURAL_READOUT.md`, and `../readout/UNIFORM_RETURN.md`.
**Pass at the stated scope.** This is an independent analytic review,
not a Lean formalization or a claim of scalar prime-sum cancellation.

## The scalar plane kernel and its low moments

With real Gaussian coordinate variance1/2, a two-plane squared projection
has Gamma(1,1) law and the full radius has Gamma(4,1) law. The principal
angle Laplace determinant in SOURCE_KERNEL (3) has the correct exponents
and squared cosines. The truncated Frullani integrals are bounded in
absolute value by |log R| and converge in L2. Their covariance integrand
is nonnegative, so the power-series/Tonelli step is valid. Removing the
independent radial logarithm subtracts exactly psi1(4), not psi1(1).

The coefficients q_n agree with the angular Beta(1/2,1/2) moments:
the binomial factor cancels (1)_n=n!, leaving the two rising-factorial
coefficients in the note. Hence K is the angular average of Li2 and its
tail is at most1/N. Signed source coefficients have total sum zero and
total variation at most8, so the radial and mean terms cancel and the
factor1/64 in the exact squared norm is correct.

The Laguerre generating functions give exactly
E[L_n(R_A)L_m(R_B)]=delta_nm q_n(a,b). Differentiating the Gamma integral
gives coefficient−1/n in the L2 logarithm expansion. L_n(R_A) is pure
Gaussian Hermite degree2n: averaging any lower-degree test polynomial
over the orthogonal complement and circle leaves a polynomial in R_A
of degree<n. Thus the established angular cutoff below32 really forces
the first15 Laguerre sums to vanish as polynomials. Taking highest
homogeneous terms gives the15 stated plane-projection moment balances.
The positive series tail bound1/N follows from total variation8 and
unit Laguerre norms. None of this imposes positivity on the source itself.

For the energy-free two-parameter example, the16 principal-angle pairs
in the symbolic certificate imply eight diagonal self contributions and
the stated four-plus-four cross contributions. Dividing by64 gives
[zeta2−Li2(r)−Li2(1−r)]/8, with the correct factor. The reflection
identity reduces this to log(r)log(1−r)/8. At sqrt2+i this is
log3 log(3/2)/8. Finite second logarithmic moments justify the displayed
autocorrelation derivatives.

## The exact two-step ordinary-clock carrier

The normalized left maps R_x=L_x/sqrt(p) are orthogonal and inverse
closure makes B_p self-adjoint. Two full unnormalized products satisfy
z*(x*y)=p R_z R_x y, and the field norm has degree8. Therefore the full
eighth-root norm phase contributes exactly p^(-it), leaving the angular
quadratic form <g_t,B_p²g_t>=||B_p g_t||². The normalization is1/r_p,
not1/r_p². No representative choices enter this identity.

The constant angular component gives the rigorous lower bound
r_p |m(t)|². The Dirichlet beta integral for m(t), its displayed hyperbolic
absolute-value formula, its value1 at zero, and asymptotic9pi³/|t|³ all
have the correct constants. Gamma's lack of zeros and the absence of
poles at these arguments make the amplitude strictly positive at every
real height. Thus phase extraction by R_p/|R_p| is exact at every height.
The later uniform theorem is still needed to prevent division loss over
growing collections of primes.

## Uniform return conditioning

The one-variable sublevel proof is valid with no upper bound on the
other coefficients. Greedy selection gives d+1 well-separated points
in a positive-measure sublevel set, and Lagrange interpolation bounds
every monomial coefficient. The induction in dimension uses a coefficient
polynomial containing a coefficient at least delta; the stated choice of
eta balances its two errors and gives exponent1/(nd).

In original coordinates, octavian coordinates lie in (1/12)Z8, star has
integral structure constants, and the full field norm is an integral
degree8 polynomial. Consequently Q_x has denominator dividing12^8 p^4,
and the cross-gradient numerator F has denominator dividing12^16 p^8.
Distinct normalized polynomials cannot have identically zero F, since a
constant ratio extends polynomially and their maxima are both1. A fixed
invertible coordinate/gradient transformation preserves a coefficient
norm lower bound up to an absolute constant. Homogeneous polynomial norm
equivalence then gives the claimed sphere supremum lower bound c p^-8.

The degree15 odd homogeneity is used correctly: the absolute maximum of
the selected component occurs on both closed hemispheres. Stereographic
coordinates of each hemisphere have |w|<=1 and produce numerator degree
at most30 over (1+|w|²)^15. Its maximum coefficient is bounded below by
a constant times p^-8. Applying the elementary estimate on the containing
cube with n=7,d=30 gives the uniform sublevel exponent1/210. The sphere
density and denominator remain bounded there, so no chart is omitted.

Euler's identity makes F tangent. Away from F=0 the vector field
V=−8 Q_x Q_z F/|F|² satisfies V.grad h=1. All fixed derivatives of the
rotated polynomials are uniformly bounded. Differentiating V and the
cutoff gives precisely an epsilon^-2 L1 divergence cost. Crucially,
nonnegative real Q has zero gradient at every real zero, so either clock
singularity forces F=0. The cutoff therefore vanishes on a neighborhood
of the singular sets, and integration by parts is on a globally smooth
extension on the closed sphere. There is no hidden use of the uncut
clock in H1.

Balancing (p^8 epsilon)^(1/210) with 1/(|t|epsilon²) gives
epsilon=p^(-8/421)|t|^(-210/421), and both errors become
(p^16/|t|)^(1/421). The small-height region is covered by the trivial
integral bound. The full square-root-shell norm expansion costs r_p,
with r_p<=270p³, giving exponent1279=3*421+16.

Antipodal multiplicity gives L_p>=2. Thus the error tends to zero uniformly
for p<=(log|t|)^a for every fixed a, yielding an eventual amplitude lower
bound1. The constant and height threshold are deliberately unevaluated.
This removes the natural return's division cost in that asymptotic range;
it supplies no cancellation of its signed numerators across primes.
