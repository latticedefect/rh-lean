# Elliptic Ricci flow and the modular Hodge circle

20 September 2026. Tom Blackburn clarified that the proposed fiber is tied
to elliptic curves and prime-level modular curves, not just the auxiliary
ambient Hopf geometry. This note records the resulting candidate and its
scope. It is not an RH proof.

## Two different bundles

Over the modular orbifold Y_0(P), the elliptic family has torus fibers.
Its Hodge line lambda has fiber H^0(E, Omega_E^1); the unit vectors of lambda
form a separate circle bundle. One may use a fine-level cover to work with
an ordinary universal elliptic family. This circle bundle is Hopf-type in
the sense of a unit line bundle, not literally S^3 -> S^2 over every modular
curve. Compactification and the cusp behavior of its metric must be retained.

For E_tau = C/(Z + tau Z),

    ||a dz||_Hodge^2 = |a|^2 Im(tau).

The metric and its modular descent are described in
[Hain, Sections 5.4-5.5](https://sites.math.duke.edu/~hain/teaching/mth790/hain_final_rev_2021.pdf).
The metric is singular at the cusp; extension of the line bundle does not
make this metric smooth there.

## The useful normalization survives shrinking

For a smooth elliptic fiber, the intrinsic differential norm is

    ||omega||^2 = (i/2) integral_E omega wedge conjugate(omega).

In a conformal change g -> epsilon g, the pointwise covector norm scales
by epsilon^(-1), while area scales by epsilon. Their product is unchanged.
Consequently collapse of the geometric elliptic fiber is not disappearance
of its normalized Hodge line. This is distinct from the previously proved
vanishing of one trace-normalized Brandt photon term.

For an isogeny phi:E -> E' of degree q, change of variables gives

    ||phi^* omega||_E^2 = q ||omega||_E'^2.

Thus q^(-1/2) phi^* is isometric on these complex lines. In the standard
Hecke charts the two checks are explicit:

    tau' = q tau:       phi(z) = qz, normalized pullback a -> sqrt(q) a;
    tau' = (tau+b)/q:   phi(z) = z,  normalized pullback a -> a/sqrt(q).

The target imaginary coordinates are q Im(tau) and Im(tau)/q. These factors
exactly compensate the displayed amplitudes. The normalized dual maps compose
to the identity on differentials, since the unnormalized composition is [q]^*.
This supplies a geometric interpretation of the square-root normalization;
it is not an identification of these maps with every existing Brandt packet
or a theorem about the zeros of zeta.

## Which flow theorem is applicable

[Tosatti-Weinkove-Yang](https://arxiv.org/abs/1302.6545) treats elliptic
bundles and non-Kahler elliptic surfaces under its stated hypotheses. A
varying modular elliptic family has cusp degenerations, so that result cannot
be applied merely because the smooth fibers are elliptic curves.

For a suitable minimal Kahler elliptic surface of Kodaira dimension one,
[Song-Tian, Theorem 1.1](https://arxiv.org/abs/math/0602150) supplies the relevant
collapse theorem. On the regular base, the limiting metric satisfies

    Ric(omega_infinity) = -omega_infinity + omega_WP.

The global current formula also has multiple-fiber contributions. Applying
this theorem requires specifying the surface/level cover and verifying its
hypotheses. Its analytic singular-fiber terms are not automatically the
arithmetic vertical terms at bad finite primes in the height-series route.

## What Lean checks here

`September20HopfHorizontal.lean` checks the actual phase derivative,
connection, horizontal projection, L2 membership, and the global identity

    integral ||horizontalVelocity(theta,f)||^2 dnu = Var_nu(f).

The projector is taken at the moving phase state. This is a Hilbert-space
coordinate identity, not a construction of the modular Hodge bundle or a
comparison with the full arithmetic energy.

`September20ModularHodgeFiber.lean` checks modular Hodge-metric invariance
using Mathlib's actual SL_2(Z) action, the unit modulus of its normalized
automorphy factor, both Hecke-chart norm identities, the normalized scalar
dual round trip, and conformal scaling cancellation. These are coordinate
calculations, not a formalized elliptic-surface Ricci flow.

Both selected source files passed direct serialized Lean checks with
`LEAN_NUM_THREADS=2 lake env lean -j2 -M6144`. Their printed theorem axioms
are only `propext`, `Classical.choice`, and `Quot.sound`. Initial elaboration
errors in the tangent derivative and L2 product, and a scalar norm rewrite,
were repaired before this acceptance; those failed attempts are not proofs.

## The remaining RH comparison on this candidate

The relevant arithmetic source is the existing
`L_AUTOMORPHIC_BRIDGE_2026-09-20.md`: its signed theta-height comparison
already retains Hodge, Green, Eisenstein and bad-fiber terms. The task is to
transport the full prime-power window through this Hodge-circle geometry
and identify its complete quadratic form with the Pólya residual. Neither
Hodge positivity nor geometric collapse alone supplies that equality or its
sign. No replacement RH assumption has been added.

## Continuation: the lifted Fricke factor, not just reciprocal scale

The standard determinant-one real Fricke matrix is

    W_N = [[0, -1/sqrt(N)], [sqrt(N), 0]].

Its base action is tau -> -1/(N tau), while its Hodge-coordinate factor is
`j_N(tau) = sqrt(N) tau`. Lean now checks Hodge-metric preservation and

    j_N(W_N tau) j_N(tau) = -1,
    j_N(W_N tau)^k j_N(tau)^k = (-1)^k.

Thus this lift has a central half-turn at weight one and squares to the
identity on the weight-two tensor line. On the complex-time chart
`tau = i exp(z)/sqrt(N)`, the factor is **i exp(z)**, not exp(z) alone.
These complex-coordinate identities hold algebraically for all z; their
upper-half-plane interpretation requires Re(exp(z)) > 0.

This is a specified lift convention. Multiplication by a constant phase can
change its square, and it is not the same lift as normalized dual-isogeny
transport. The old scalar reciprocal-clock theorem and the weight-two
Brandt endpoint involution remain valid in their own domains.

The conjugated Born calculation was checked separately:

    conjugate(i exp(-conjugate(z)) a) (i exp(z) a) = |a|^2.

The minus sign of holomorphic composition therefore cannot be inserted
unchanged into a Hermitian pairing. The true mode amplitudes survive.
All new declarations in `September20ModularHodgeFiber.lean` passed the
selected 6144 MiB check, with only the standard axiom trio and no warnings.

## Continuation: following both prime-level channels into global zeta

The two-cusp scattering formula was already recorded in the August 31
scattering note, and boundary unitarity is already in
`RiemannHypothesis/ChannelUnitarity.lean`. The imported FLT coefficient in
`RHClose/AutomorphicScattering.lean` is

    c(s) = completedZeta(2s-1) / completedZeta(2s).

The prime-level channels are

    c_+(s) = c(s) (1 + P^(1-s))/(1 + P^s),
    c_-(s) = c(s) (P^(1-s) - 1)/(P^s - 1).

This normalization follows from
[Angelantonj-Florakis-Pioline, equations 4.1 and 4.7-4.12](https://arxiv.org/pdf/1304.4271),
undoing their completed-Eisenstein normalization. The new verification
`September20PrimeLevelScattering.lean` checks the channel algebra at the
actual complementary complex powers and proves that both local factors
are nonzero for every real P>1 throughout 0<Re(s)<1. In particular, in
the regular RH wedge 3/4<Re(s)<1,

    c_+(s)=0 iff c(s)=0 iff c_-(s)=0.

This is not a finite-prime test: it includes every prime level and hence
every proposed golden subsequence. It shows that selecting a Fricke channel
or adding the nonzero fiber phase does not by itself remove the unknown
global zeros. It does not rule out obtaining a new bound from a genuine
flow on a correctly constructed carrier.

All declarations in the new file and the existing RH-wedge equivalence
passed a serialized 6144 MiB check with only the standard axioms and no
warnings. The Eisenstein constant-term formula is sourced mathematics,
not a formalized construction of Eisenstein series in this new file.
No Ricci-flow PDE, boundary-renormalized Weil identity, or unconditional
zero-free wedge has been proved in this continuation. RH remains open here.
