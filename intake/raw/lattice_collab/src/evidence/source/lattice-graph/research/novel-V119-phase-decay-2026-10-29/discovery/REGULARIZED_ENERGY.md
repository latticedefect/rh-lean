# Testing a logarithmic energy budget against the actual clock

29 October 2026. Status: **paper_argument** for the sphere/large-height statements.
The exact one-coordinate integral is separately proved in Lean; this does not
formalize the sphere distribution or the asymptotic state comparison. No numerical
integration, sampled heights or statistics are used in this investigation.

## The independent candidate and its required comparison

The desired signed bound has budget (1/2)log(t)+O(1). The actual phase has four
codimension-two logarithmic singularities, so its Dirichlet energy is infinite
(V112 SOURCE_MEASURE.md). A natural candidate was to soften those singularities,
obtain a finite energy of logarithmic size, and retain the actual height clock
well enough to estimate the original signed return using that energy.

This would need TWO independent inputs: a proved comparison of the original
Mangoldt-weighted signed return with the energy, and a valid replacement of the
actual clock by the softened one. No such signed comparison is assumed below.
The second necessary input already fails at the scale giving the half-log
budget. This is a state-preservation obstruction to this precise route, not a
proof that every energy argument fails.

## Intended objects and normalization

In the actual four complex embedding planes write U_j=|z_j|^2, sum U_j=1 on S7.
The V111/V112 paper coordinate identification gives the Dirichlet(1,1,1,1) law
under the actual probability sphere, and

    Q=256 product_j U_j,   phi=-log(Q)/8,   g_t=exp(i*t*phi).

For epsilon>0 define

    Q_epsilon=256 product_j(U_j+epsilon)/(1+4*epsilon)^4,
    phi_epsilon=-log(Q_epsilon)/8,
    g_(t,epsilon)=exp(i*t*phi_epsilon).

The denominator preserves the maximum Q_epsilon=1 at U_j=1/4. This removes an
irrelevant common phase shift and keeps the original eighth-level normalization.
Both clocks have modulus1; the old clock's null set has sphere measure0.

Let P_j be the four orthogonal two-plane projections and put

    B_epsilon=sum_j U_j/(U_j+epsilon).

Differentiating the explicit smooth phase on the sphere gives

    grad phi_epsilon=-(1/4)[sum_j P_j y/(U_j+epsilon)-B_epsilon*y],
    |grad phi_epsilon|^2=(1/16)[sum_j U_j/(U_j+epsilon)^2-B_epsilon^2]. (1)

The normalization denominator is spatially constant and contributes no gradient.
Orthogonality P_i P_j=0 for i!=j proves the squared-norm identity directly.
This gradient/sphere identification is a paper step, not asserted by the Lean
marginal module.

## Exact finite energy and its coefficient

Each U_j has density3(1-u)^2 on[0,1]. Therefore define

    I(epsilon)=integral_0^1 3u(1-u)^2/(u+epsilon)^2 du
      =3(epsilon+1)(3epsilon+1)log((1+epsilon)/epsilon)-9epsilon-15/2. (2)

`DesertRegularization.marginal_integral_exact` proves (2) for every real
epsilon>0 in Lean with default limits and standard axioms. It uses the displayed
rational-logarithmic primitive; no symbolic checker is trusted by Lean.
The separate Python script independently checks the derivative and endpoints.

Since 0<=B_epsilon<=4, the full phase energy E_epsilon obeys

    I(epsilon)/4-1 <= E_epsilon <= I(epsilon)/4,
    E_epsilon=(3/4)log(1/epsilon)+O(1) as epsilon decreases to0.       (3)

The bound and limit here use the inherited sphere marginal law. They remain
paper-level. The energy of g_(t,epsilon) itself is t^2 E_epsilon; (3) is the
phase energy, not the unscaled clock energy.

For the power scale epsilon=t^(-gamma), gamma>0,

    E_(t^-gamma)/log(t) -> 3gamma/4.                                (4)

The unique power producing the desired coefficient1/2 is gamma=2/3.

## A uniform remainder and the state-preservation test

Set

    S(U)=(sum_j 1/U_j-16)/8.

This is nonnegative and nonconstant on the open simplex, vanishing only at
U_j=1/4. For z>=0, integration of 1-1/(1+z) gives

    |log(1+z)-z| <= z^2/2.

Thus on the fixed compact simplex region K_eta={U_j>=eta for every j},
0<eta<1/4,

    |phi_epsilon-phi+epsilon*S(U)|
      <= epsilon^2[1/(4eta^2)+4].                                  (5)

This bound is uniform in U. In particular, if epsilon=t^(-gamma) with gamma>1/2,
the error in the exponent after multiplication by t tends uniformly to0 on
K_eta. A pointwise Taylor expansion without this t-dependent remainder would
not justify the following limit.

The discarded region has controlled mass:

    mu(S7 minus K_eta)
      <=4 Pr(U_1<eta)=4[1-(1-eta)^3] <=12eta.                       (6)

For 1/2<gamma<1, the relative phase on K_eta is

    t(phi_epsilon-phi)=-t^(1-gamma) S(U)+o(1).

The pushforward of the restricted simplex measure by S is absolutely continuous.
One direct argument fixes U_2,U_3 and writes U_4=a-U_1. The derivative of
1/U_1+1/(a-U_1) is nonzero except at U_1=a/2. Splitting into the two open
monotone intervals gives absolutely continuous one-dimensional pushforwards;
Fubini gives the result on K_eta. The midpoint and boundary slices have measure0.
The resulting density is integrable because the measure is finite.
Riemann--Lebesgue therefore gives an overlap tending to0 on K_eta. The uniform
remainder (5) changes this by o(1), and (6) bounds the omitted contribution by
12eta. First let t tend to infinity, then eta decrease to0. Consequently

    <g_t,g_(t,t^-gamma)> ->0,
    ||g_t-g_(t,t^-gamma)||_2^2 ->2,       1/2<gamma<1.               (7)

This is a paper analytic proof, not a statistical observation and not yet a
Lean theorem. It uses the same actual probability sphere and eighth-level
phase as the original clock.

For gamma>1, t epsilon tends to0; pointwise convergence off the null set and
bounded dominated convergence instead give L2 distance tending to0. At gamma=1,
the relative phase tends to exp(-i*S(U)), which is nonconstant, and the limiting
L2 error is strictly positive. Thus, among the analyzed scales gamma>1/2, faithful power-scale approximation
requires gamma>1, whose energy coefficient is strictly greater than3/4.
No conclusion for 0<gamma<=1/2 is asserted here.
The infimum3/4 is still larger than the desired1/2.

## Consequence and remaining possibility

At gamma=2/3 the energy has exactly the half-log coefficient, but the softened
state is asymptotically orthogonal to the actual clock. Replacing the state and
calling its lower energy a bound for the original readout is invalid.
Even a valid replacement would still need an independently proved
energy-to-original-gate comparison; none is provided here.

This rules out only the proposed combination of this isotropic additive
softening, direct L2 state replacement, and unit-coefficient phase-energy budget.
It does not rule out a different signed form, a geometrically justified
renormalization, a different comparison constant, or a construction that retains
the original singular clock. Those would need their own exact arithmetic link.
No arbitrary subtraction or rescaling of (3) is introduced to manufacture1/2.

## Duplicate and proof-status checks

Read V111 ANGULAR_FRONT.md, V112 SOURCE_MEASURE.md and phase-charge/readout notes,
V113 SOURCE_KERNEL.md, V118 COMPANION_COMPRESSION.md, and searched local reports
for regularized/renormalized energy and logarithmic angular budgets. The infinite
energy and three-coordinate front were already known. The explicit softened
marginal, its coefficient and the state-preservation scale test are this run's
bounded investigation; no literature-wide novelty is asserted.

- Lean: exact marginal derivative and integral, `RegularizedMarginal.lean`.
- Exact external: independent symbolic integral/coefficient checks,
  `regularized_energy.py/json/log`, with source hashes.
- Paper: actual sphere Dirichlet identification, gradient energy assembly,
  asymptotics and uniform-remainder overlap proof above.
- Open: intended-object Lean formalization of those links and any independent
  original-weight signed bound. The separate Jensen-order obstruction is in
  `SignedCompressionGate.lean`, not supplied by this energy calculation.
