# Independent review of the uniform natural-return estimate

2026-10-29. Independently reviewed `../readout/UNIFORM_RETURN.md` and the
normalization, positivity, and amplitude formulas in `NATURAL_READOUT.md`.
The analytic proof and exponents pass, including the fixed-coordinate
arithmetic separation. No external sublevel theorem is required.

The original star table has integer coefficients and octavian coordinates
lie in (1/12)Z8. The field norm has integer degree-eight coefficients in
the stated integral field basis: it is also the determinant of the
integer multiplication matrix in that basis. Thus the denominator
12^8 p^4 for Q_x, and 12^16 p^8 for its cross-gradient F, are valid.
The subsequent metric change is fixed, not asserted rational; finite
dimensional norm equivalence correctly absorbs it into an absolute
constant and gives a sphere supremum at least c p^-8.

The elementary sublevel induction is correct. In one variable, separated
nodes in a set of measure m and Lagrange interpolation give the m^-d
coefficient bound. In n variables balancing the exceptional coefficient
slice and the one-variable estimate gives exponent 1/(nd). The chosen
component of F is homogeneous and odd, so its absolute supremum is the
same on both hemispheres. Each stereographic numerator has degree at
most 30; a large supremum on the unit ball forces a coefficient of the
required size. Thus the common exponent is 1/(7·30)=1/210.

Euler's identity makes F tangent. On the positive region
`∇h=−F/(8Q_xQ_z)`, so `V=−8Q_xQ_z F/|F|²` satisfies V·∇h=1. Its derivative
cost is |F|^-2, and the cutoff-gradient product has the same cost,
not an additional inverse power. Every real zero of either nonnegative
Q has zero gradient, hence F=0 there. The cutoff therefore really avoids
all clock singularities and permits ordinary integration by parts on
the closed sphere.

Balancing the two terms gives exactly
`|(phase overlap)|≤C(p^16/|t|)^(1/421)` for distinct same-shell polynomials.
Multiplication by r_p≤270p³ in the full shell norm gives exponent
1279=3·421+16. The theorem consequently is uniform for every moving range
p≤(log|t|)^a. It does not interchange nonuniform fixed-prime limits.

The natural two-step identity also has the correct radial factor and
normalization. The full field norm of the endpoint contributes p^8;
its eighth-root clock contributes p^-it. The remaining average is
`<g_t,B_p²g_t>=||B_p g_t||²` with the stated 1/r_p normalization.
The constant spherical mode yields r_p|m(t)|² as a lower bound. The
Dirichlet/Gamma formula for m and its explicit squared modulus agree,
including the asymptotic 9π³/|t|³. Thus the amplitude is positive at every
height, while the new uniform estimate upgrades it to at least one
throughout each sufficiently high polylogarithmic range.

This resolves amplitude conditioning for the exact nonlinear phase
extraction. The notes correctly retain the remaining obligation: bound a
signed sum across primes of the naturally constructed returns. No such
cancellation follows from this positivity or denominator estimate alone.
