# Independent review: spectrum law and the surviving prime-source measure

Reviewer: the dimensions/operators branch, 2026-10-29. This checks the
analytic arguments in `../spectrum/SPECTRUM.md` and the root branch's
signed-source construction. It does not promote the paper proofs to Lean
or claim a desert estimate.

## Angular spectral limit

The proof in spectrum §3 passes. For fixed epsilon, conjugating
A_t=−Delta/t² by exp(it phi) produces the exact second-order operator
displayed there. Every coefficient and derivative occurring in a fixed
finite power is bounded on the cutoff support. Thus all spectral moments
of chi_epsilon g_t converge to the corresponding moments of the compactly
supported pushforward by rho².

The moment argument correctly supplies what weak convergence alone would
not: the next higher bounded moment gives uniform integrability of each
lower moment. Every subsequential limit therefore has the target moments.
For R above the maximum target rho², its mass above R is bounded by
M(B/R)^m for every m, forcing compact support. Polynomial approximation
then gives uniqueness. Tightness follows from the first moment.

Cutoff removal is uniform in height because
Pr(min U<2epsilon)=1−(1−8epsilon)^3<=24epsilon and |g_t|=1.
The bounded spectral functional-calculus error is at most
2||B||infinity sqrt(24epsilon). Taking height to infinity first and then
epsilon to zero is legitimate. The continuous square-root pushforward
then gives the claimed scaled-degree measure. The CDF has no atoms by
the two-solution/Fubini argument, so all fixed and convergent moving
cutoffs follow. No uncut second moment or H1 bound has been smuggled in.

The endpoint constants also pass independently. At the balanced point,
rho²=4 v^T(I+11^T)v+O(|v|³), in three simplex coordinates. The quadratic
matrix determinant is256, so multiplying its ellipsoid volume by the
Dirichlet density6 gives F(R)~pi R³/2. For the upper tail, the lower
bound is 12/L+O(L^−2). Excluding two coordinates below L^−2/3 costs at
most36 L^−4/3; on the complement a tail event forces one coordinate below
1/(L−3L^2/3). For L>=216 this contributes at most
12/L+72L^−4/3. Hence L Pr(sum1/U>L)→12, and
1−F(R)~3/(4R²). The stated fractional-moment strip, residues, and bounds
follow from these constants and the two elementary CDF bounds.

The phase flow is also exact: <grad U_j,grad phi>=2U_j−1/2, so the three
linear imbalance coordinates scale by exp(2u) and their cubic product by
exp(6u). This is a genuine preservation of the cubic orientation along
the height-phase gradient flow.

## Distributional charges and the interacting source

Let mu be probability measure on S7 and nu_j probability measure on
Z_j={z_j=0}∩S7. With Delta=div grad, the independent one-coordinate check is

    Delta log U_j = −12 mu +12 nu_j.

Off Z_j, Delta U_j=4−16U_j and |grad U_j|²=4U_j(1−U_j), giving the
regular value−12. The singular coefficient follows from the local normal
identity Delta log r²=4pi delta_0 and
Vol(S5)/Vol(S7)=3/pi. Equivalently it follows from the tubular Green
identity in the spectrum note. Since phi is a sum of these four
logarithms, no extra intersection charges arise. Therefore

    Delta phi=6 mu−(3/2)nu,  nu=sum_j nu_j.

For probability shell operators P_p, inverse closure of each shell makes
P_p self-adjoint, and its orthogonal rotations commute with Delta. Put
C=[P_p,P_q], so C*=-C. The convention needed on distributions is

    <C T,f>=<T,C* f>.

Under this convention C applied to an ordinary L2 function agrees with
its ordinary operator action. It also fixes the orientation of all
pushed-forward measures. With W=C phi and D=C nu one obtains exactly

    Delta W=−(3/2)D,   integral W=0,   totalmass D=0.

Both constants vanish because C1=0. Each shell is a finite sum of
rotations, so D is a finite signed sum of probability measures on rotated
great S5s. It annihilates every angular harmonic of degree below32:
test against f and use C* f=−C f=0, the established V110 low-degree
commutator theorem. The same annihilation holds for W.

For the V111 (2,3) witness, F(t)=C exp(it phi)(y) has
F'(0)=iW(y). The exact prime-valuation certificate, with nonzero exponent30
at prime5, proves F'(0) is nonzero. Every field norm in that finite orbit
is positive, so W is smooth near y. Its nonzero point value consequently
implies a nonzero L2 distribution. If D were zero, Delta W=0 would make
W a constant distribution on the connected sphere; its zero mean would
then force W=0. Thus D is nonzero.

There is a stronger regularity conclusion. Combine identical rotated
great S5s in D and select one with nonzero coefficient a. Distinct great
S5s meet it in strictly lower-dimensional sets. At a point away from
all those intersections, the corresponding finite logarithm sum has form

    W=−(a/4)log r + smooth,

where r is normal distance to that S5, up to an innocuous smooth change
of radial coordinate. Therefore the transverse gradient energy contains
a nonzero constant times integral_0^epsilon dr/r, and diverges. Hence

    [P2,P3]phi is not in H1(S7).

This is a certified failure of first-order smoothing for this particular
prime interaction. It does not rule out fractional smoothing, weighted
estimates, or the desert gate, and gives no positivity for the signed
source measure.

## Invariant and isotypic angular-spectrum extension

The subsequent `../spectrum/INVARIANT_SPECTRUM.md` also passes. The finite
group representation is the genuine inverse pullback, so identical phases
are indexed by cosets gH: phi_g=phi_h iff h^−1 g belongs to H. The cutoff
product is group invariant and excludes every rotated divisor. Its lost
L2 mass is bounded by24|Gamma|epsilon, uniformly in height.

With the inner product linear in its second entry, the coefficient
conjugate(chi(g)) in the standard isotypic projector has the correct
position in the moment expansion. For g outside H, every fixed smooth
cutoff moment amplitude times the phase-difference exponential tends to
zero by the analytic-pushforward/Riemann–Lebesgue argument. For h in H,
both phases and gradient magnitudes agree. The coefficient left over is

    (dim V_chi/|Gamma|) sum_(h in H) conjugate(chi(h))
       = dim(V_chi) dim(V_chi^H)/[Gamma:H].

Thus all projected cutoff spectral moments equal this nonnegative weight
times the same gradient-law moments in the limit. The underlying spectral
measures are positive, so the compact moment and cutoff-removal proof
works exactly as in the scalar case. No bound on an uncut Laplacian norm
is used. This proves the full factorization of the limiting finite-sector
and scaled-angular distributions, not merely invariant retained mass.

Two clarifications were sent to the author. The cosets gH should not be
called right cosets under standard terminology. More substantively,
zero weight implies exact absence at every height: g_t is H-invariant,
the central projector P_chi commutes with H, and the chi-isotypic space
has no H-invariant vectors when dim(V_chi^H)=0. Hence P_chi g_t=0 for
every t in that case. Positive weight implies eventual nonzero norm and
the same normalized limiting angular law, with no asserted rate.
