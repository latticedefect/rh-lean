# Independent review of the bounded collision structure

2026-10-29. Reviewed `../collisions/COLLISIONS.md`, the stated rational
collision argument and the exact original-table construction in
`../collisions/kernel_certificate.py`.
The analytic/algebraic argument below passes. The rank-six kernel data
are exact external arithmetic, with their separate Lean scope recorded
by the collision branch. No finite scan is used to infer a universal
multiplicity bound.

Let x,z be nonzero rational octavians with the same normalized rotated
field-norm polynomial. Set

    A=L_x L_conj(z)/q(z),
    r=q(x)/q(z), h=inner_product(x,z)/q(z).

Then A is rational, A-star A=r I, A+A-star=2h I, and
N_K(Ay)=r^4 N_K(y). The adjoint here is for the rational octavian metric,
which is the normalized field-trace metric against ordinary complex
conjugation c.

Over the splitting field, N_K is the product of the eight independent
embedding linear forms. Unique factorization makes any invertible
rational norm similitude monomial in these forms. Applying one embedding
and evaluating at 1 gives its multiplier a=A(1) in K. Galois descent
then gives A=M_a tau for a unique tau in Gal(K/Q). This supplies the
claimed classification without a group enumeration or a classification
of integral norm preservers.

All automorphisms tau are involutions and commute with c. Thus

    A-star=M_(tau(c(a))) tau.

For tau different from 1, independence of the distinct field
automorphisms 1 and tau forces h=0 from A+A-star=2h I. Consequently
A squared=−r I, or a tau(a)=−r. Tau=c is impossible because a c(a) is
positive in every real embedding and r is positive.

For tau=1, the same equations give a+c(a)=2h and a c(a)=r. If a is
not rational, a−h generates an imaginary quadratic subfield of K and
therefore a=h+kJ for one of J=i,i sqrt(2),i sqrt(3),i sqrt(6), with
nonzero rational k. Multiplying A by L_z, and then evaluating at 1,
gives M_a L_z=L_x and x=az using ordinary field multiplication. Subtract
the scalar h term to obtain

    M_J L_z=L_(Jz).

The certificate correctly constructs this equation with the original
ordinary field table for M_J and the original octavian table for L_z.
Its four kernels are respectively

    span(e1,e5), span(e3,e6), span(e2,e4), span(e0,e7).

The free columns vanish and the displayed six-by-six minors are
nonzero. These are precisely the four previously proved identity-Q
planes. Therefore, outside the identity-Q class, tau=1 forces rational
proportionality of x and z.

Fix a base y in a nonidentity class and label each rational line by
the automorphism part of A_x=L_x L_conj(y)/q(y). For any two members,

    A_x A_z inverse=L_x L_conj(z)/q(z).

This composition identity is an identity of linear maps, using the
inverse property; it does not reassociate three octonions. It shows
that two distinct lines have different labels, and their labels cannot
differ by c. The eight-element Galois group splits into four pairs
{tau,c tau}, so there are at most four rational lines. Distinct lines
are pairwise orthogonal in the octavian metric because the corresponding
relative tau is nonidentity and hence h=0. Each rational line intersects
a fixed positive norm shell in at most its two opposite points.

This proves multiplicity at most eight on every fixed shell for each
nonidentity normalized-Q class. It does not prove any restriction on
the norm squareclasses in which collisions occur; the separate proposed
squareclass statement must not be inferred from this count.

The added universal normalization bound also passes. If a_n is the
identity-class count, then the remaining multiplicities at most eight
give

    L_n at most [a_n squared+8(r_n−a_n)]/r_n
        = 8+a_n(a_n−8)/r_n.

Counting at most two u-values per allowed integer v in the four binary
forms gives the stated a_n at most 24 sqrt(n), including the additive
eight endpoint allowance. With r_n at least 240 n cubed, dropping the
negative −8a_n term proves

    2 at most L_n at most 8+12/(5 n squared) at most 52/5.

This is a uniform theorem, not an extrapolation from the four shell
classifications. The quadratic-form class criterion also has the
correct four sign translations: unique factorization of real rank-two
modulus forms first matches one factor, and rational independence of
1,sqrt(2),sqrt(3),sqrt(6) forces the remaining translation. An arbitrary
permutation of the four places would overcount rational possibilities.
