# Independent review: projective unit triality and all-degree sectors

Reviewer: readout agent, 2026-10-29. Reviewed operators/OPERATORS.md
independently of its author, with the saved original-table certificate.
**Pass at the stated algebraic scope.** Two notation clarifications were
sent to the author: triples are orthogonal triples; Aut(O) in the group
identification means norm-preserving lattice automorphisms, not octonion
algebra automorphisms.

## 1. Both companion components are projectively well-defined

The defining relation g L_x h^-1=L_(kx) composes componentwise, with the
h inverses occurring in the required reverse order after multiplication.
The author correctly keeps the inverse-generator word in the same order
as the first-component word; ordinary group inversion is not substituted.

For an orthogonal triple with g=I, x=1 gives h^-1=L_a, a=k1. Evaluation at1
then gives kx=x star a. The relation becomes L_x L_a=L_(x star a) for every
x, exactly the middle-nucleus condition. The real octonion middle nucleus
is R, and orthogonality forces a=±1. Thus both companion components are
simultaneously ±I. The generator triple (-I,-I,I) handles first component
-I. Therefore both [h] and [k] are independent of the chosen word in [g].

The projective inverse-generator map has image in Gbar and squares to
identity on generators. It is consequently an automorphism. The exact
seven-unit frame witnesses why the same assertion fails without the
central quotient: after appending -1 the triple is (I,-I,-I).

## 2. Identification with W(E8)^+ is not circular

Every L_u preserves the integral lattice and the norm. Its determinant
is positive because unit left multiplication varies continuously from the
identity on the connected real unit sphere. Thus G is a subgroup of the
orientation-preserving lattice isometry group.

The root-reflection identity D_u=r_u r_1 has the correct sign: r_1 is
minus octonion conjugation. Products D_u D_v^-1=r_u r_v generate all even
root-reflection products. Since their projective classes are the image
of the already well-defined last-component map, the map Gbar onto
W(E8)^+/{±I} is surjective.

For E8 the full orthogonal lattice isometry group equals W(E8). The
chamber-stabilizer argument is valid: an isometry permutes the shortest
vectors, hence the E8 roots; Weyl-group chamber transitivity reduces it
to a Dynkin-graph automorphism, and E8 has none. This is a statement about
lattice isometries, not multiplicative automorphisms of the octavian order.

Now G is already contained in W(E8)^+, both are finite and contain ±I,
and their central quotients have a surjection in the opposite direction.
Cardinality forces equality. No assumed group order, triality order3,
or classification of its outer automorphism group is used.

## 3. Sector transport and the unit-shell square

The genuine representation rho(g)f(y)=f(g^-1 y) is essential and is used
correctly. Generator Moufang identities extend through words to
rho(g)T_n=T_n rho(tau g). The isotypic-projector formula follows by changing
variables in the finite-group character average. Odd functions are killed
by antipodal shell pairing, so passage to the projective group loses no
nonzero shell output.

Two successive shell operators remove the order-two twist, so their
products and commutators are G-equivariant. On a tau-fixed irreducible,
Schur's lemma permits a unitary involutive implementer J_chi, giving
T_n=J_chi tensor B_(n,chi). It does not bound the multiplicity operators.

The unit-shell element E is both a group-algebra element and a twisted
intertwiner. Therefore it preserves isotypic components and vanishes on
non-tau-fixed types. On a fixed type it is c_chi J_chi tensor I, with
real c_chi by self-adjointness. E commutes with every shell by inverse
closure of the units. E² is central; this also follows directly in the
finite group algebra from the generator shell permutations, without
requiring an unproved faithfulness assertion about one angular block.
On supp(E), sign(E) removes the twist and commutes with every T_n, exactly
as stated. Its kernel remains a separate sector and is not silently removed.

## 4. Uniform invariant projection and its constant

The 240 units give120 distinct projective generators; the identity occurs
once among these120. The normalized average M is self-adjoint and has
spectrum at least1/120-119/120=-59/60. Equality in the averaging contraction
shows that its 1-eigenspace is precisely the common invariant subspace.
Finiteness of the group then supplies a degree-independent spectral gap.

The explicit120D² estimate is correct. For v orthogonal to invariants,

a group average of ||rho(g)v-v||² equals2||v||². A word of length<=D has
squared displacement at mostD² sum_s ||rho(s)v-v||². The latter sum is
240<v,(I-M)v>, giving ||v||²<=120D²<v,(I-M)v>. Together with the lower
spectral bound this proves the displayed power-convergence estimate.
An entirely explicit available diameter bound is D=240^8-1: a lattice
isometry is determined by the images of eight independent roots, each
with at most240 choices. This crude bound is not a useful desert rate.

The claims in §§1–4 correctly stop short of bounding growing multiplicity
norms; those sections alone do not assert that the actual height clock
survives the invariant projector. Section5, reviewed next, proves that
survival separately.
The finite matrix certificates support the algebra but are not a new
formalization of the full word/representation arguments.

## 5. Actual-clock invariant mass

Section5 passes independent review. The stabilizer H of Q is a genuine
subgroup of the projective group because Q is even. A constant phase
difference on any open set gives a proportionality of homogeneous degree8
polynomials on an open cone; the polynomial identity theorem extends it
globally. Equality of the maximum1 on the sphere forces proportionality
constant1. Thus a nonstabilizing group element has no locally constant
phase difference, even if the complement of the divisors is disconnected.

The critical set is null: in a connected analytic chart, a nonconstant
analytic phase has at least one derivative that is not identically zero,
and its critical set is contained in the null zero set of that derivative.
At noncritical points the phase is a local coordinate. A countable chart
cover, partitioned into disjoint measurable pieces if necessary, therefore
shows that the pushforward of any finite absolutely continuous measure is
absolutely continuous. Its finite mass gives an L1 density. The same
argument applies to finite complex measures with integrable amplitude.

Riemann–Lebesgue kills precisely the nonidentical phase cross terms.
The stabilizer terms equal1, proving

    ||P_G g_t||² → |H|/|Gbar| >0.

This is actual-clock survival, not an assumed identification with the
coherent readout state. No convergence rate or value of |H| is claimed.

## 6. Joint finite-sector and angular law

The extension `../spectrum/INVARIANT_SPECTRUM.md` also passes independent
review, including the character coefficient and cutoff removal.

For the genuine representation with inner product linear in the second
argument, P_χ=(d_χ/|Γ|)Σ_g overline(χ(g))ρ(g). The cutoff is Γ-invariant,
so projection commutes with it. At fixed cutoff the positive spectral
measure has moments computed by conjugating the scaled Laplacian; all
nonstabilizer terms vanish by the weighted argument above. The surviving
coefficient is exactly

    (d_χ/|Γ|) Σ_(h∈H) overline(χ(h))
       = d_χ dim(V_χ^H)/[Γ:H].

The conjugation expansion uses only smooth cutoff clocks, so it does not
put the singular uncut clock in the Laplacian domain. Moment tightness,
uniform integrability using higher moments, and compact determinacy give
the fixed-cutoff measure limit. The uniform L2 error √(24|Γ|ε) controls
every bounded spectral observable by at most twice its supremum norm
times that error. Taking height to infinity before ε to zero therefore
removes the cutoff legitimately.

The resulting sector weights sum to1 by the dimension formula for the
permutation representation on Γ/H. When dim(V_χ^H)=0, that sector is
identically absent because the original clock is H-invariant; this is
stronger than just an asymptotically zero weight. In every surviving
sector the normalized angular limit is the same law of
(1/4)√(Σ_j1/U_j−16), U distributed as Dirichlet(1,1,1,1).

The invariant actual clock consequently retains both a positive total
mass and the original linear-in-height angular scale. These conclusions
are compatible with the coherent invariant carrier in
`INVARIANT_ADDENDUM.md`; neither result supplies the remaining scalar
readout comparison or growing-multiplicity norm bound.
