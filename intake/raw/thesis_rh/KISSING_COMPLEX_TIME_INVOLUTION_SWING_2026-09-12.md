# A phase-dependent involution constructed from the twelve-contact geometry

12 September 2026. Continuation of Tom Blackburn's complex-time, chiral
packing and vacuum-stability proposal. This calculation starts with the
actual twelve cuboctahedral directions and the seven invariant pair patterns,
not an assumed quantum Hamiltonian. It establishes finite operator algebra
and a stability test. Physical dynamics and the RH resonance identification
remain open. No Lean module was created or compiled.

## 1. The seven-dimensional algebra contains three identical doublets

Use the vertices, proper rotation group, and ordered-pair orbits of
`KISSING_PAIR_ROTATION_PROJECTION_2026-09-12.md`. The invariant operator
space has dimension seven. Conjugation by the spatial antipode C splits it
into five even and two odd dimensions.

Number the pair orbits by the lexicographically first unassigned pair, as in
the receipt. Write E_j for their indicator matrices. The two odd matrices are

    A = E_1 − E_2,       S = E_4 − E_5.

Exact integer calculation gives

    A^T = −A,   S^T = S,   C A C = −A,   C S C = −S,
    S² = −A²,   SA = −AS,   S⁴ = 8 S²,   tr(S²) = 48.

Consequently P = S²/8 is an orthogonal projector of rank six. Put

    X = S/sqrt(8),     Y = i A/sqrt(8),     Z = C P.

All three are Hermitian, supported on P, and satisfy

    X² = Y² = Z² = P,       XY = iZ,       YX = −iZ.

Thus the actual pair-orbit differences give Pauli algebra on a rank-six
subspace. This is three copies of a two-component system, not one doublet
identified by a coincidental dimension.

An explicit basis proves the multiplicity. Let the columns of E be the
functions xy, yz, zx evaluated at the twelve vertices, and put O = S E.
Then

    E^T E = 4 I_3,    O^T O = 32 I_3,    E^T O = 0,
    C E = E,         C O = −O,
    A E = O,         A O = −8 E.

The normalized columns e_j = E_j/2 and o_j = O_j/sqrt(32) give

    X e_j = o_j,   X o_j = e_j,
    Y e_j = i o_j, Y o_j = −i e_j,
    Z e_j = e_j,   Z o_j = −o_j.

Every proper rotation acts by the same three-dimensional matrix on the e
and o triples. Its character-square average is one, verifying irreducibility
of that three-dimensional representation. The six-dimensional space is
therefore a rotation representation tensor a multiplicity doublet.

The remaining six dimensions include the uniform photon. Both S and A
annihilate the uniform vector. No geometric map from this doublet to the
golden Brandt doublet has been established by this calculation.

## 2. Construct the involution before postulating a time law

For a complex phase z, define the entire matrix family

    F(z) = I − P + cos(z) X + sin(z) Y.

The anticommutation identities prove F(z)² = I for every complex z.
For real z it is also Hermitian and unitary. On each paired basis its
active block is

    F(z)|_pair = [[0, exp(−iz)], [exp(iz), 0]].

The photon is fixed for every z because it lies in ker(P).

For two successive flips the exact product is

    F(z_2) F(z_1)
      = I − P + cos(z_2−z_1) P − i sin(z_2−z_1) Z
      = I − P + exp(−i(z_2−z_1) Z) P.

Thus two phase-dependent mirrors produce a continuous rotation on the
active doublets. Choosing an increasing real phase gives a handed sequence
of such rotations without changing the uniform mode. The geometry has
supplied the family; it has not supplied z as a function of physical time,
the branch selection, or the rate. It has also not supplied a 6-pi rather
than 2-pi winding prescription.

## 3. Complex phase: involution is weaker than stability

Write z = theta + i eta. On the active subspace,

    F(z)^* F(z) = cosh(2 eta) P − sinh(2 eta) Z.

Hence the singular values are exp(eta) and exp(−eta), each threefold.
The map stays involutive even when it is not unitary. Repeating one fixed
F(z) merely alternates because F(z)²=I; nonunitarity of one flip alone is
not an exponentially growing repeated evolution.

Growth occurs for repeated two-flip steps with a fixed difference
delta = z_2−z_1 = a+i b. Their active eigenvalues are exp(−i delta) and
exp(i delta); powers have gains exp(n b) and exp(−n b). Both directions
remain bounded for every active input and all integer n exactly when b=0.

For an active balanced state with <psi,Z psi>=0, one flip gives

    ||F(theta+i eta) psi||² = cosh(2 eta) ||psi||²,
    excess = 2 sinh(eta)² ||psi||².

These formulas use the actual positive uniform metric on the contact space.
They do not mean all physical complex time must be real. A fixed imaginary
offset shared by successive flips cancels from delta, while a varying one
produces a boost in this family. Imaginary-time semigroup evolution can
legitimately be nonunitary; the physical trajectory has to be specified.

There is also a direct warning against using Krein conservation alone.
On the active subspace exp(b Z) preserves the indefinite form X since
Z X = −X Z:

    exp(b Z)^* X exp(b Z) = X,

yet it has growing and decaying eigenvalues for nonzero real b. Its positive
Born norm detects the growth that the indefinite form permits.

## 4. The precise RH bet, and what is not established

Let rho = 1/2 + sigma + i gamma. If the actual arithmetic scale step at q
were realized by a two-flip phase difference

    delta_q(rho) = −i(rho−1/2) log(q)
                 = gamma log(q) − i sigma log(q),

its two gains would be q^sigma and q^(−sigma). Repeating this step on both
branches would be bounded precisely at sigma=0.

This is an explicit proposed matching to test, not a derived resonance law.
The calculation does NOT show that every zero of xi supplies such a state,
that the theta/Brandt realization induces these phase differences, or that
the full vacuum evolution is bounded. Those are the arithmetic and physical
claims that would make the criterion an RH argument. The archimedean term
and actual Pólya windows must be included; a prime-only phase calculation
cannot replace them.

Golden inflation/deflation remains a separate existing structure. The new
X,Y,Z triple can represent any two-by-two algebra algebraically, including
a matrix satisfying x²+x−1=0, but manufacturing that matrix here would not
prove an intertwiner with the actual B_2(167). We do not do that.

## 5. Relation to the seven/137 split

X,Y,Z and F(z) commute with every proper rotation. Hence conjugation by
F(z), or the corresponding F(z) X F(z)^* operation on correlation matrices,
preserves the seven-dimensional invariant sector and its 137-dimensional
complement. This follows by commuting F through the rotation average.

The complex-phase motion therefore respects the previously computed split.
It does not prove that seven modes are blocked. It also retains the earlier
group-choice controls: reflections change invariant rank to five, while
fixing an oriented [111] vector changes it to 48. The active threefold
multiplicity is a rotation representation, not an established assignment of
physical colour charges.

Script: `sage/kissing_complex_phase_involution_2026_09_12.py`.
Receipt: `sage/_out/kissing_complex_phase_involution_2026_09_12.json`.
All finite matrix checks use exact integers and fractions. Complex-phase
identities above follow analytically from the checked Pauli relations.
