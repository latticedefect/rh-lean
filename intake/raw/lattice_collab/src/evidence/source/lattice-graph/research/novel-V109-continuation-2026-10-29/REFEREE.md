# V109 independent correctness and scope review

2026-10-29. Reviewer did not write `energy_audit.py` or `associator_exact.py`.
Read `AGENTS.md`, `RESEARCH_WORKFLOW.md`, ledger (61)–(70), V108's two scripts,
`Lock24.lean`, and the V103 multiplication/lattice definitions. No input or
shared source was modified. This review is confined to the two interrupted
leads; it makes no claim about RH.

## Verdict

The repaired exact energy classification and associator counterexamples pass
review. The universal exclusion of an odd third unit exponent is **proved**
by elementary relative norms, as detailed below. The original V108 wording
confused two dual objects and its rounded class histogram included generic
points; those claims must not be carried forward.

## Norms, energy, and closure

Put `K = Q(i, sqrt(2), sqrt(3))` and `F = Q(sqrt(2), sqrt(3))`. Here the bar
in `z = w bar(w)` is **field complex conjugation**, not octonion conjugation.
Let `z_j = |sigma_j(w)|^2 > 0` at the four complex places. With the existing
star multiplication the exact normalization is

    N_star(w) = Tr_F/Q(z)/4 = Tr_K/Q(z)/8 = (z_1+z_2+z_3+z_4)/4,
    N_K/Q(w) = N_F/Q(z) = z_1 z_2 z_3 z_4.

Thus AM–GM proves `N_K(w) <= N_star(w)^4`. Equality holds exactly when
`z` is rational, equivalently all four moduli are equal. On the norm-`p`
shell it is exactly `z=p`. Hence the square-root and eighth-root radii agree
exactly at these energy-free elements. This is a standard AM–GM identity,
not a new arithmetic theorem.

Energy-free elements of the **ambient field K** are closed under field
multiplication. The energy-free elements of the octavian lattice
`O = p_3^(-1)` are not necessarily field-closed: `O` is a fractional ideal,
not a field subring. For example

    theta = (sqrt(6)+i sqrt(3))/3 lies in O and is energy-free,
    theta^2 = 1/3 + (2/3)i sqrt(2) is energy-free but is not in O.

The last membership failure was independently checked by exact rational
reduction in V103's lattice basis. Its scalar coordinate `1/3` cannot occur
in that triangular basis, whose scalar coordinates are multiples of `1/2`.
Under star multiplication, membership in O is preserved but energy-free
status need not be. These are distinct closure assertions.

## The primal torus and the lock are dual, not identical

Let `H = {y in R^4 : sum y_j=0}` and let `Lambda` be the lattice generated
by the squared-modulus log vectors of the three field units

    U1 = 1+sqrt(2), U2 = (sqrt(2)+sqrt(6))/2, U3 = 1-zeta_24.

V108 computes `eta(w) = (log z_j - mean(log z))` and coordinates `c` in
this basis. Half-integer `c` means that `[eta(w)]` is 2-torsion in the
**primal modulus torus** `H/Lambda`.

In contrast, `Lock24.lean` and ledger (63) define the lock as
`Hom(E_K/mu_K, {+1,-1}) = Hom(Lambda, {+1,-1})`: 2-torsion in the
**dual frequency torus**. Merely giving both objects three binary
coordinates does not identify them canonically. The correct intrinsic
relation is a perfect pairing. A primal class represented by `lambda/2`
corresponds to `lambda mod 2 Lambda`; a lock character evaluates on this
as `b(lambda)`. In the selected unit basis it is `(-1)^(b dot m)` for
`m=2c mod 2`. An interpretation using un-doubled frequency evaluation must
respect the associated factor of two; it is not automatically this sign.

The distinction is also consistent with PARI's primary documentation:
its ideal log vector and character dual-log vector are distinct and pair
by a dot product. See [PARI: Hecke Grossencharacters](https://pari.math.u-bordeaux.fr/dochtml/html/Galois_theory_and_class_field_theory.html).

Additional V108 issues:

* The old histogram assigned `round(2c) mod 2` to **every** product,
  including points not near the half lattice. That histogram is invalid
  as a half-torsion histogram. V109 correctly restricts it to certificates.
* A tiny residual when projecting eta onto the unit-log span is automatic:
  the three unit logs span the three-dimensional H, and eta is in H by
  definition. It is not evidence of a special arithmetic relation.
* A point outside 2-torsion is not thereby known to have infinite order.
  V109's separate exact infinite-order witness fixes this distinction.

## Exact criterion and the missing half-torsion direction

Write `b_i=U_i bar(U_i)`, so

    b1 = 3+2 sqrt(2), b2 = 2+sqrt(3),
    b3 = 2-(sqrt(2)+sqrt(6))/2.

For every nonzero `w in K`, with `z=w bar(w)`, the following criterion is
**proved**:

    2 eta(w) = sum_i m_i eta(U_i), m_i in Z
    iff z^2 = r product_i b_i^(m_i), for some r in Q_{>0}.

Indeed the logarithmic equality says the embeddings of the quotient on
the right all have the same positive value, so that quotient is rational;
the converse follows by subtracting mean logs. Taking norms gives
`r=sqrt(N_K(w))`. Consequently a rational-square field norm is necessary
for half-torsion; a rational fourth-power field norm is necessary for
integer coordinates. Neither necessary condition alone is sufficient.

**Universal selection rule: every such m has even m3.** This applies to
all nonzero `w in K` satisfying the 2-torsion premise, not just the sampled
products. The proof is independent of star multiplication:

1. Both b1 and b2 are squares in F, since U1 and U2 are real units.
2. Let `g` flip sqrt(2) and fix sqrt(3). Then
   `N_F/Q(sqrt(3))(b3) = b3 g(b3) = 2-sqrt(3)`.
3. If m3 were odd, the criterion would make b3 a rational multiple of an
   F-square. Applying that relative norm would make `2-sqrt(3)` a square
   in `Q(sqrt(3))`.
4. It is not: its positive square root is
   `(sqrt(6)-sqrt(2))/2`, which is negated by g and is nonzero.

This contradicts step 3. Thus only the four parity vectors with last
coordinate zero can arise. All four occur among the supplied exact
certificates, so the restriction is sharp for this dataset. Do not state
that the dual lock has lost four classes: the lock still has all eight;
the theorem restricts which primal 2-torsion classes field elements attain.
The calculation is standard field/unit algebra, without a novelty claim.

## Independent numerical-certificate and associator checks

The bounded domain contains 78,336 ordered pairs from cached energy-free
lists at norms 2, 3, 5. Review of `energy_audit.py` found its exact rejection
criteria valid: a nonsquare field norm precludes half-torsion; otherwise,
nonintegrality of the characteristic polynomial of `z^2/sqrt(N_F(z))`
precludes it being a norm of a field unit. No unresolved integral case
remains in the output. Floating coordinates only propose integer exponents.

Independently using V103's original eight-coordinate field table, rather
than V109's four-coordinate multiplication, I verified all **115 distinct
positive identities** in `energy_audit.json`. I also checked that their
third exponents are all even.

The infinite-order witness has `z=10-6 sqrt(2)`. Its ratio to its
sqrt(2)-conjugate is `(43-30 sqrt(2))/7`, whose trace from F is `172/7`.
If `[eta(w)]` were torsion, a positive power of this ratio would be an
algebraic unit. The ratio would then be an algebraic integer, contradicting
its nonintegral trace. This proof is sound and rules out torsion of every
order for this witness.

All three associator examples were independently recomputed using V103's
octonion table, with octonion inverse `bar_oct(R)/N_star(R)`. The norm-one
quotient `A=((x star y) star z) star (x star (y star z))^(-1)` has real
parts `1`, `1/5`, and `-1/15`, as reported. All inputs are energy-free
octavians of norms `(2,3,5)`.

More strongly, with y and z fixed, the norm-2 inputs

    x=sqrt(2),  x'=(2 sqrt(3)+i sqrt(6))/3

give real parts `1` and `-1/15`, although `(x'-x)/2` lies in O. I checked
this exact lattice membership independently. They therefore have the
same nonzero reduction in `O/2O` and the same V107 projective null class.
The trace and the full associator do not descend to those prime classes.

This is a decisive **refutation of that proposed descent**, including the
sign of the real trace in this example. It does **not** refute every
possible coarser quotient, class average, or different three-prime
invariant. Such alternatives need a new definition and a new decisive
question; they do not inherit a positive result from these examples.
