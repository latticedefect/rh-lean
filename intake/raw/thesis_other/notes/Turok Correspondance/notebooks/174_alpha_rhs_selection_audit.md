# Alpha RHS selection audit — what is fixed before the digits?

**2026-09-08.** This is a source-provenance and exact counterfactual audit,
not a new derivation of alpha and not a claim that the full eight-row system fails.

[Calculation](174_alpha_rhs_selection_audit.sage) ·
[JSON receipt](_out/174_alpha_rhs_selection_audit.json) ·
[text receipt](_out/174_alpha_rhs_selection_audit.txt)

Run with Sage's Python environment:

~~~sh
sage -python "174_alpha_rhs_selection_audit.sage"
~~~

## What was already known

Notebook 101 and canonical Chapter 6 §6.4.6 already identify the rank-six
corner system and its two-dimensional kernel. This audit does not claim that
as a new discovery. It tests whether the additional lattice and digit conditions
remove the freedom, checks the proposed walk meanings, and traces the inputs
of the cited verification routes.

Sources read include Chapter 6 §§6.4.2–6.4.6 and its precision note in §6.10;
Chapter 7's channel-consistency discussion; Chapter 13's C3 scope;
Chapter 6 scripts 04 and 09; Chapter 7 script 13; the older canonical
experiments/ch06_alpha constraint receipt; correspondence notebooks 100 and 101;
and the Alpha CapstoneRHS/DetAForced Lean source. No Lean build or axiom audit
was needed or claimed. References to older fresh_derivation material outside
the canonical corpus were not followed.

## What the source checks actually establish

- The older constraint receipt explicitly assigns the alpha digit vector,
  forms rhs=A*c, and recovers c by solving. This proves a round trip,
  not an independent origin for the right-hand values.
- Chapter 7 script 13 is explicitly titled RHS reconstruction from digit
  arrays. It computes A*c and then looks up names for the resulting integers.
  Its cross-particle round trip likewise does not derive the arrays.
- Chapter 6 script 09 evaluates a proposed formula for every RHS slot and
  successfully reconstructs the digits. Its R1 checks the chosen backbone;
  R2 sets g(1)=2^5 before checking it; R3 subtracts the same expression,
  so it is not another independent digit constraint.
- The separate digit-by-walk-polynomial recipe is real: it agrees with
  A^{-1}rhs at the actual moments sigma2=50 and sigma3=34. Symbolically varying
  those two moments does not make the recipes identically equal. Thus this is
  a substantive arithmetic compatibility check between specified formulas,
  but the code still does not select those formulas from a state or action.

These facts establish the limits of the cited derivations. They do not prove
how the formulas were historically discovered, that they were fitted, or that
no stronger derivation could exist elsewhere.

## Heegner and chemical-potential scope check

The follow-up source check reads the original letter's §2d against the current
§9 and canonical Chapter 7 §7.3.1b–c, especially Links 13–14, the local-factor
conversion, and the later stiffness/place tests. Chapter 6 §6.4.6 and receipt 15
already connect the digit system to chemical potentials. These are existing
results, not missing infrastructure:

- Gross–Zagier relates the height to a central derivative and a twisted central
  value. Across discriminants, the common normalisation cancels in the ratios.
  Twisting changes local phases and removes ramified pairs; the explicit
  discriminant factor in the height formula remains.
- The functional-equation sign forces the inert twists to vanish centrally;
  split twists may be nonzero, but even sign alone does not ensure that.
- The lepton depth uses a local determinant at place two; its exact conversion
  to charged-pair factors includes both a normalisation and a Jacobian.
  This local logarithmic derivative is not the global central derivative
  entering Gross–Zagier.
- The electron curve supplies the doubled phases -i and -1. The order-three
  rows come from the other modular corner, not from those phases.
- In the existing alpha effective potential, delta shifts the charge
  conjugate to log(z); in the characteristic-polynomial form the coefficient
  is 122+delta. The determinant identity does not compute delta independently.

The residual family below grants the six corner values. None of the checked
height, phase, or local-factor identities adds a stated equation on its two
remaining parameters. Thus the precise outstanding test is a map from these
arithmetic data to the two prescribed moments, not whether heights and chemical
potentials are connected at all. This is a scope conclusion about the checked
sources, not an impossibility theorem. Letter §9 now carries the connection
and makes the transition to the moment test explicit.

**Subsequent check (175–176):** the thesis's existing c5/c8 prescriptions
do close these two directions. Notebook 175 reconstructs the moments from
the six corner values and c5=-(50+47), c8=2(107)-240. Notebook 176 derives
the determinant from the corner resultants and tests placement of the two
values in all 56 ordered slot pairs. Forty placements have integer solutions;
the original placement uniquely minimizes the squared coefficient norm.
The least-norm principle is an exploratory additional hypothesis, not a
physical principle established by this audit. Thus the earlier scope
conclusion must not be read as denying an arithmetic depth-to-moment route.
The author also clarifies that the alpha fit target is CODATA 2018, not 2022;
the finite alpha comparison here is a consistency check, not independent
validation of that calibration.

Fresh follow-up checks (Sage, 180-bit real arithmetic): the muon place test
was recomputed using x P'(x)/P(x)-H, retaining every eigenvalue multiplicity,
with receipt 93's anchor 0.51099895000 MeV and its fixed base/digits.
For q=2,3,5,7,11,13 the inferred k values are respectively
3.000003215811, 1.079994387834, 1.026244422620, 0.6300581285894,
0.5016382417090, 0.2460973555983. The conditional place-two preference is
confirmed. The single-mode identity converting the charged-pair occupation
to u*lambda/(1-u*lambda), including the normalisation and Jacobian displayed
in letter §9, was also checked exactly in the rational function field.
No new global L-value calculation or absolute height calibration is claimed.

## Exact residual family, granting all six corner values

Let Q(z)=(z^4-1)(z^2+z+1). All integer variations of degree at most eight,
with no constant coefficient, preserving the six corner values are

    Delta g(z) = z Q(z) (a+bz),   a,b integers.

Indeed the difference vanishes at ±1, ±i and the primitive cube roots.
Divisibility by the monic Q preserves integral quotient coefficients; the
zero constant coefficient removes the quotient's constant term.

In coefficient coordinates the two basis vectors are

    v1 = (-1,-1,-1,0,1,1,1,0)
    v2 = (0,-1,-1,-1,0,1,1,1).

They change only the derivative rows:

    Delta g'(1) = 12(a+b)
    Delta g'(-1) = 4(a-b).

The full matrix remains invertible, with Smith diagonal
(1,1,1,1,2,2,8,24) and determinant -768. The two derivative values uniquely
close this family once imposed. This is not a counterexample to that fact.

## Lattice conditions do not close the family

Impose the explicit balanced convention -120 <= c_k < 120. The first and
last coefficients force -118 <= a <= 121 and -94 <= b <= 145, so the
enumeration is exhaustive, not an arbitrary search box.

There are 7,645 surviving integer vectors. All have coefficient sum 32,
so all lie in the integer D8 sublattice of E8. Six have exactly the thesis
vector's squared norm, 24404. The minimum norm in the bounded family is
21650 at (a,b)=(12,-27), not the thesis vector.

An adjacent witness, (a,b)=(0,1), gives

    c = (1,-3,15,-9,-97,114,36,-25)
    rhs = (32,122,255,-629,-145,-147,28,-125)
    alpha_inverse = 137.035981654644808987857939894...

The original gives 137.035999083999997850019345963...
The operator, backbone, six corner values, integrality and E8 membership
are unchanged. Only the derivative moments change.

## The alpha comparison is exact but cannot select its own inputs

Every balanced vector has |delta| < 120/239. On beta in [136,138], the
fifteen eigenvalues have absolute value at most three, giving

    |R(beta)| <= 45/133
    |R'(beta)| <= 45/133^2 < 1.

The map beta -> 137+delta+R(beta) maps this interval into itself and contracts.
Thus every candidate has a unique fixed point there.

For the historical target 137.035999084 ± 0.000000021, the allowed delta
interval is computed exactly over the rationals from
beta-137-R(beta) at the two endpoints. This function is strictly increasing
by the same derivative bound. Exactly one of the 7,645 vectors lies in that
interval: the thesis vector. There is no floating-point threshold ambiguity.

This is a strong conditional discriminator. Using the experimental interval
to choose the two moments would nevertheless use alpha as an input.
No probability or statistical significance is assigned to the count.

## What the walk interpretations establish

Fresh matrix checks give:

| Proposed magnitude | Exact open-walk meaning | Different closed count |
|---|---|---|
| 243 | Five steps from any vertex of the 3-regular Brandt graph | Tr B^5 = 284 |
| 625 | Four steps from any vertex of the 5-regular icosahedron | Tr C^4 = 780 |
| 125 | Three steps from any vertex of that icosahedron | Not used as a trace |

The numbers are genuine counts. The remaining step is an observable map that
makes these particular counts the derivative or residue-class moments of the
same signed polynomial. Regularity alone supplies powers at every length;
it does not choose the lengths, signs, or channel assignments.

## Two simple microscopic interpretations are ruled out

These are controls on possible constructions, not claims made by the digit
polynomial itself:

1. If g were the ordinary character of a 32-dimensional positive Hilbert
   space, |g(-1)| <= g(1)=32. But g(-1)=122. Such a realization is impossible.
   A direct Z/12 graded-character realization can use signed multiplicities;
   matching all twelve character values needs at least 165 positive and
   133 negative multiplicities (298 states total).
2. Five independent binary factors with additive integer charges have
   g(1)=32 but g'(1) divisible by 16, including an integer overall charge
   shift. The desired 243 is not divisible by 16. Thus the binary count
   2^5 alone is not a microscopic derivation of the desired first moment.

A more precise forward target is to construct the actual graded state space
and charge operator N, if that is the intended realization, and calculate
Str(N) and Str(N(-1)^{N-1}) as 243 and -625. Those data must come from the
cell model, not from imposing the already known digit vector. Other
non-character interpretations remain possible.

## Precision and parity corrections

At the stated fixed point, a one-unit fourth-digit change is about 0.01435
historical error bars; a fifth-digit change is about 0.00005979 bars.
The earlier claim that five base-240 digits are experimentally verified
conflicts with this uncertainty accounting and with Chapter 6's own §6.10.
The fine coefficients are conditional outputs, not individually resolved
measurements.

Similarly the parity sums 77 and -45 follow from g(1)=32 and g(-1)=122.
Recovering 137=15+77+45 from them is not independent of the backbone-relative
constraint. The representation-theoretic interpretation is retained, with
the necessary +7 included in 52-14+7=45.

## Changes and remaining scope

The letter's section 10 now states this concrete moment-selection problem.
Chapter 6 records the audit, distinguishes the verification directions,
and corrects the precision/uniqueness claims without changing the
specified RHS, digits, matrix, or successful alpha fixed point.

The six other RHS values have been granted in the counterfactual test,
not physically derived here. The audit therefore isolates at least two
remaining moment requirements; it does not prove that only two physical
inputs remain unexplained in the complete construction.
