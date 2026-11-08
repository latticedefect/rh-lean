# V116: the height connection is retained; coefficient separation is proved

The broader source review confirms the owner's recollection: the actual
desert construction is connected to the actual height. V115 proves
`R_n(t) = exp(-it log n) A_n(t)` for every natural n≥1 and every real t,
using the complete physical shell and the actual sphere integral. The
weighted observable retains this same t, the original Mangoldt weights,
and every prime power. These are exact Lean identities, with no statistical
or height-average substitution. See `HEIGHT_SOURCE_MAP.md` for the earlier
V111–V115 work and the precise older RH interfaces.

V116 closes the arithmetic separation input to the intended uniform
oscillatory estimate. It also proves a coefficient-uniform polynomial
sublevel estimate in every finite dimension, including the needed seven
variables and degree30, with the explicit positive exponent1/3840.
The uniform desert approximation, its signed upper bound, and the final
implication from that particular bound to RH remain unfinished.

## Completed actual-profile separation

For n≥1 and actual complete-shell lifts k,l, let

    P_k(Y) = N_K(L_{k/12}Y / sqrt(n)),
    F_i = P_l ∂_i P_k - P_k ∂_i P_l.

The definitions are the original coordinate field-norm polynomial and
octavian multiplication, connected through V115's proved casts and
physical scaling. They are not fitted polynomials or sampled profiles.

`ProfilePolynomials.lean` proves that P_k is homogeneous of degree 8,
with integer numerator and common denominator D=12^8 n^4. Each F_i is
homogeneous of degree 15 with integer numerator and denominator D².
The degree bounds also cover a zero polynomial.

`ClockMaximum.lean` proves `N_K(u) ≤ N_oct(u)^4`. On the actual unit
sphere every rotated profile has maximum exactly 1, including an explicit
point attaining it. Consequently two proportional rotated profiles
coincide and their scalar is 1.

`CrossGradientRigidity.lean` proves

    (∀ i, F_i = 0) ↔ clockCollision k l.

The proof restricts the polynomials to every affine line, proves the
univariate Wronskian criterion using gcd reduction, obtains global
cross-value equality, and uses the actual maximum-one normalization to
remove the proportionality constant. Polynomial zeros cause no assumed
connectedness or analytic-continuation step.

Thus `clock_noncollision_coefficient_separation` proves, for every
noncolliding pair on every actual shell,

    ∃ i, monomial d, |coeff_d(F_i)| ≥ (12^16 n^8)^(-1).

The nonzero-gradient premise has been discharged. This is a universal
arithmetic separation result, not a finite-shell experiment. The Euler
identity `Σ Y_i F_i=0` is also proved; it is radial annihilation of a
covector in the original coordinates. The conversion to a quantitative
gradient bound in the actual weighted sphere charts is still required.

## Exact amplitude decomposition

`OscillatoryPairs.lean` expands the actual integrated squared shell sum
into all ordered pair overlaps. Colliding pairs contribute exactly 1,
so `shellAmplitude_sub_collision_eq` identifies A_n−L_n with the complete
sum of off-collision overlaps divided by the actual shell cardinality r_n.

It follows formally that a uniform per-pair bound E≥0 gives

    |A_n(t)-L_n| ≤ r_n E ≤ 25^8 n^4 E.

These last implications retain the bound on the actual pair integrals
as an explicit hypothesis. They do not prove that E decays with t.

## Completed quantitative polynomial analysis

`PolynomialSublevel.lean` proves, for every real polynomial P of degree
at most d>0, ε≥0 and δ>0 with some coefficient of magnitude at least δ,

    length{x∈[-1,1] : |P(x)|≤ε} ≤ (C_d ε/δ)^(1/d).

C_d is an explicit finite expression in the Lagrange basis on a fixed
integer grid. The proof constructs sufficiently separated points from
positive measure and applies exact interpolation. It covers all real
coefficients and ε=0; no numerical measure estimate is an input.

`PolynomialSublevelFibers.lean` proves the Fubini split into fibers with
a small chosen coefficient and fibers controlled by the one-variable
bound. `MultivariatePolynomialSublevel.lean` connects this to the actual
product measure on [-1,1]^m, proves polynomial slicing and degree and
coefficient inheritance, and discharges the measurability conditions.
`PolynomialSublevelInduction.lean` completes the dimension induction.
For every polynomial P in m variables of total degree at most d>0,
ε>0, and a coefficient of magnitude at least δ>0, it proves

    volume{x∈[-1,1]^m : |P(x)|≤ε} ≤ K(d,m)(ε/δ)^(1/(2^m d)).

K(d,m) is an explicitly defined finite positive constant. The ordinary
Lebesgue-box measure is identified with the product restriction; no
measure normalization is hidden. For seven variables and degree30 the
exponent is1/3840. This is weaker than the earlier paper exponent1/210,
but a fixed positive exponent is adequate for the intended polylogarithmic
application once the remaining analytic steps are proved. The theorem
still needs to be applied to the actual sphere-chart polynomials; it does
not itself establish their coefficient scale or the oscillatory estimate.

## What the wider height audit establishes

The same-height return identity was already fully proved in V115. The
earlier uniform polylogarithmic transfer in V113 is a reviewed paper
argument; V114 proves a conditional formal transfer and V115 connects it
to the actual objects. This run advances its missing analytic inputs.

The older project also contains genuine conditional theorems concluding
Mathlib's RH: a fixed-height compensated Mellin bound, a fixed-window
one-sided swing bound, and other analytic interfaces. The Mellin source
is copied byte-for-byte and freshly compiled here. The other endpoints
were source-inspected with their historical build evidence; they were
not all freshly recompiled in isolation. Their distinct hypotheses must
be respected. None inspected establishes the growing-height gate-to-RH
implication with exactly the desert quantifiers.

`FixedHeightDefect.lean` proves uniform decay of the explicitly defined
fixed-ordinate exponential kernel, and finite sums of those kernels,
when X≤(log t)^A. This delimits one proposed zero-detection argument.
It is not an explicit formula for zeta and does not disprove a possible
implication from the actual arithmetic gate to RH.

## Remaining obligations and validation

The next analytic obligations are the sphere-chart and metric bridge
with uniform constants, and the
logarithmic-cutoff oscillatory integral estimate. Only then can the
completed finite reductions yield the unconditional uniform transfer.
An independent signed upper estimate and a valid RH implication with
the exact required quantifiers are further obligations.

`check-all.sh` rebuilds the full V115 actual-object prerequisites and all
completed V116 modules into fresh output directories. `Audit.lean`
requests transitive axiom reports for every public named declaration.
`VALIDATION.json` records the successful final build, standard-axiom
checks, original source equality, and preservation of earlier manifests.
Independent reviews are `REVIEW-mathematics.md` and `REVIEW-analysis.md`.
Development logs are retained as history and are not final build evidence.
No web survey or statistical proof was used. Exact averages
remain legitimate mathematical objects when their statements are proved
in Lean; empirical averages remain discovery evidence only.
