# Primon-paper Kesten--McKay audit (2026-09-06)

Scope: source-level comparison only. No Lean, MCP, build, or numerical process was
run. The paper is [De Clerck--Hartnoll--Yang, arXiv:2507.08788v1](https://arxiv.org/html/2507.08788v1),
especially section 5.5, equations (114)--(118), and section 6.

## Exact normalization comparison

Put

```text
q = N(mathfrak p) = |mathfrak p|^2 = #(O / mathfrak p).
```

Equation (114), in the normalized spectral coordinate `x in [-2,2]`, is

```text
rho_q(x) = (q+1) sqrt(4-x^2)
           / (2*pi * (((q+1)^2/q) - x^2)).
```

This is the probability Kesten--McKay law for the adjacency spectrum of a
`(q+1)`-regular graph after division by `sqrt(q)`. Thus `q` is the residue-field
cardinality, not the complex magnitude `|mathfrak p|`. For example,
`mathfrak p = 1+i` has `q=2` and the corresponding regular degree is `3`.
The displayed left side of (114), `sum_k delta(x-c_p^k)`, also omits the
normalizing level count; it must be read as a normalized empirical limit (as
the paper's normalized histograms and subsequent level average require), since
the right side has mass one.
The paper's final section says degree `|mathfrak p|^2`; equation (114) itself has
the standard `q+1` degree convention, so that sentence has an apparent
off-by-one convention/slip and should not override the displayed density.

`ClassicalRH/KestenMcKay.lean:30-33` defines

```text
kmDensity q y = (q+1) sqrt(4q-y^2) / ((q+1)^2-y^2)
```

on its support, without `1/(2*pi)`. Its scaled weight is defined at lines
100--105 by `kmWeight q c x = kmDensity q (x*c)*c`. With `c=sqrt(q)`, elementary
algebra gives

```text
kmWeight q (sqrt q) x
  = (q+1) sqrt(4-x^2) / (((q+1)^2/q)-x^2)
  = 2*pi * rho_q(x).
```

Therefore the Jacobian in `SerreWeakConvergence` at lines 68--75 is correct,
and its missing factor is exactly `1/(2*pi)`. The accepted internal test
`RHClose/KestenMcKayNormalizationObstruction.lean` proves the consequence
without assuming the exact mass: `scaledKMMass_le_one_of_serre` (lines 68--78),
`scaledKMMass_two_ge_two` (114--146), and
`not_serreWeakConvergence_two` (150--157). This rejects the present definition,
not the normalized Kesten--McKay theorem.

The same correction divides the proved unnormalized log-potential formula
`ClassicalRH/KMLogPotentialProved.lean:1153-1292` by `2*pi`. Its normalized
right side is

```text
(q-1)/2 * (log q - (1/2) log(q^2 - 2q cos(2 theta) + 1)).
```

The sign criterion in `km_log_potential_positive_proved` (lines 1297--1314) is
unchanged because the correction factor is positive. The old axiom in
`ClassicalRH/KestenMcKay.lean:701-705` and the proved replacement both concern
the unnormalized local definition.

## What the averaged primon calculation establishes

Equation (115) computes `average_k(log L_k)`, initially in the Euler-product
region `Re(s)>2`; the resulting prime series converges absolutely for
`Re(s)>1`. Exponentiating gives a geometric-mean-type object
`exp(average log L)`. It is not `average L`, and it is not `log(average L)`.
For positive real partition functions Jensen gives only
`average(log Z) <= log(average Z)`; complex `L`-values additionally require a
choice of logarithm branch. Thus zeros or divergences of the plotted proxy do
not imply corresponding zeros of individual L-functions or their arithmetic
average.

The paper itself limits the claim: it says the continued averaged logarithm can
have different analytic properties from the individual analytically continued
L-functions. Its support assertion `-2 <= c_p^k <= 2` is explicitly tied there
to the Ramanujan conjecture. Equations (117)--(118) are asymptotic; the proposed cancellation
of a divergence is a belief based on numerics; figure 6 uses complex primes
with magnitude below 1000; and appendix C's equation-(114) histogram uses 995
energy levels. Section 6 explicitly leaves the passage from the natural
Euler-product half-plane `Re(s)>2` to the critical line `Re(s)=1` unresolved.

## Verdict for the current entropy/RH route

The paper is useful as an external normalization and parameter-convention
check, and it motivates a corrected normalized Kesten--McKay interface. It
does not prove the local `SerreWeakConvergence` property for the project's
abstract eigenvalue family, an entropy/Poincare inequality, an identification
with the zeta zero divisor, or a Weil-positive quadratic form. Its graph
interpretation is suggestive only. The bounded reusable action is to define a
separate normalized density/weak-convergence statement and derive normalized
versions of the already-proved log-potential formula and positivity theorem;
that repair should not be presented as progress on the remaining RH coercivity
gate.
