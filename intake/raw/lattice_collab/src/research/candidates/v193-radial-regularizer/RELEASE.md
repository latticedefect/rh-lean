# Accepted V193 actual radial regularizer derivative bound

**Lean verified with independent intended-object review.** The independently
defined radial factor on actual ClockEuclidean is literally

    R_epsilon(v) = phaseScalarQuotient(norm(v)^2/epsilon^2) smul v.

The unchanged scalar quotient, Euclidean norm and totalized zero are retained.
One positive constant K is selected before every epsilon>0 and every vector
v, with norm(fderiv Real (R_epsilon) v)<=K. Actual differentiability is proved;
zero, the cutoff thresholds and the unbounded tail are included. The exact
derivative formula is, with u=norm(v)^2/epsilon^2,

    DR_epsilon(v)[w] = g(u) smul w
      + (2/epsilon^2 * deriv g u * inner Real v w) smul v.

It holds for every real epsilon, including zero; so do global smoothness and
the value bound norm(R_epsilon(v))<=norm(v). For positive epsilon, the
operator norm is at most 1+2*abs(u*deriv g u), hence K=1+2*B from V192.
See the exact endpoints in
[RadialRegularizer.lean](RadialRegularizer.lean).

This supplies the literal radial factor in V188's unchanged escape field.
The mathematical supplier is V192 over actual PhaseCutoff; the V188/V191
consumer chain is context, not a chronological compiler dependency.

[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[axiom audit](evidence/Audit.log). All 3 fresh source/object/log triples
match, including the existing scalar supplier; 251 baseline identities are
checked. All 7 defining-module constants (6 public,
0 private, 1 generated) pass complete transitive axiom
checks at default limits, using only permitted standard axioms.

Actual varying-shell profile derivatives, cross-gradient derivative transport,
uniform composite cost, optimization, original-weight summation, independent
signed control, uniform transfer and the exact RH implication remain open.
The actual-height connection remains proved. Frozen TASK/REPORT preserve the
author stage; RELEASE/current STATE register acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v193-radial-regularizer/check.py --output .build/v193-native
```

In the shared motu workspace, check the driver before recovery and writes.
Immutable input pins remain enforced; NEXT_TASK is historical navigation.
A focused commit and verified normal push precede another unit.
