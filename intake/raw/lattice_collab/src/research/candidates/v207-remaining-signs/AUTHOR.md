# V207: pmm primitive coprime obstruction

Author candidate. Full build, transitive axiom audit and independent review
are required before acceptance.

The intended endpoint `DesertOctavian.V207.actual_pmm_primitive_coprime_obstruction`
uses the complete original `ShellIndex` shells and physical `k/12` lifts.
For a prime p different from 2 and 3, n=p^e>=5, and any positive integer m
coprime to n, retain an original coefficient witness c for i:ShellIndex n
with some c_k not divisible by p. If j:ShellIndex m satisfies the full
`V205.linkedTransport ... n m true false`, physical i lies in one of the four
known coordinate planes (0,7),(3,6),(1,5),(2,4), as the existing
`V206.knownPlane` predicate states.

The partner need not be primitive or have prime-power norm. The coefficient
premise is local at p, weaker than gcd-one primitivity. Neither an empirical
profile label nor a finite calculation replaces the full all-real-input
quadratic transport hypothesis.

## Exact original-lattice mechanism

The accepted V205 support law gives A={0,2,4,7} or B={1,3,5,6} for each lift.
The cm2 polarized entry(0,1) equals +normSq on A and -normSq on B. Positivity
excludes opposite-cut partners. Accepted cm3 entry identities give all four
negated cross products between the constituent two-coordinate planes.

The new integer split coordinates differ from V206:

- A: z=(x0,3x7,3x2+x4,x4-3x2), with
  `3 normSq x = 3z0²+2z1²+z2²+z2*z3+z3²`.
  They recover **three times** every original coefficient.
- B: z=(2x1+2x5,2x1-2x5,2x6+4x3,2x6-2x3), with
  `4 normSq x = z0²+z1²+z2²+2z3²`.
  They recover **twice** every original coefficient.

Integrality and recovery are proved directly from the original octB basis and
the literal physical scale. On A, square completion yields both identities

```
12 normSq x = 12z0²+8z1²+3z2²+(z2+2z3)²
12 normSq x = 12z0²+8z1²+(2z2+z3)²+3z3².
```

Thus every split-coordinate square is at most 4n on either cut. At p!=3 on
A and p!=2 on B, original p-local primitivity gives a split coordinate not
divisible by p. Coprimality and the exact scaled cross identities force n to
divide every cross-block product. V206's proved prime-power cancellation and
coordinate bound then force the opposite block to vanish. The literal linear
coordinate equations give the existing four-plane predicate.

The two cut-specific helpers retain their sharper distinct prime exclusions.
The joint actual-shell endpoint carries both. No sign permutation or assumed
preservation of octB is used. Excluding 2 and 3 is the scope of this proof;
it does not assert the existence of exceptional-prime counterexamples.

## Validation and boundary

PMMCoordinates, PMMLattice and PMMCoprime are the three owned modules.
The checker rebuilds three V205 and four V206 supplier modules, these three
modules and Audit: eleven targets. It verifies 251 baseline identities and
22 immutable input pins. Complete defining-module auditing includes generated
and private declarations, independent of namespace prefixes.

The known planes and the rational partner geometry are historical; the new
selected result is the original-coefficient p-local coprime restriction for
the specified (+,-,-) sign. The cm and lattice certificates are exact external
discovery; the complete real partner classification remains paper work. No
external certificate is a Lean premise. The opposite-cut lifted CM matrix has
rank 11 (12 when the norm row is added); the real exclusion proof instead uses
the exact norm-sign identity and positivity.

This endpoint supplies necessary coordinate support only. It supplies no
identity-profile corollary, (-,-,+) or all-positive classification, result at
the excluded primes, treatment of imprimitive couplings, complete weighted
signed estimate, or RH implication. Preserve actual height and V200 transfer;
the independent signed bound and exact growing-height RH implication remain
separate obligations.
