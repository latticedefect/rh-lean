# Accepted V182 actual composite cross-gradient rigidity

**Lean verified with independent intended-object review.** For every positive
actual outer and return shell and every actual outer index and ordered return
pair, these three conditions are equivalent:

- The orthonormal composite polynomial P equals the input polynomial Q.
- Every oriented cross-gradient coordinate P*partial_r Q-Q*partial_r P is
  identically zero as a polynomial.
- The independently defined V158 whole-sphere profile predicate holds.

Consequently, failure of whole-sphere agreement gives at least one nonzero
cross-gradient coordinate polynomial. Physical k/12, both normalization
factors and the literal return-after-outer order are retained. The proof
uses generic polynomial cross-values and exact sphere homeomorphisms: both
actual profiles have maximum one, forcing the proportionality factor to one.
The existing PB/sphere extension handles zero inputs. No division by evaluated
profiles or deletion of zero strata is needed.

[Source](CompositeRigidity.lean), [independent review](review/REVIEW.md),
[validation](review/VALIDATION.json), [complete axiom audit](evidence/Audit.log).
Fresh author/reviewer builds of original V177, V179, V180, V181, CompositeRigidity
and Audit match in all six objects/logs. All 251 upstream identities were
checked. All four module-owned constants (three public, one generated) use
only permitted standard axioms at default limits. No empirical premise occurs.

The actual positive-shell hypotheses are essential; the theorem makes no
arbitrary-real-parameter rigidity claim. A nonzero polynomial need not be
nonzero at every point. No almost-everywhere assertion, coefficient lower
bound, separation estimate, height control or RH conclusion follows here.
Frozen TASK/REPORT preserve the pre-review stage; RELEASE and current STATE
register acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v182-composite-rigidity/check.py --output .build/v182-native
```

The checker freshly compiles prior dependencies from their original source
paths and enforces their immutable pins. The mutable next-task document's
recorded hash is historical input evidence. A focused commit and verified
normal remote push precede another proof unit. Resolve the actual SHA from
Git history after success.
