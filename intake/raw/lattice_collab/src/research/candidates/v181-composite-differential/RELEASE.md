# Accepted V181 actual composite cross-gradient and differential

**Lean verified with independent intended-object review.** For the actual
orthonormal input Q and normalized composite P, the oriented polynomial
cross-gradient is C_r=P*partial_r Q-Q*partial_r P. Its coordinates are
homogeneous of degree fifteen and have degree at most fifteen, including
zero polynomials, for arbitrary real b,i,j.

The evaluated covector is exactly P(v)dQ(v)-Q(v)dP(v), and equals the
inner-product functional of the evaluated orthonormal vector. The actual
Euclidean function v -> physicalCompositePhase b i j (unweigh v) has Frechet
derivative C/(8*P*Q) wherever both evaluated profiles are explicitly nonzero.
The function's restriction to every actual positive-shell sphere phase is
exact, with physical k/12, both inverse norm factors and literal factor order.
The total-log identity includes zeros; the derivative assertion is restricted
to its stated nonzero locus. This is not a tangent derivative on the sphere.

[Source](CompositeDifferential.lean), [independent review](review/REVIEW.md),
[validation](review/VALIDATION.json), [complete axiom audit](evidence/Audit.log).
Fresh author/reviewer builds of original V177, V179, V180, CompositeDifferential
and Audit match in all five objects/logs. All 251 upstream identities were
checked. All 28 module-owned constants (14 public, 14 generated, no private
source helper) use only permitted standard axioms at default limits. No
empirical premise occurs.

Frozen TASK/REPORT retain their pre-review stage. This acceptance and current
STATE register the result. Zero-set measure, composite rigidity, coefficient
separation, quantitative height control and all three RH obligations remain
open. The differential identity supplies no missing estimate.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v181-composite-differential/check.py --output .build/v181-native
```

The checker freshly compiles V177, V179 and V180 from preserved source paths.
A focused commit and verified normal remote push precede any successor proof.
Resolve the actual commit SHA from Git history after success.
