# V133 — multiplication defect and factorization directions

**Status: universal actual multiplication law proved in Lean; independent PASS.**
No RH obligation is closed. Discovery contains a separate paper collision law;
its norm-preserver bridge and exceptional-locus analysis are not Lean theorems.

For the original weighted norm q and actual octavian product, put

    T(v)=a star (bar(b) star v),
    Delta(v)=T(c star v)-(T(c)) star v.

The proved universal identity, in the original weighted metric, is

    sum_k q(Delta(e_k))/w_k = 16 det Gram_q(a,b,c),
    w=(1,2,3,6,1,2,3,6).

It measures the failure of the literal triple composition to be a single left
multiplication. The determinant is squared volume in the actual metric.
If a,b are independent, the zero-defect inputs c are exactly their plane.
Dependent a,b give a scalar T and admit every c. These are statements about
all real inputs, hence include all actual lattice factors and all shells;
there is no fitted exponent or enumeration premise.

The proof route uses norm composition, actual operator polarization and a
four-factor trace identity. Exact symbolic checks guided discovery but do not
supply any Lean premise. See [argument](structural/ARGUMENT.md) and
[discovery](discovery/DISCOVERY.md).

The paper application restricts twisted profile collisions to two rational
planes outside a proper algebraic exceptional set of outer factors. That
exceptional set contains identity-profile factors admitting every direction;
it must be classified and retained. Passing from whole-profile equality to
the semilinear field-norm stabilizer still needs formalization. No counting
bound, original-weight signed estimate, uniform actual-height transfer or
RH implication follows merely from the identity.

Lean proves the integral form `defectEnergy = 96 * gram3`, where
`defectEnergy = sum_k (6/w_k) q(Delta(e_k))`. This identity holds over every
commutative ring. The geometric kernel classification holds for every real
input, including a separate complete treatment of `gram2(a,b)=0`. The
denominator-free residual law also gives the exact size of the defect away
from the plane; this is more than a zero/nonzero test.

| Verified endpoint (`DesertOctavian.V133`) | Source |
| --- | --- |
| `trace_four_pair` | [Defect.lean](formalization/Defect.lean) |
| `defectEnergy_eq_gram3` | [DefectEnergy.lean](formalization/DefectEnergy.lean) |
| `factorization_iff_gram3`, `factorization_iff_plane` | [DefectKernel.lean](formalization/DefectKernel.lean) |
| `gram2_nonneg`, `factorization_of_gram2_zero`, `defectEnergy_projection_residual` | [DefectKernel.lean](formalization/DefectKernel.lean) |

The author and independent fresh Lean 4.28 builds passed at default limits;
all five compiled objects match. All 157 named transitive audits (52 public,
87 private,18 upstream) use only `propext`, `Classical.choice`, `Quot.sound`.
See [independent review](review/REVIEW.md), [release validation](VALIDATION.json)
and [exact next target](NEXT_TARGET.md). All 7,245 prior research Lean sources
and 53 separately tracked Prime language sources/build snapshots are unchanged.
No prior validated release was modified.
