# Independent V154 semantic review

Reviewer `/root/v154_review` did not author the candidate and changed only this
review directory. Exact candidate sources, substantive suppliers, frozen author
records, discovery code and outputs were inspected. No candidate repair was
needed. This records a PASS at the scopes below, separately from the machine
checks in `REVIEW_VALIDATION.json`.

## Actual objects and quantifiers

`V134.outer b v` is literally `star b (star h (star (octConj b) v))`, with
h=e4. `V151.admissionOperator b a e d k v` is
`-normSq(b)⁻¹ • fieldMul a (galoisMap e d k (outer b v))`. All three Boolean
labels are true here, hence the Galois map is identity. This preserves the
negative sign, factor order and parentheses. Field multiplication and octavian
multiplication are distinct operations. Field conjugation fixes coordinates
0..3; octavian conjugation fixes only coordinate 0.

The original physical bilinear form is D=diag(1,2,3,6,1,2,3,6).
The literal `star`, `fieldMul` and `normSq` bodies match the preserved original
`starZ`, `fieldZ`, `normZ` bodies; the original source snapshot also matches the
legacy source byte for byte. `rawIdentitySym_inner` supplies the actual weighted
adjoint bridge, and `raw_constraints_of_scalar` derives coefficient constraints
from the universal bilinear `ScalarSymmetric` proposition. No matrix-model or
representation identification is left as a premise.

The main endpoints `actual_zero_scalar_iff` and `actual_zero_fieldUnit_iff`
quantify arbitrary b,a : Fin 8 → K over every characteristic-zero field, under
b2=b4=0, b0≠0 and normSq(b)≠0. There is no prescribed multiplier support,
balance, ordering, positivity, nonzero alpha, or remaining-coordinate premise.
ScalarSymmetric itself quantifies every pair v,z, not sampled inputs. The result
therefore includes rational and real vectors, while not asserting the original
integer lattice or prescribed-shell realization.

## Proof and hypothesis boundaries

| Endpoint | Exact scope and reviewed mechanism |
| --- | --- |
| `raw_zero_trace` | Every commutative ring; b2=b4=0; arbitrary a. Four opposite diagonal identities give zero trace before a kernel condition. No b0 or q premise. |
| `raw_zero_sym`, `raw_zero_symmetric_formula` | Every commutative ring; b2=b4=0 and twelve `ZeroPaired` equations. Eight direct original-table polynomial row identities prove full vector and bilinear zero. |
| `raw_zero_scalar_iff` | Characteristic-zero field; b2=b4=0,b0≠0; no q premise. Twelve coefficient extractions cancel only fixed nonzero integers and b0. |
| `determinant_norm_identity` | Every commutative ring; b2=b4=0. Direct `ring` proof using actual q and alpha: q²=R+8b0²P+12b0²Q. |
| `paired_iff_products` | Characteristic-zero field; b2=b4=0,q≠0; no b0 premise. Twenty-four literal polynomial certificates cancel q². Several individual certificates require only Field; all symbolic denominators are numeric. |
| `products_paired` | Every commutative ring with no outer restriction. Each paired equation is an explicit combination of the product equations. |
| `paired_cross`, `products_cross` | Every field; b2=b4=0,q≠0; no b0 or CharZero premise. Twelve explicit q² certificates exclude every cross-group product. |
| `actual_identity_scalar_iff_raw` | Every field and q≠0. Preserved actual-operator identity plus nonzero scalar rescaling. |
| `actual_zero_symmetric_formula` | Characteristic-zero field; b2=b4=0,q≠0 and `ZeroProducts`. Every v,z gives exactly zero; no b0 premise is needed in this sufficiency direction. |

`ZeroProducts` contains exactly 24 products: coordinates {1,7} times
{b1,b3,b5,b6}; {2,4} times {alpha,b3,b6,b7}; {3,5} times
{alpha,b1,b5,b7}. Coordinates a0,a6 remain free. All 12 products between
these three optional pairs are proved zero. Nothing divides by an individual
remaining outer coordinate or assumes positive sums of squares. Thus all
remaining zero intersections are retained, including over unordered fields.
The raw coupled statement cannot be extended to b0=0 by dropping its premise.
The normalized iff cannot be extended to q=0 using totalized field inversion.

## Full unit, witnesses and separate paper claims

`fieldUnit_iff_modulus` merely packages the preserved full eight-coordinate
field-product theorem; it is not the new discovery. The substantive new
`zero_cross_moduli` reduction uses all twelve proved cross exclusions.
Consequently `zero_fieldUnit_iff` proves full FieldUnit, on the complete kernel,
is exactly q(a)=1 and

    a0*a1+3*a6*a7=0,
    a0*a2+a4*a6=0,
    a0*a3+a5*a6=0.

This is not physical norm one alone. `actual_zero_fieldUnit_iff` combines both
necessary and sufficient directions without assuming the desired kernel.

The two rational witnesses prove geometry (q=18,alpha=0 and q=7,alpha=−5),
all product constraints, actual scalar-adjoint admission, full FieldUnit and
failure to lie in span{e0,e6}. Their a5=2/3 or a7=2/7 supplies the last fact.
Their exact weighted-isometry matrices are checked by the external replay;
V154 has no separately named Lean theorem for those matrix checks or their
outside-balanced predicates. Neither point evidence supplies completeness;
the universal iff does.

The discovery report's four-sector support table and mutual disjointness are
paper consequences of the product iff, not a separately formalized V154
sector-classification endpoint. Its 143 checks/563 polynomial entries replay
byte-identically and retain `exact_external` status. V144's balanced t=0
{0,1,5} outer overlap gives the {0,2,4,6} multiplier sector after matching
parameter order; it remains prior Lean, not a new discovery. The V144 hU
premise follows from s²=2(u²+w²),s≠0 in characteristic zero.

The known b0=b4=0 face, full b4=0 hyperplane integration, b4≠0 components and
other seven Galois branches remain separate. No factor sufficiency, physical
lattice/shell coverage, source multiplicity or original-weight theorem follows.
External history signs, order and parentheses are not removed by coordinate
cross-group exclusion. Uniform actual-height transfer, independent signed
control and exact moving-height RH implication all remain open.
