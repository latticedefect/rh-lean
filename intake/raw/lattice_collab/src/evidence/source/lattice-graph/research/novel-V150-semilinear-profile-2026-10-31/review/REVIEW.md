# Independent V150 review

**PASS at the stated Lean scope.** Reviewer: `/root/v150_review`, a fresh
nonauthor reviewer. No candidate proof or frozen author evidence was edited.
Review completed 31 October 2026. The read-only reproduction command is
`python3 review/verify_review.py` from this release directory.

The exact endpoint is
`DesertOctavian.V150.rational_matrix_profile_representation`
([SemilinearProfile.lean:78](../formalization/SemilinearProfile.lean#L78)).
For any rational 8×8 matrix M, its premises are physical `normSq` preservation
on **every rational vector** and `fieldNormPoly` preservation by its real
coefficient extension on **every real vector**. Its conclusion supplies **one
rational a and three fixed Boolean e,d,k before the universal real input**,
with the complete eight-coordinate equation
`fieldMul a (fieldConj a) = ![1,0,0,0,0,0,0,0]` and
`T y = fieldMul (castQ a) (V146.galoisMap e d k y)` for every real y.
There is no representation, abstract field identification, invertibility or
real-isometry premise hidden in this matrix endpoint.

## Semantic inspection

All 31 authored declarations in the four mathematical modules were inspected
against the exact definitions and substantive suppliers. Their full names,
source lines and kinds are preserved in `formalization/DECLARATIONS.json`;
the reviewed kernel names and transitive axiom sets are in
[REVIEW_VALIDATION.json](REVIEW_VALIDATION.json).

- **FieldEmbedding, 11 declarations:** direct coordinate ring proofs give the
  real and imaginary multiplication/conjugation equations at each actual
  place, together with identity and rational-cast bridges.
  `rational_place_injective` applies V149's rational independence of
  `1, sqrt(2), sqrt(3), sqrt(2)*sqrt(3)` separately to both four-coordinate
  blocks. Its arguments are rational vectors. It does not claim injectivity
  of one complex place on real eight-space. `fieldUnit_of_place_norm` applies
  that rational injectivity to the entire product and identity; the result
  is the complete field-unit equation, not just physical norm one or one
  unlifted scalar equality.
- **FieldGalois, 5 declarations:** the actual diagonal signs are
  `(1,e,d,e*d,k,k*e,k*d,k*e*d)` with Bool true meaning +1. The place and cast
  equations use these literal coordinates. Continuity is proved separately
  for the fixed multiplier/Galois map on every real input.
- **PlaneOrientation, 10 declarations:** the real and imaginary unit axes
  are the original PB basis vectors at indices 0 and 4. Subtracting their
  appropriate multiples places an arbitrary input in the source place
  kernel; equality of nonnegative moduli forces both target components to
  vanish there. Testing the axes and their sum produces two orthonormal
  columns. Their determinant has square one, yielding one global k and a
  single rotation/reflection formula before quantifying over y.
- **SemilinearProfile, 5 declarations:** rationality extracts a from T(1).
  The unit theorem gives its full field-unit equation. The fixed orientation
  and actual multiplication/Galois evaluations identify the outputs first
  on rational vectors using rational place injectivity. Equality extends to
  all real vectors using V149's proved density of `castQ`, finite-dimensional
  linear-map continuity and the independently proved field/Galois continuity.
  V149's actual modulus-match theorem derives e,d from the physical-isometry
  and full-profile premises. Its rational-matrix cast and density theorems
  derive rationality and real isometry from M and rational q-preservation.

The imported definitions retain the physical diagonal
`(1,2,3,6,1,2,3,6)`, the explicit degree-eight `fieldNormPoly`, the literal
commutative field multiplication, and field conjugation that negates only
coordinates 4–7. Field and octavian multiplication are distinct. The three
binary signs here are not signed source-history multiplicities. In particular
k is a separate imaginary-block orientation label, not the linked cm6 sign
e*d. The theorem is a representation implication at this exact symmetry
scope; no stronger converse is needed or claimed by this review.

## Reproducible build and kernel audit

The candidate manifest SHA-256 is
`46c4f6a5784ac40d5033fa357a6da8a1e14c58f886e54fc1e2f4a5dd63ed34c1`;
the author freeze SHA-256 is
`9d0a1472400e052b63e50c6d441ee00af37dcdb07d9c5935a44cf29e82395400`.
All candidate and imported source/object hashes were checked before and after
the fresh build and are unchanged.

The independent build used the frozen `release-check.sh`, network disabled,
linux/arm64 image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
Lean 4.28.0 commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, and mathlib
commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All proof limits remain
default. The clean build ran from 14:11:25 to 14:12:35 UTC with exit code 0.
Its six objects, including Inventory and Audit, are individually byte-identical
to the author build. Exact commands, paths, log and object hashes are retained.
An initial Docker socket sandbox denial is retained under `attempt-sandbox`;
it preceded compilation. The authorized offline rerun is the successful build.

The environment inventory enumerates constants by kernel source module, not
only by namespace. It contains **38 constants: 31 authored public, zero private,
and seven generated**. The generated names are `castQ.eq_1`,
`V146.galoisMap.eq_1`, `V146.galoisSign.eq_1`,
`V149.physicalIsometryEquiv.congr_simp`, `V150.fieldOneQ.eq_1`,
`V150.imagAxis.eq_1`, and `V150.realAxis.eq_1`, all under `DesertOctavian`.
Thus four generated supplier helpers outside V150's namespace are covered.
The separate named audit covers all 31 author declarations and 21 original
object/arithmetic/geometry suppliers: **59 distinct names, 90 raw audit
outputs**. Author and fresh audit mappings agree exactly. Every transitive
axiom set is contained in `{propext, Classical.choice, Quot.sound}`.

Inspection and comment-aware source checks found no admissions, custom
unproved axioms, native shortcuts, unsafe definitions, raised proof limits or
disabled linters in the candidate mathematical sources. Inventory/Audit
implementation auxiliaries and the two worker audit modules are explicitly
instrumentation; no mathematical declaration is concealed in that exclusion.

## Dependency and preservation evidence

All **30 imported source/object pairs** directly match preserved V148/V149
release hashes. The exact non-Mathlib import closure is recomputed from the
sources, and the first resolved object in the frozen wrapper's `LEAN_PATH`
matches its intended source-pinned object for each of the 34 mathematical
modules (four current and 30 preserved). No unused supplier or unaccounted
local dependency remains. The 21 named suppliers were inspected at their
actual definitions and hypotheses; intact prior validation was reused rather
than repeating the historical proof builds.

The original `star`, `fieldMul` and `normSq` bodies remain literal matches to
the preserved original integer table and its legacy snapshot. Prior provenance
records are hash-checked. All **7,377 prior research Lean paths and 53 separate
Prime paths** remain unchanged. Exactly **eight new Lean paths** are accounted:
four mathematical sources, two combined audit sources, and two worker audit
sources. There are no other additions. The reviewed `REPORT.md`,
`NEXT_TARGET.md`, `verify.py`, candidate, author freeze, imported evidence,
review scripts and all review artifacts are frozen in the validation record.

This closes only the stated semilinear representation obligation. Actual
collision specialization, arbitrary outer coverage, original lattice or
prescribed-shell intersections, source multiplicities, original arithmetic
weights, uniform transfer, the signed one-height bound and the exact
growing-height RH implication remain open. No successor was started. No
review jobs or unresolved review corrections remain; root owns release and
canonical integration.
