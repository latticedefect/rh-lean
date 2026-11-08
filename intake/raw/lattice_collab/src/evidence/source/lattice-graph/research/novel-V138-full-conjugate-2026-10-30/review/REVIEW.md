# Independent V138 review

Reviewer: `/root/v138_review`, a fresh nonauthor. **PASS at the stated Lean scope.**
Separate paper/exact_external review also passes at its stated scope. This
review did not edit or repair author proofs. The sole coordinator is
`/root/v138_coordinator`. No findings require correction.

## Intended-object and quantifier review

The preserved `star`, `fieldMul`, `fieldConj`, `octConj`, `normSq` and
`fieldNormPoly` are the project's actual PB-coordinate objects. The metric is
`diag(1,2,3,6,1,2,3,6)`. The two conjugations remain distinct: `c_K` negates
coordinates 4–7, while octavian conjugation negates 1–7. `InOriginalLattice`
is an existential original integer coefficient vector mapped through `octB`
and `physicalVec`, with scale `1/12`; it is not coordinatewise integrality.
The original lattice supplier preserves half-integral `u,w` and the common
parity requirement through `2u` and `u+w`.

`NormObstruction` proves exact rational norm matching to balanced `w=0`
vectors iff `U=u²+w²` is a rational square, also for a nonzero rational
similarity scale. The real physical-norm cast is explicitly proved. This is
only a norm obstruction, with no asserted operator conjugacy or lattice
preservation. The norm20 witness is in the actual original lattice.
`NormAdmission` gives both inverse rational constructions between the conic
`3U(2x²+y²)=1` and `U=r²+2z²`, with the necessary `U≠0`. Its U=17 example
correctly distinguishes admission from rational squarehood.

`FullOperator` proves an all-commutative-ring identity including the imbalance
term. On the nonzero balanced real quaternion slice, the specified
`fullMultiplier = x(ue3+we7)+y(-we2+ue6)` produces the actual
`B=M_a c_K A_b⁻¹`, with the inverse sign justified by the preserved
`outer_square` and an explicit composition identity. The full field product
gives `U(6x²+3y²)=1`; this is not replaced by `q(a)=1`.
The represented pair theorem is exhaustive for this specified family,
including its restriction to coordinate boundaries. Its inputs have the
precise nonzero premise, and its ordered output is forced, with norm
`2U(λ²+μ²)`. The real all-input `fieldNormPoly` identity follows from the
literal ordered composition. No profile-to-semilinear converse is assumed.
The complete input plane uses V133's positive-Gram defect theorem and V134's
normalized representation theorem; these unchanged dependencies are preserved.

`FullConjugateReturn` connects conic admission to the actual field product and
states all eight integrality conditions for the two factors using V137's
proved original slice criterion. These are exact membership restrictions,
not an arithmetic mesh/minimum/count result. The nonzero U=17 example has
outer norm68, returned factor norms306, actual original-lattice membership,
and a direct all-real-input profile identity.

`FullKernel` defines the scalar-adjoint condition as
`∃c, ∀v,z, <Tv,z>+<v,Tz>=c<v,z>`, preserving the scalar until the proof forces
it to zero. Its complete actual-table criterion is equivalent to all eight
kernel equations. The raw criterion holds over any characteristic-zero
field on balance, including the zero outer; normalized use additionally
requires `U≠0`. The normalization is exactly `q(b)⁻¹` times the raw operator.
The finite matrix identities are tied to the actual products by Lean
equalities, rather than asserted as an unconnected matrix certificate.

`BoundaryKernel` reconstructs every multiplier in the generic stratum and in
each of `s=0,t≠0` and `t=0,s≠0`, over any field with `U≠0`. The actual
scalar-adjoint classification and boundary unit cross-equation equivalences
retain their characteristic-zero assumption. The formulas divide by U, never by u or w. Thus u=0, w=0, and their
compatible boundary intersections are retained. Balance and nonzero real or
rational b exclude s=t=0/U=0 in normalized use. The complete boundary field
products retain the necessary cross equations `ky+xz=0` and `2kx+yz=0` in
addition to `U(z²+2k²+6x²+3y²)=1`. The final `actual_kernel_strata_iff` assembles all three strata, and `real_actual_kernel_strata_iff` derives nonzero U from the intended balanced nonzero real outer. The endpoints establish existence of the
coordinate reconstruction; uniqueness is not separately promoted.

`KernelAdmission.rational_actual_unit_admission_iff` explicitly quantifies
over arbitrary rational multipliers. Under balance and s≠0,t≠0, it derives
U≠0, applies both directions of the actual kernel criterion and generic
reconstruction, and obtains exactly `∃r,z:ℚ, U=r²+2z²`. It is therefore an
actual generic-kernel admission theorem rather than a statement restricted
only to a constructed family.

## Independent paper and exact external review

`paper_check.py` parses the preserved V115 original table independently and
checks byte equality with the immutable original. It reconstructs the entire
64-by-8 scalar-adjoint coefficient system, checks both constant row maps
against the frozen certificate, and verifies all three full field products.
It checks the actual all-input main and boundary factorization identities,
the generic swap/norm identities modulo the exact balance/unit ideal, the
inverse admission identities, all four rank-one pivot patches, three actual
original-lattice pairs (including both half-integral boundary examples), and
the fixed modulo-five residue obstruction. One read-only author certificate
replay also passed; no parameter or shell scan was performed. Hashes of the
13 specified discovery inputs and four discovery artifacts remain unchanged.
The separate evidence is in `paper_check.json` and `paper-replay.log`.

The boundary paper deduction is sound at its stated scope: the full field
unit cross equation forces the displayed two-by-two matrix determinant to
vanish, while the scalar unit equation excludes the zero matrix. A nonzero
pivot supplies a rational rank-one factorization without a square root.
Disjoint supports give positive Gram determinant for nonzero real factors;
the V133 defect theorem supplies the complete real plane. Rational projection
onto the rational orthogonal factors supplies rational coefficients. Scaling
the rank-one factors changes neither their span nor the operator. This
boundary represented-plane completeness and the rational projection argument
remain paper, separate from the Lean kernel and unit equations.

For norm20, clearing primitive rational denominators in
`30x²+15y²=1` first forces `5|C`. After division, the independently checked
zero residues of `6X²+3Y² mod5` force `5|X,Y`, contradicting primitive
coordinates. This proves rational c_K nonadmission on paper; none of the
norm-match Lean theorems is mislabeled as that stronger result. The final Lean `actual_scalar_operator_zero` and `field_unit_not_scalar_operator` now supply the scalar exclusion directly. The proof first forces a scalar operator's coefficient to zero using the actual inner product, then evaluates at the original outer image of e0 and uses `outer_square` to force the multiplier to zero. The full field-unit equation excludes that zero multiplier. This endpoint does not rely on the paper's isometry argument.

The root REPORT draft was also checked against these exact scopes; no
correction was needed. Its reviewed draft hash and permitted status/evidence
update boundary are recorded in `ROOT_REPORT_SCOPE.json`. The root report is
outside the immutable mathematical proof freeze.

## Machine evidence and remaining scope

The explicitly communicated `AUTHOR_FREEZE.json` SHA256 is
`a324f91a7f0fd7929dd21eefcc14a360e2a47282534fba9c06cfd77e57132bc2`.
`FINAL_SEMANTIC_HASHES.json` reconciles all seven mathematical source hashes
with the inspected source and lint-only cleanup deltas. The exact source,
private/generated declaration, dependency and object hashes are recorded in
`REVIEW_VALIDATION.json`, `source-at-build-start.json` and
`source-at-build-end.json`.

The independent command was `python3 review/run_build.py
a324f91a7f0fd7929dd21eefcc14a360e2a47282534fba9c06cfd77e57132bc2`
from this release directory. It invoked the frozen `release-check.sh` with
`V138_BUILD_DIR` pointing to `review/build-fresh.2u50rvrj`. All nine modules
passed cleanly with no warning or error, default proof limits and Docker
network disabled. The image digest is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
The authoritative in-image toolchain query reports Lean 4.28.0, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, and the installed mathlib git
HEAD `8f9d9cff6bd728b17a24e163c9402775d9e6a365`; see `toolchain.log`.

The complete audit covers 85 public, 60 private and 52 compiler-generated
mathematical declarations plus 31 named upstream suppliers: 228 distinct
named audits, with 373 raw audit outputs across the explicit and environment
audits. Only `Classical.choice`, `Quot.sound` and `propext` occur. There are
no admissions, custom unproved axioms, native shortcuts or raised limits.
The independent declaration/environment inventories and axiom results match
the author exactly. All nine fresh objects match byte-for-byte. All twenty
upstream source/object pairs match preserved V137 independent evidence; the
complete local import closure and actual object lookup order are verified,
with no shadowed dependency. All frozen author, upstream and discovery
inputs were unchanged through the rebuild. `verify_review.py --check-build`
passed, and the same script can regenerate/verify the final review record.
No review process remains live.

No boundary rank-one represented-plane theorem, full rational span-extraction
theorem, general original-lattice arithmetic mesh/count, other Galois branch
classification, full-profile converse or complete weighted-source coverage
is promoted. No signed history is canceled or identified with a Galois sign.
Coordinate t is not analytic height, and physical norm is not the integer
field-norm J. The prior actual-height connection is unchanged. Uniform
H−G transfer, the independent original-weight signed bound, and the exact
moving-height gate-to-RH implication all remain open.
