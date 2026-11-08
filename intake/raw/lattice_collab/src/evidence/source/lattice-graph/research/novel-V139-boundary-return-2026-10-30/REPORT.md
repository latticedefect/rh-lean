# V139: intrinsic arithmetic of the s=0 boundary return

Independently reviewed intended-object Lean proof. The [release validation](VALIDATION.json)
and [review](review/REVIEW.md) record the exact proof scope and evidence.

For every rational actual balanced outer b=(0,u,0,0,t,w,0,0), with
U=u²+w² nonzero and t²=2U, and every rational field-unit multiplier a whose actual
normalized conjugated operator B=M_a c_K A_b⁻¹ is scalar-adjoint, the new
`actual_boundary_return_law` derives primitive axes in the original octB/12
lattice. No primitive labels or factorization are supplied as hypotheses.
The rational domain includes the original half-integral outer coordinates.

The axes and their positive integer physical norms are

    P₀=(A/2)e2+(C−A/2)e4, gcd(A,C)=1, F=A²−AC+C²,
    Q₀=(B/3)e3+(D−2B/3)e6, gcd(B,D)=1, G=2B²−4BD+3D².

A reduced signed ratio N/d, with d>0 and gcd(N,d)=1, N≠0, obeys
Fd²=GN². Every nonzero real pair representing the actual nested operator
and returning to the original lattice has exactly the form

    i=d m P₀+N n Q₀,
    j=d n P₀−N m Q₀,                  m,n integers.

Conversely every such pair with nonzero input represents that operator and
returns to the original lattice. The forced signs and factor order are retained.
Both squared weighted physical norms (the Lean function `normSq`) satisfy the universal identity

    normSq(i)=normSq(j)=lcm(F,G)(m²+n²).

The positive coefficient lcm(F,G) is attained at (m,n)=(1,0), and every nonzero
return has at least that norm. `return_minimum_unique` identifies this minimum
intrinsically from the actual operator and original lattice, independent of
pivot and normalization choices. This is an arithmetic return law, not an
empirical fit or just a list of coordinate integrality conditions.

The proof uses the complete rank-one boundary factorization, the exact actual
operator/represented-plane theorem and rational extraction, all four possible
nonzero pivots, primitive lattice normalization and integer Bezout. The mesh
forces both norm coefficients to be the least common multiple. Nine mathematical
Lean modules and two audit modules form the combined proof. The separate frozen
discovery certificate includes explicit signed/zero-coordinate regressions;
it is exact external evidence and does not replace any universal Lean proof.

The larger full-profile converse, t=0 return, complete weighted source coverage,
index/primitivity/parity refinements, source(2,3) calibration and all three RH
obligations remain outside this release. Coordinate t is not analytic height,
and physical norm is not field-norm J. Existing actual-height, sign, root-ascent
and original-weight suppliers remain preserved. See NEXT_TARGET.md for the
remaining boundary's ordered lattice transport question.

Both pinned offline Lean 4.28.0 builds pass at default limits without warnings,
and all eleven compiled objects match. The complete audit covers 85 public,
11 private and 87 generated declarations plus 27 upstream suppliers: 210 distinct
named audits (310 raw outputs), using only propext, Classical.choice and Quot.sound.
All 23 imported source/object pairs are preserved. The incremental manifest
retains 7,280 prior research Lean paths and 53 Prime paths, accounting for 12 new
Lean paths (eleven release modules and one author-only audit instrument).
No statistics, admissions, custom axioms, native shortcuts or raised limits
are used. The separate discovery replay remains paper/exact-external evidence.
