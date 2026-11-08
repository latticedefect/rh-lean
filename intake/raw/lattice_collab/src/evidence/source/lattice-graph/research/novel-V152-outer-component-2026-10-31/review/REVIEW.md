# Independent V152 review

**PASS at the stated Lean scope.** Reviewer: `/root/v152_review`, a fresh
nonauthor assigned only the review directory. No mathematical source was edited.

The candidate SHA256 is
`fb842b70150a327baaea21600036f94b28027eeb6f2f6d25f0d5fc74c8267788`;
the author freeze is
`a1b9dc6f32cb16a55b4390de541884a6b9fe0520c9546c3d76389c1219e93796`.
All reviewed inputs and review artifacts are frozen in
[REVIEW_VALIDATION.json](REVIEW_VALIDATION.json). Recheck without writing or
rebuilding using `python3 review/verify_review.py` from the V152 directory.

The original eight PB coordinates, octavian `star`, separate field `fieldMul`,
and physical form diag(1,2,3,6,1,2,3,6) are retained. The literal outer map is
`outer(b,v)=star b (star e4 (star (octConj b) v))`. The normalized admission
operator is V151's `−q(b)⁻¹ fieldMul(a,galoisMap(e,d,k,outer(b,v)))`;
`true,true,true` is exactly the identity Galois label. `ScalarSymmetric` is the
weighted bilinear identity for every pair of input vectors, with one scalar.
`FieldUnit` is the full eight-coordinate equation
`fieldMul a (fieldConj a)=![1,0,0,0,0,0,0,0]`.

`ExtraSix.scalarAnti6_iff_outer_locus` (line172) quantifies every eight-coordinate
outer b over every characteristic-zero field, including b=0. It proves that
`M_e6 outer+outer M_e6` is scalar iff b4=0 or b1=b3=b5=b6=b7=0. Necessity uses
actual basis entries, including the diagonal difference forcing b4*b6=0;
sufficiency proves all eight output coordinates for every input. The exact
scalar in `anti6_of_support` is −12(b0*b2+b4*b6). No balanced premise or sampled
rank argument enters this proof.

`OuterKernel.raw_identity_kernel_necessity` (line200) starts with an arbitrary
full eight-coordinate multiplier a. Under b4=0 and nonzero b0,b2,radialImbalance
and transverseSum, scalar symmetry forces a4,a5,a7=0, then a3,a2=0, then a1=0.
The six identities in `identity_constraint_certificate` are proved directly
from the actual multiplication tables. Nondegeneracy is explicit; no individual
transverse coordinate is divided out. The converse uses the universal detector
and the proved weighted adjoints, retaining the sign and order of the operator.

`actual_identity_scalar_iff` (line297) transfers both directions through
normalization using the additional explicit q(b)≠0 premise.
`actual_identity_fieldUnit_iff` (line309) combines this unrestricted multiplier
classification with the full field-product equation, obtaining exactly
`a=x e0+y e6` and `x²+3y²=1`. `actual_identity_symmetric_formula` (line285)
proves the scalar `12*y*b0*b2/q(b)` for all inputs. These characteristic-zero
field statements specialize to Q and R. They have no factor-existence premise
or conclusion. The rational witness b=(1,1,1,0,0,0,0,0), a=(e0+e6)/2 has q=6,
satisfies the complete generic hypotheses, is outside V134.Balanced, and has
symmetric scalar1 by `OuterWitness.witness_admission` and
`witness_symmetric_scalar` (lines34 and41).

The independent fresh build ran 2026-10-31T15:08:29Z–15:09:40Z, exit0, with no
Lean warnings or errors. It used pinned offline linux/arm64 image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
Lean4.28.0 commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`, and default limits. Sources and
suppliers were unchanged before and after compilation. The initial sandbox
attempt stopped at Docker socket access before compilation; its evidence is
preserved in `initial-sandbox-attempt/`. The authorized offline build retained
read-only source mounts.

All five fresh objects match the author byte for byte. Independent source
parsing and exhaustive module-origin kernel enumeration match **36 public,
32 private and18 generated constants**, including the delayed transverseSum
simp equation attributed to OuterWitness and seven private scalar-scaling
simp helpers. With20 named upstream suppliers there are **106 distinct
transitive axiom audits (174 raw outputs)**. Only `propext`, `Classical.choice`
and `Quot.sound` occur. No admissions, custom axioms, native shortcuts or raised
limits appear. Inventory/Audit implementation auxiliaries and the worker's
KernelAudit are instrumentation; all86 mathematical-module constants are
covered by the named/module-origin audit.

The exact import closure has three new mathematical modules plus38 preserved
source/object pairs. Thirty-seven pairs match the V151 release; Detection
matches the additional frozen V134 release. The wrapper's complete search
order through dep10 resolves each imported object to its recorded path.
All **7,391 prior research Lean paths and53 Prime paths are unchanged**. The
six new Lean files are the three mathematical modules, Inventory, Audit and
instrumentation-only KernelAudit. There are no unaccounted paths. Original
star, field product and physical norm bodies match the preserved original
Octavians24 source. [check_evidence.py](check_evidence.py) reconstructs the
counts, exact generated names, imports, hashes and object matches.

The frozen REPORT and NEXT_TARGET correctly keep the stronger alpha=0/U=0
boundary equations at exact_external/paper level. The entire hyperplane, b0=0
and b2=0 faces, other seven Galois branches, arbitrary outer classification,
actual equal-norm ordered factor sufficiency, original lattice/shell coverage,
source multiplicities and original weights remain separate. Uniform actual
H−G transfer, independent signed control and the exact growing-height RH
implication remain open. No external calculation supplies a Lean premise.

No jobs or further review work remain. Root owns final release/map integration
and the external task packet; the coordinator owns its canonical checkpoint.
No successor task was launched.
