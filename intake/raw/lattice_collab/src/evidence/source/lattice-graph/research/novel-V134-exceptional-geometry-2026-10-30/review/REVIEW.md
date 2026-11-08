# Independent V134 proof review

**PASS at the stated universal algebraic Lean scope.** Reviewer
`/root/v134_reviewer`, 2026-10-30, authored none of the mathematical sources.
Root authored Detection; the formalizer authored Shared, BalancedPlane and
Collision. The separate rational-slice result retains paper/external scope.

## Exact intended-object statements

All products use the unchanged actual `DesertOctavian.star`, ordinary
`fieldMul`, octavian conjugation, and weighted norm
`q(v)=v0²+2v1²+3v2²+6v3²+v4²+2v5²+3v6²+6v7²`. The original integer tables and
their cast bridges are named upstream audits. Field and octavian products
remain distinct. Put `h=e4`, `H=L_h` and
`O_b(v)=b⋆(h⋆(bar(b)⋆v))`, with this literal parenthesization.

| Endpoint in `DesertOctavian.V134` | Reviewed scope |
| --- | --- |
| `scalarAnti_iff_balanced` | For every nonzero real b, `M_h O_b+O_b M_h` is scalar iff b2=b3=b6=b7=0 and b0²+b4²=2(b1²+b5²). The scalar is necessarily zero, by `anti_zero_of_balanced`. This is the specified h test, not the entire exceptional rank locus. |
| `circle_outer_decomposition` | Over every commutative ring, for b=(s,u,0,0,t,w,0,0), a=x+yh, r=2t−2sh, z=(ux−wy)e1+(uy+wx)e5 and α=s²+t²−2u²−2w², `M_a O_b=L_r L_z+α M_a H`, including all parameter degeneracies. |
| `represented_input_iff_plane`, `represented_pair_iff` | For real balanced nonzero b, x²+y²=1 and i≠0, `L_j L_i/q(i)=T`, where T=M_a O_b/q(b), iff `j=T(bar(i))` and `i∈span_R{bar(r),z}`. The plane is exhaustive for this specified operator. |
| `represented_output_norm` | For every real nonzero b and unit-circle a, the forced output `T(bar(i))` has q equal to q(i). Balance is not needed for this norm statement. |
| `normalized_twist_profile`, `represented_plane_profile` | With A_b=O_b/q(b), `T A_b=-M_a`, and the explicit degree-eight polynomial Q=`fieldNormPoly` satisfies Q(T(A_b v))=Q(v) for every v. Every nonzero i in the represented plane gives this collision through its literal normalized pair. |

The decomposition is proved by all eight coordinate polynomial identities.
Detection uses selected diagonal/off-diagonal identities: scalarity makes the
radial imbalance zero, positivity makes (b0,b4) nonzero, and the resulting
products force the four off-component coordinates to vanish. The zero vector
is outside the stated real equivalence; its balance is not denied.

The representation proof first inverts the nonzero input factor using actual
octavian inverse identities. It applies V133's exact kernel theorem with
`(a,b,c)=(r,bar(z),bar(i))`, then conjugates the plane. The weighted inner
product of r and bar(z) is zero, and balance/nonzero/unit-circle assumptions
give positive Gram2. Thus no degenerate factor or scalar branch is silently
used in the plane argument. The output is forced by evaluating at bar(i).
No lattice membership or prescribed shell occupancy is inferred from real
plane coefficients.

The profile proof uses `O_b²=-q(b)² I` and preservation of the exact four
modulus coordinates by a unit-circle field multiplier. It keeps the minus
sign in `T A_b=-M_a`; evenness of Q then gives the collision. It does not use
or prove the general profile-to-semilinear converse. The intended polynomial
is the actual coordinate field-norm polynomial, without introducing an
abstract cyclotomic-field identification as a hidden premise.

## Frozen machine evidence

The communicated author freeze is
`9a1607ab0e5d4659770e46b7989c2be80f58951476cbe448a4f92c0fa7d6fbc2`.
It controls 24 author files. The independent build hashes those files, the
freeze, all seven reused source/object pairs and the relevant preserved
release/discovery inputs before and after compilation: 53 paths in total.

The independent command is
`python3 review/run_build.py 9a1607ab0e5d4659770e46b7989c2be80f58951476cbe448a4f92c0fa7d6fbc2`
from this V134 directory. It invokes the frozen check.sh with a newly created
output directory, compiling Shared, BalancedPlane, Collision, Detection,
Inventory and Audit. The image is pinned to
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
networking is disabled, all mathematical sources and dependencies are mounted
read-only, and proof limits are unchanged. The initial sandbox Docker-socket
denial occurred before Lean ran and is retained under `sandbox-attempt-*`.

The fresh build exited **0**, with no warnings or errors. All six objects in
`review/build-fresh.2pwteup0` match the frozen author objects byte for byte.
All 53 input hashes are unchanged before and after compilation. The separate
toolchain invocation records Lean 4.28.0, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, and mathlib commit
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

Independent source inventory matches **47 public + 27 private** declarations.
The rebuilt module-based environment enumeration includes another **26
generated** equation, proof and simp declarations, for exactly 100 mathematical
constants. Together with **36 named upstream suppliers**, the exact union is
**136 names**, with no missing or unexpected audit names. The 210 raw audit
outputs include the intentional overlap between source and environment audits.
Every generated name is audited explicitly, and every source declaration's
axiom list agrees between the two methods. Only the implementation auxiliaries
of Audit/Inventory instrumentation are excluded. The three permitted axioms
`propext`, `Classical.choice`, `Quot.sound` are the complete union.

The preliminary author JSON parser dropped `propext`; this was reported and
corrected before freeze. Raw final axiom lists and exact environment names
independently agree with the corrected frozen metadata and author log.
No admissions, unproved custom axioms, native shortcuts or raised proof limits
occur. All seven reused V115/V133 module source/object pairs match the preserved
V133 release and independent review records; unchanged dependencies were not
rebuilt. `REVIEW_VALIDATION.json` records every exact name, axiom list, object,
reviewed input and review-artifact hash. `verify_review.py` reproduces the
input, inventory, axiom, object and dependency checks without modifying them.

## Separate rational three-coordinate result

**PASS at the stated paper/exact-external scope.** `paper_check.py` reconstructs
the actual multiplication and field tables from preserved V115 Lean sources
and checks their equality with the original tables. It imports no author
discovery code. The check verifies all eight complete 64×8 multiplier systems,
every uniform row-combination exclusion, four all-variable representation
identities and their factor kernels, the nonidentity degree-eight polynomial,
real-axis semilinear maps, the modular rational obstruction, and all four
actual-lattice pairs with common norms 200,200,8,72. The frozen discovery
manifest and every referenced input remain hash checked.

The paper's exact rational domain is `b=s e0+u e1+t h`, s²+t²=2u² and u≠0.
Rationality implies s,t≠0, hence r=2tu and z=−2su are nonzero, which is needed
for the uniform exclusion rows. The two additional real unit-conic kernels
have no rational points: reduction modulo three forces the primitive common
denominator triple to be divisible by three. This does not assert real
emptiness. The real axes are explicitly separate and can admit extra scalar
branches. Orthogonality and positive factor norms allow V133's plane theorem;
rational Gram projection gives rational span coefficients. The full-profile
converse remains conditional on the existing V114/V133 paper descent.

No statement removes histories, either external history sign, factor labels,
multiplicities, original arithmetic weights, prime powers, heights or cutoffs.
No complete exceptional classification over the real four-coordinate cone,
count exponent, signed inequality, uniform actual transfer, or RH implication
is established here. Root owns release integration and task-packet updates;
the coordinator owns canonical checkpointing. Later changes to reviewed
mathematical sources require reassessment.

No review jobs or unresolved review work remain at this frozen scope.
