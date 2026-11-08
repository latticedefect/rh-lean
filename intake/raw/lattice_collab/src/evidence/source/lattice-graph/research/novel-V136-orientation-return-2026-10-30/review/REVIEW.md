# V136 independent proof review

Reviewer: `/root/v136_reviewer`, not an author of either mathematical source.
2026-10-30. **PASS at the stated Lean scope.** Separate paper/exact-external
review also passes. There are no unresolved mathematical or validation findings.

The reviewed mathematical source hashes are:

| Source | SHA256 |
| --- | --- |
| `formalization/FullReturn.lean` | `565c097ba1553865c92b3b82082a0cbfe002dda86b2da139fe6f5cc9c8516f03` |
| `formalization/Orientation.lean` | `66e4814e2a620d15a8ee6f36dc444ef23b20e69f3de16cfab12b6a893c8fdfce` |
| `formalization/AUTHOR_FREEZE.json` | `f2436b733b3a0bbc5ee5107fd2453de0d71b49a2a397b563daaf3061ac596b8a` |

## Intended objects and exact Lean scope

`FullReturn` uses `V135.InOriginalLattice`, meaning existence of an integer
coefficient vector in the original `Generations.octB` lattice, followed by
`physicalVec` at scale 1/12. The actual real quaternion coordinates are
`(s,A/2,0,0,t,B-A/2,0,0)` for integer `s,t,A,B`. Thus both half-integral
coordinates and their shared parity are retained; no replacement coordinate
lattice is used. The reviewed V135 lattice iff gives exactly the four scalar
integrality tests `s,t,2u,u+w`. `inFactor` and `outFactor` are the literal,
ordered factors from V135, not newly defined abstract return points.

`full_pair_lattice_iff` quantifies over every integer `s,t,A,B,P,Q,D` with
`D≠0` and every real parameter pair `l,k`. It proves simultaneous input/output
membership iff both `(l/D)G` and `(k/D)G` are integers, where
`G=gcd(Ds,Dt,K,H)`, `K=(P+Q)A−2QB`, `H=QA+(P−Q)B`. It needs no balance,
circle, primitive-direction or primitive-circle premise. The Bézout proof
includes `G=0` and retains both real parameters. `full_pair_mesh_iff` uses
`G≠0` to obtain `l=(D/G)m,k=(D/G)n` for two independent integers. Negative D
is allowed in this arithmetic statement; its signed mesh defines the same
integer parameter set.

Under `2(s²+t²)=A²+(2B−A)²`, `balanced_content_zero_iff` proves `G=0` exactly
for the all-zero outer coordinates, without a circle premise. The actual
nonzero quaternion hypothesis in `balanced_content_ne_zero` therefore
supplies the mesh's nonzero-content condition, rather than assuming the
wanted arithmetic conclusion. These statements include individual zero
coordinates. `full_mesh_norm` additionally assumes `P²+Q²=D²` and gives the
physical norm

    (s²+t²)(D/G)²(m²+n²).

This is `normSq` with metric `(1,2,3,6,1,2,3,6)`, not field-norm J. The norm
identity itself does not require `G≠0`: Lean's zero-division convention makes
its all-zero instance valid, but it does not assign that instance a positive
mesh or minimum. The nonzero balanced application uses the proved content
supplier. V135's unchanged actual normalized operator, equal output norm,
represented-plane exhaustiveness and direct full-profile theorem are reused
under their explicit nonzero, balance and unit-circle hypotheses. This does
not prove a converse from arbitrary profile equality or cover other outer
components.

`Orientation` defines the actual integer-basis rotated content
`c±=gcd(K±,H±)`, original content `g=gcd(A,B)`, and
`N0=A²−2AB+2B²`. With only the primitive-circle assumptions
`P²+Q²=D²` and `gcd(P,Q)=1`, its `conjugate_content_gcd` and
`conjugate_content_product` prove, for every integer A,B,

    gcd(c+,c−)=g,      c+ c−=gcd(D²g²,N0).

Neither positivity of D, balance, primitive A,B nor a nonzero coordinate is
assumed. The proofs explicitly separate `g=0`, use primitive-direction
Bézout/adjugate arguments, then restore all common factors. This is a
universal arithmetic conservation law, not a table or average. The primitive
helper theorems are correctly scoped; their coprimality premises are supplied
before use in the unconditional scaled endpoints.

The generic `orientation_threshold` keeps `IsCoprime m Q` and the saturation
term `m | D²B`. `returnContent_threshold` also retains both `m | Ds` and
`m | Dt`. Finally `returnContent_denominator_power` quantifies over every
natural `p,e` with `(p:Z)|D`, under primitive-circle hypotheses, and proves

    p^e | G iff (p^e | Ds and p^e | Dt)
                  and (p^e | H and p^e | D²B).

It is stronger in its base quantifier than a prime-only theorem; it covers
every natural divisor and every exponent, including zero. No threshold above
the denominator square is silently truncated. No equality of `c±` and `G±`
is inferred. These named gcd/product/divisibility endpoints and the mesh/norm
identity are the new Lean scope. Explicit valuations, isotropic-line branch
selection, positive minimum and reduced ratio bounds remain separate paper
formulations.

## Independent paper and finite review

The universal arguments in `discovery/DISCOVERY.md` pass at paper scope.
The determinant-D² adjugate yields `c±|D²` in primitive directions and the
one-row gcd expression. The matrix sum `T++T−=2P I`, with primitive-circle
coprimality, makes the two primitive contents coprime. The identity
`H+H−=D²B²−Q²N0` gives their product. Scaling restores `g`, and the zero
case is handled without division. These are also the arguments formalized
in the named Lean gcd/product endpoints above.

For an odd denominator prime p, changing `(A,B)` to `(A,C=2B−A)` preserves
local content. Dividing by exactly the p-content makes at least one coordinate
a unit. The adjugate caps additional output content at `2v_p(D)`; the unit
coefficients identify each surviving branch with the stated congruence. The
gcd/product law supplies the exact min/max valuations and prevents both
orientations gaining content at once. Higher powers, zero K/H, and zero
individual A,C,s,t are included. The original full return exponent still has
the independent cap `v_p(D)+min(v_p(s),v_p(t))`. At primes outside D the
adjugate is invertible; in particular p=2 requires `gcd(A,B)`, not `gcd(A,C)`.
Primitive-circle endpoints have D=1 and no denominator prime. Nonzero balance
ensures all valuations of the joint contents/norm are finite.

The full mesh plus positive `N0=s²+t²` gives the paper minimum
`N0(D/G±)²`: a nonzero represented pair has a nonzero integer parameter pair,
so `m²+n²≥1`, with equality attained. The proof does not infer minimality from
a witness. The equality `gcd(G+,G−)=gcd(Ds,Dt,g)` is valid, and the prime-local
content difference remains at most `2v_p(D)` after the common Ds,Dt cap.
Therefore each reduced mesh-ratio numerator/denominator divides D² and each
reduced minimum-ratio numerator/denominator divides D⁴. These valuation,
selection, minimum and ratio statements have no dedicated new Lean endpoints
and are not promoted by this review to Lean claims.

`paper_check.py` independently parses the immutable original `octB`, `starZ`
and `fieldZ` tables, inverts the exact physical basis and reconstructs the
literal 8x8 ordered maps with rational arithmetic. It checks 15 fixed cases,
28 nonzero returned input/output pairs, one all-zero outer, four symbolic
matrix identities and 50 denominator-power threshold comparisons. Both circle
orientations, all four circle endpoints, nonprimitive and 2-adic examples,
active Ds,Dt cap, saturation and different winning signs at different primes
are retained. The composite-denominator pair has attained norms 625 and
28561. The author's certificate also replays byte-for-byte through `--check`;
all 14 recorded source hashes match. This is exact external witness evidence,
not a shell/parameter scan or a universal proof. `paper_check.json` records the
finite scope and all inspected discovery hashes.

## Build, axioms, provenance and findings

The fresh offline build completed with exit 0 and no warnings/errors at default
proof limits. It used Lean 4.28.0, mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`, Linux/arm64 image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
network disabled, frozen source/dependency mounts read-only and output only in
`review/build-fresh.qda3uwcv`. `build-result.json` records the exact command,
environment and times; `source-at-build-start.json` and
`source-at-build-end.json` capture 64 identical input hashes. The run was
2026-10-31 00:55:24–00:57:56 UTC (2026-10-30 locally).

`verify_review.py --check-build` passes. Source extraction independently agrees
with all 32 public declarations and no private declarations. The actual Lean
environment inventory accounts for all 55 mathematical constants, including
23 generated declarations. Complete named transitive coverage has 84 distinct
declarations: 32 public, 23 generated and 29 explicit upstream suppliers;
116 audit lines include the deliberate public overlap. Every audited axiom is
one of `propext`, `Classical.choice`, `Quot.sound`. There are no admissions,
custom axioms, native shortcuts, raised limits, missing audits or extra audits.
All four fresh FullReturn/Orientation/Inventory/Audit object hashes equal the
corresponding frozen author objects. Instrumentation-module implementation
auxiliaries are explicitly excluded from the mathematical endpoint inventory.
`REVIEW_VALIDATION.json` captures the exact declaration names, axiom lists,
objects, dependency closure and all review artifact hashes. The default
`python3 review/verify_review.py` rechecks this evidence without writing.
The unchanged 17 V115/V133/V134/V135 source/object pairs match the independently
validated V135 release directly; no historical rebuild is needed. Local imports
are closed over this manifest and the pinned mathlib image.

One pre-freeze metadata issue was found: the declaration manifest's top-level
namespace still said V135. Root corrected the generator and manifest to V136
before communicating the final freeze above. Mathematical source hashes did
not change. The earlier standalone bridge artifacts describe an earlier build
stage; this review uses the frozen combined author build and runner. The first
review build attempt was blocked by the sandbox's Docker socket access and is
preserved as `sandbox-attempt-*`; the approved offline retry is the machine
validation run. Neither event is a mathematical failure.

The result advances actual arithmetic return within the balanced represented
component. It neither cancels nor identifies the external positive/negative
history labels with circle conjugation. It supplies no complete signed-source
calibration, continuation law for all histories, shell count bound, original
Mangoldt/prime-power/taper sum estimate, uniform actual-height H−G transfer or
exact RH implication. The actual-height connection remains preserved in its
existing sources; all three RH obligations remain open.
