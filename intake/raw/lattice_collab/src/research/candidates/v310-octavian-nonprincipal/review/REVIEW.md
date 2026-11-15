# Independent Lean review: V310 octavian nonprincipal intersections

2026-11-13. Reviewer `/root/v310_independent_lean_review`, Codex session
`01a18975-991e-7943-af13-3845a7477801`. Independent of the Lean author;
no mathematical source, checker, frozen evidence or canonical record edited.

**PASS at the intended endpoint scope. No corrections required.** The frozen
unit proves the actual native (3,401) containment obstruction, every-generator
non-principality in the four specified orientations, the physical right-right
identification, positive-norm image indices, and all four intersection indices,
finiteness and joint-reduction surjectivity. The disclosed changes of proof
route preserve these statements and introduce no unresolved supplier.
This is a structural Lean result; it supplies no signed estimate, no V305
OneSidedProjectedTwoWidthBound and no RH implication or promotion.

## Exact reviewed identity and scope

Candidate: `/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v310-octavian-nonprincipal/`.
All mathematical declarations below are in `DesertOctavian.V305Nonprincipal`.

| Frozen input | SHA256 |
|---|---|
| FREEZE.json | 3124ee8537c895256ab369b3ff432c8099d0ddede4c99ef89f9bbdc45a3ebb7c |
| INPUTS.json | 2097da3e6b33da911ece02614a0295dbff85b2b3303b3113a37fc82c18e3fe4b |
| V305Native.lean | 1daab7236c1a1d9f66388a01d7f043922276d9c88ee3281ddbcc7e69168b6dbe |
| V305Containment.lean | 276fd25e51153bf51ec3c612d965851924d76557c8f876d5bd23d4a379d08325 |
| V305Nonprincipal.lean | fc20f471457f67c30bddf4cdc63fae8357d885966450f043dafd525a3333da45 |
| V305AdditiveIndex.lean | 8f6c259d59fbf48b49fd0d877f0a3e1ceb616ff5d1c51243eba940ecae4003a4 |
| V310Audit.lean | 37d7b5c5c08be68161f10963ac5e85c0fb637127153b36165d33bb6673d91c92 |
| check.py | a532a00b51663350e87c2eea17e3909abd2d70533ec7baf6ea9780b85bb0cc98 |
| V305_NONPRINCIPAL_LEAN_SCOPE_V1.md | 6e5a632b7bd0720cb74587627e1aec5aa2c1bd55b346ebd4015c30a9611a5720 |
| V305_JOINT_PRINCIPALITY_CONTINUATION_V1.md | 4ca6684d58a5ccace0d4e24579c2a1f4a33e405d2dcb0569ae32311f47d4bc6a |
| REVIEW_V305_JOINT_PRINCIPALITY_CONTINUATION_V1.md | 6aff908a05ae9493c71796d519722ac8f9c366e9f83ec03c9ef1c5e26c8c552a |

The original `VecZ = Fin 8 → ℤ`, `latticeProduct`, `latticeN`, `octB`,
`octC`, `octG` and conjugation are retained. `phys a` is literally
`physicalVec (latticeVec a)`, hence the original octB/12 embedding.
`leftMul a v = latticeProduct a v` and `rightMul a v = latticeProduct v a`
are ℤ-linear maps, with `L a` and `R a` their ranges as additive
submodules. No associative octavian ring instance or alternative order is
introduced. The literal e,i,j,b,c,c2,c3 match the scope packet. Norms 3 and
401, conjugation b↦c2 and c↦c3, and coprimality are proved, not assumed.

`no_left_containment` has exactly the type
`∀ x : VecZ, latticeN x = 1203 → ¬ L x ≤ L c`.
The following exclusions quantify every native x, including zero:

| Declaration | Exact exclusion |
|---|---|
| left_left_nonprincipal | L b ⊓ L c ≠ L x |
| right_left_nonprincipal | R b ⊓ L c ≠ L x |
| right_right_nonprincipal | R c2 ⊓ R c3 ≠ R x |
| left_right_nonprincipal | L c2 ⊓ R c3 ≠ R x |

There is no primitivity, finite search, bounded-coordinate, selected-generator,
prime-401 or extra algebraic premise. Opposite output-side exclusions and a
classification of all principal intersections are not claimed.

`physicalRight a = {z | ∃ v : VecZ, star (phys v) (phys a) = z}`.
`physicalRight_eq_image` and `physicalRight_inter_eq_image` identify its
range and intersection with the native objects. The theorem
`physical_right_right_nonprincipal` is exactly
`∀ x : VecZ, physicalRight c2 ∩ physicalRight c3 ≠ physicalRight x`.
These proofs use the actual product bridge and injectivity of phys; there
is no unproved realization or hidden coordinate-to-physical supplier.

For every native a and natural d>0 with latticeN a=d, `card_L` and `card_R`
prove `Nat.card (VecZ ⧸ L a)=d^4` and `Nat.card (VecZ ⧸ R a)=d^4`.
Each of the four displayed rows separately has `*_index = 1203^4`, a
`*_finite : Finite (...)` theorem, and `*_joint_surjective` onto the full
product of its two additive quotients. The generic CRT helper hypotheses
are explicitly discharged by the norm-multiple inclusions and literal norms.

## Semantic review and disclosed proof-route changes

Read all four mathematical modules, the audit, checker, parser, exact scope,
accepted paper/review, and substantive pinned product, norm, embedding and
Gram suppliers. Source locations below are within the candidate.

1. **Native bridges pass.** V305Native.lean:96-190 proves the actual
   triangular-coordinate embedding injective and additive, preserving integer
   scaling and conjugation. Lines 297-393 prove norm composition, integrality,
   nonnegativity, zero iff zero, conjugation reversal, and both sides/orders
   of the inverse identities through the physical map. No arbitrary triple
   reassociation is used. The real-coordinate anti-product, inverse and
   parallelogram identities are proved by coordinates, not paper assumptions.
2. **The direct native probes are sufficient.** V305Containment.lean:16-65
   proves, for every native v with 12*N(v)<401 and its integral containment
   preimage w, that the associator vanishes. The exact difference is
   `phys(w-u*v)`; its integer norm is nonnegative and satisfies
   `401*N(w-u*v) ≤ 12*N(v) < 401`. Lines 123-142 derive the needed w from
   the actual global containment for each v. The literal t1,t2 have proved
   physical images E1,E2 and proved norms 2,3 (V305Native.lean:201-231).
   Thus these are genuine native containment columns with individual integral
   preimages. This resolves the scope packet's warning about substituting
   arbitrary real probes. The eight basis-column norm lemmas and all-basis
   vanishing statement are not certified here; they are unnecessary for the
   unchanged endpoint. The two literal associator formulas force all six
   unwanted physical coordinates to zero, then the actual native rows give
   N(u)=u6²+u4²≠3. No real-kernel/quaternion theorem is imported.
3. **Norm divisibility covers zero as well.** V305Nonprincipal.lean:12-45
   replaces the proposed index step by exact divisibility. A hypothetical
   principal equality yields N(x)=401*p=3*q and
   N(x)*W=3*401², N(x)*W'=9*401 from 401*b and 3*c. Writing N(x)=1203*r,
   Bezout gives r*(134*W'-W)=1; nonnegative N(x) forces r=1.
   This also rules out zero without a missing positive-norm hypothesis.
   Lines 59-87 explicitly preserve all four input/output orientations.
4. **The determinant is the actual multiplication determinant.**
   V305AdditiveIndex.lean:14-120 uses `gramG = Matrix.of octG`, proves its
   polarized dictionary, and then TᵀGT=dG for `LinearMap.toMatrix' T`.
   The original proved det G=±1 yields det(T)²=d⁸. Injectivity is obtained
   from the actual inverse products; Mathlib's `Submodule.natAbs_det_equiv`
   identifies the image index. Separate explicit ML/MR readers and a Side
   datatype are omitted, but no surrogate map or assumed dictionary replaces
   them. General left/right positive-norm index statements remain exact.
5. **CRT and finiteness pass.** Lines 133-170 give the Bezout representative,
   identify the joint map kernel with P⊓Q, and use the actual quotient linear
   equivalence `quotKerEquivOfSurjective`, followed by `Nat.card_congr` and
   `Nat.card_prod`. Lines 179-231 instantiate all four orientations. Their
   nonzero exact cardinalities supply finiteness. The quotient equivalence
   need not be repackaged as another public declaration.

All substantive helper hypotheses are supplied within this Lean unit or its
nine pinned project imports. The paper predecessor is guidance, never a
Lean premise. The omitted eight-column norms, explicit ML/MR formulas,
unused literal i lemma, full generator criterion, minimum-norm search and
Pfaffian/shell refinements are not silently promoted.

## Independent build and exhaustive axiom evidence

Fresh reviewer workspace:
`/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v310-codex-review-20261113/`.
The immutable check.py was inspected before execution. It compiles all nine
pinned project suppliers, four owned modules, and V310Audit in dependency
order, with only this fresh objects directory plus locked package libraries
on LEAN_PATH. No project .olean is reused. There is no network/lake fetch,
proof-limit override or native proof shortcut. Imported project source scans
also found no admission, custom axiom or raised limit.

The checker pins native Lean 4.28.0, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, binary SHA256
`2974847fff2e2621502841f4c2dbac4035b4847d6060a4f2087cbc0d04005e37`,
and locked Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
The independent check also matched the author lake manifest and axiom parser
hashes. Ninety-five frozen member/source/object/log and scope/paper checks
matched before execution; the saved review evidence records 139 checks after
including infrastructure and all fresh triples. No hash mismatch occurred.

**Fresh PASS:** all 14 compiler invocations exited zero, and every source,
object and normalized log hash is identical to the author build. The four
owned mathematical logs are empty; the substantive audit log is nonempty
and bit-identical. The defining-module inventory enumerates every owned
constant, including generated constants: Native111 + Containment14 +
Nonprincipal16 + AdditiveIndex34 = **175**, with exactly **175 named
transitive axiom records** and **770 external direct dependencies**.
Inventories, dependency identities and per-constant axiom sets match the
author build. The actual `Lean.collectAxioms` traversal, rather than a token
scan, gives the union **{propext, Classical.choice, Quot.sound}**. The audit
also compiles explicit checks of endpoint types and prints actual object
definitions. The complete nine-module project import closure is freshly
compiled and checked; there is no hidden unproved project supplier.

| Fresh evidence | SHA256 |
|---|---|
| BUILD_RESULT.json | e439b175cb51565b123cfbb04d6618df431d3eb530ae87b2575d94801c0eed91 |
| AXIOM_AUDIT.json | 54c90fe84881192f003e7a77c5082efa17c9134d1ec4d76bb4256d3805128368 |
| V310Audit.log | b285f4a1cefb3952d9f421040db07e5db5826e296cc21c9fb6c10de05f868f9e |
| WRAPPER.log | c8dbbd2bf9d8454a1b690a0046751542bb1cc8e4de8857611e1c9e46f9d23382 |
| REVIEW_EVIDENCE.json | e95f7f6a3c0794dd6a738e35ad9d1121f87caa0a8bb30670d2a220f868f107fe |

Preserved author BUILD_RESULT is
`7c4eadbd2b997d5334b40a38c0aa8a416ccd010c30ee2b4a66faef60df0d9748`;
its AXIOM_AUDIT is
`1210d81ee47ce555cd86c3ac9d1a1f41cecb591cb0215235a6e2d40f7e81de99`.

## Runtime authority, cleanup and handoff

Initial exact build-path check-write refused; no unauthorized write followed.
Lead grant `9bd0b7b365a84e0c89e99490dcd2dec3` then authorized the designated
fresh directory. Immediate gates a2f1e2/702e16 passed. The L1 review uses
existing grant `1b21721064494c05bd1ebc6b9782d39f`; gate27b10b also passed
for both review outputs. Sandbox process inspection was unavailable; the
required escalation was approved. Preflight observed total host process RSS
70,140,903,424 bytes and physical RAM137,438,953,472 bytes. The admitted job
budget was12GB, four threads, no GPU, within the shared90GB accounting bound.

Exactly one governed run occurred: exec66307,
reservation `6310733e16ab45f082fa966b6ac9550c`, started08:42:00Z and normally
finished08:43:34Z on2026-11-13, elapsed94.778s. Compiler maximum RSS was
6,486,491,136 bytes; the supervisor sampled peak physical footprint was
1,778,050,352 bytes (different measurements). Full source commands, exact
launcher argv, source/log/object hashes and reservation history are retained
in REVIEW_EVIDENCE.json and BUILD_RESULT.json.

A timing-instruction race is disclosed: the launched inline Python command
set SIGALRM(1800) then exec'd unchanged check.py before root's message to
prefer supervised cancellation arrived. Root directed continuation of that
same admitted run. This alarm covers the checker process, **not guaranteed
full-family deadline cleanup**. It did not fire; no enforced family-wide
30-minute cap is claimed. There was no restart, retry, cancellation, limit
increase or manual lock cleanup.

Tool exit0 (chunk0b5559), wrapper finished/child returncode0 with reason null,
and subsequent official status31da98 confirmed claim=null,
kernel_lock_held=false and legacy_lock=null. Normal official supervisor
family cleanup completed. No reviewer runtime, child or successor remains.

Project continuity and review skill/proof-release instructions were read;
root's current dedicated coordinator and unchanged PASS115/9379 recovery
were retained. This reviewer also redundantly invoked resume.py at startup;
that continuity read is not additional mathematical evidence. No new corpus
audit, mathematical search, experiment or unrelated build was performed.

Root/lead owns integration and the small canonical task/state update. The
current task packet still says planned/unassigned despite the frozen result;
that stale coordination metadata does not invalidate these source/build
identities and should be reconciled during integration. Candidate STATE,
FREEZE and task packet were not changed by the reviewer. The accepted
actual-height connection stays preserved; transfer, independent signed
control and exact RH implication remain distinct. The V305 arithmetic
premise remains open, and this review moves no RH node.
