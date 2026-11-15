# Independent Lean review: V311 literal norm-(2,3) right-right intersection

2026-11-13. Reviewer `/root/v311_independent_lean_review`, Codex session
`01a18975-991e-7943-af13-3845a7477801`. Independent of the author. No
mathematical source, checker, frozen evidence or canonical coordination file
was edited. Claude remains lead; root and the dedicated nonauthor coordinator
retain integration and continuity.

**PASS at the intended endpoint scope. No corrections required.** The frozen
unit proves the full literal containment-kernel equivalence, the norm-six
obstruction, every-native-generator right-right nonprincipality (zero included),
index `6^4`, quotient finiteness, joint-reduction surjectivity and the exact
physical image/intersection/nonprincipality statements. The disclosed alternate
proof routes preserve those statements without an unresolved supplier.

This is an unconditional structural Lean result over the original objects.
It proves no signed estimate, no `V305 OneSidedProjectedTwoWidthBound`, no
other multiplication orientation and no RH implication. No RH node is moved
by this review; the actual-height connection remains preserved and uniform
transfer, independent signed control and exact RH implication remain distinct.

## Frozen identity and intended objects

Candidate: `.rh-worktrees/lattice-collab/research/candidates/v311-octavian-nonprincipal-2-3/`.
All new mathematical declarations are in `DesertOctavian.V311Nonprincipal23`.

| Input | SHA256 |
|---|---|
| FREEZE.json | a11f9c7325132e44aa965ed84b94d94e6ff9d3b768e91bf06146d6ff2a6a6bce |
| INPUTS.json | 7984381af8748b11eeb92c7743e0ac91f0612fc2364be67449aa4b220edddb1b |
| V311Local.lean | 78fe9e238de8fa430621afe2b260a2caefe6f0ed899ae0c387c6423334974f80 |
| V311NormSix.lean | 19061ab0d656b3c011e7f2f0ee7292da08044f4f13225cee4998d58c05a23628 |
| V311Nonprincipal.lean | dba5334d760f2010744bad8dc185c78646a258a59e664b3d2e706a74d234dd13 |
| V311Audit.lean | 881572e7b6aec00657647659566a1a47b2b163f4e2d0c3992546c75914ab6e4f |
| check.py | 7d0cd99b8b6b0a23ae708c81ff5fcb37ca39114c962155cf9e9c1858be428bfd |
| V305_NONPRINCIPAL_2_3_LEAN_SCOPE_V1.md | d41023461c58bbfe7a33394683cd78bf1429e9cfa4f25bdec632e2f49a34ea73 |
| Author BUILD_RESULT.json | 71efa56f2a1cbc22b85a289d0d56cc1dd4eba39f846e247331ad4f855a3bf096 |
| Author AXIOM_AUDIT.json | fc9cdfce6239e2333cab81794836ce898f68ef79e187d45ff5816a6e9cf636a4 |

`VecZ = Fin 8 → ℤ`, `latticeProduct`, `latticeN`, `conjCoefficients`,
`octG` and the literal physical `octB/12` embedding are retained. The new
`c2 = ![1,1,0,0,0,0,0,0]` and `c3 = ![0,0,0,0,0,0,1,0]` have proved norms
2 and 3, the specified conjugates, and raw rows `(6,3,0,3,0,-3,6,3)` and
`(0,0,0,0,0,0,12,0)`. `B` is the actual integer Gram sum, with proved
`B(c2,c3)=3`, `B(c3,c3)=6`, polarization and self-pairing identities.

The unit reuses the unchanged V310 definitions `phys`, `e`, `rightMul`, `R`
and `physicalRight`. In particular `rightMul a v = latticeProduct v a`,
`R a = LinearMap.range (rightMul a)` and
`physicalRight a = {z | ∃ v : VecZ, star (phys v) (phys a) = z}`. These are
the exact scope objects; no associative octavian ring instance, surrogate
norm or reversed product is introduced. The V310 `c2,c3` names are hidden,
and the compiled audit prints the new literal definitions unambiguously.

The central compiled types are:

```lean
literal_KR_iff : ∀ x : VecZ, KR x ↔
  (∃ a : ZMod 2, red 2 x = a • red 2 c2) ∧
  (∃ b : ZMod 3, red 3 x = b • red 3 c3)
no_norm_six_KR : ∀ x : VecZ, latticeN x = 6 → ¬ KR x
generator_necessary : ∀ x : VecZ,
  R c2 ⊓ R c3 = R x → latticeN x = 6 ∧ KR x
right_right_nonprincipal : ∀ x : VecZ, R c2 ⊓ R c3 ≠ R x
right_right_index : Nat.card (VecZ ⧸ (R c2 ⊓ R c3)) = 6^4
right_right_finite : Finite (VecZ ⧸ (R c2 ⊓ R c3))
physical_right_right_nonprincipal : ∀ x : VecZ,
  physicalRight c2 ∩ physicalRight c3 ≠ physicalRight x
```

`literal_joint_surjective` targets the full product of the two additive
quotients. `physicalRight_c2_eq_image`, `physicalRight_c3_eq_image` and
`physicalRight_inter_c2_c3` identify the physical ranges and intersection
with the corresponding native images under `phys`. No primitivity, bounded
coordinates, selected generator, index assumption or nonzero-generator
premise occurs in the final exclusions.

## Semantic assessment and proof-route changes

All three mathematical modules, the audit, checker, parser, exact scope and
author deviation list were read. Relevant unchanged V310 source statements
were checked directly; their existing independent review is reused only for
those suppliers, not for V311. Its hash is
`f809ba41737c37d569f5814ccd9e81427446d55a629f8395d412871f848760d9`.
All four imported V310 source hashes match that accepted review and the
current candidate pins.

1. **Membership and full containment pass.** V311Local.lean:105-165 derives
   `y ∈ R c ↔ F p c y=0` for any `N(c)=p≠0`. It uses the exact two right
   inverse identities with parentheses preserved, lifts divisibility to an
   integer vector, then cancels nonzero integer p coordinatewise. The basis
   span and the actual right multiplication linear map prove that the eight
   input columns are equivalent to containment. `KR` still contains all
   eight output coordinates for all eight basis columns at both primes.
2. **The alternate kernel proof is sufficient.** Lines170-277 prove six
   complete integer product vectors `(basisZ j*x)*conj(c)` for j=0,1,2,
   using injectivity of the physical embedding and the actual product bridge.
   Lines 292-356 take seven selected output coordinates per prime and give
   explicit integer linear combinations of their divisibility witnesses.
   This yields `2|(x0-x1)`, `2|x2,...,x7` and `3|xk` for every k≠6.
   These are necessary consequences of the complete KR predicate. Conversely,
   lines 366-405 lift a residue multiple to `x=a*c+p*v` over ℤ and prove
   every original column through membership and norm-multiple inclusion.
   Thus the final equivalence covers all 128 scalar congruences, including
   zero residue scalars; no selected subsystem replaces its statement.
3. **The integral norm-six contradiction passes.** V311NormSix.lean:14-26
   proves `B(x,c3)^2≤12*N(x)` directly from the actual integer quadratic form
   and seven nonnegative squares; at norm 6 the bound is 72. Lines 28-46 prove
   the exact mod3 norm expansion and nine residue cases. In lines49-87,
   even x0 would make every coefficient even and force `4|6`; hence x0 is
   odd. Write xk=3vk for k≠6 and z=3v0−4v2+16v3. The norm equation gives
   `3|(z−x6)`, while `B(x,c3)=3z+6x6`, so nine divides this integer.
   It is odd and between −8 and 8, an impossibility. This supplies the same
   intended obstruction without separately lifting the mod3 scalar to ±1.
4. **Norm divisibility covers every generator.** V311Nonprincipal.lean:15-68
   derives N(x)=2p=3q from x belonging to both images. The actual intersection
   contains `3•c2` and `2•c3`, so hypothetical equality with R(x) gives
   N(x)W=18 and N(x)W′=12. Writing N(x)=6r gives r(W−W′)=1; norm
   nonnegativity forces r=1. This includes x=0 and discharges the norm-six
   condition without an index hypothesis or a positivity assumption on x.
5. **Index, CRT and physical realization pass.** Lines70-103 instantiate
   the unchanged V310 `card_R`, `joint_surjective_of_coprime` and
   `inf_card_of_coprime` using the proved literal norms, coprimality and
   norm-multiple inclusions. The supplier index is for the actual right
   multiplication map, through its Gram similarity, determinant and quotient;
   the CRT supplier uses a quotient equivalence. The physical conclusion
   follows from the actual product bridge and injective `phys` membership
   equivalence, not from an unproved realization assumption.

The task packet's current objective requires the scope's section 1 endpoints
and explicitly permits these accepted V310 suppliers. The alternate module
split and proof routes preserve that objective. The displayed arbitrary-y
F2/F3 tables, e-row, proposed intermediate parametrizations and standalone
B add/smul lemmas are **not separately certified by this unit**. This PASS
does not silently add them, a general specified-generator criterion, other
orientations, minimum-norm sets or shell distributions.

## Fresh build and exhaustive axiom evidence

Fresh workspace:
`/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v311-codex-review-20261113/`.
The unchanged checker compiles nine original project suppliers, four V310
modules, three V311 mathematical modules and V311Audit in dependency order.
`LEAN_PATH` contains only that fresh objects directory and the locked package
libraries; no project object is reused. No network/lake fetch, proof-limit
increase or native proof shortcut is present. Source/import scans of every
project supplier and target pass as a supplementary check.

Native Lean is 4.28.0, compiler commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, binary SHA256
`2974847fff2e2621502841f4c2dbac4035b4847d6060a4f2087cbc0d04005e37`;
locked Mathlib is `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
Package heads, lake manifest and axiom parser identities match the author.
The retained review evidence contains 165 successful hash comparisons.

**All 17 fresh compiler invocations exit 0. Every source, object and normalized
log hash is identical to the author build.** All three owned mathematical
logs are empty; V311Audit.log is nonempty and identical. Its defining-module
inventory covers V311Local 66, V311NormSix 21, V311Nonprincipal 13: **100
constants**, comprising 63 source declarations and 37 generated constants,
with 0 private declarations. There is exactly one named transitive axiom
record per constant, no duplicate or missing record, and 565 direct external
dependencies, all within the allowed library/project closure. The actual
`Lean.collectAxioms` traversal gives only
`{propext, Classical.choice, Quot.sound}`. Compiled checks preserve the
endpoint types and printed actual definitions listed above. Every substantive
project supplier is in the fresh 13-module supplier closure; none remains
unproved.

| Fresh evidence | SHA256 |
|---|---|
| BUILD_RESULT.json | 6c932cedf7cdd4dccef0913745134102f7a7fbce35f9029be19833f21ad8ac82 |
| AXIOM_AUDIT.json | 600bfdf32318030990c2afd759f47147fb9d08f49000e923972b9fb36b84b5f4 |
| V311Audit.log | 9a5c04b24785af7b17ef9b4bbdde349dd543d2b054a14a61867b06fd39b955aa |
| WRAPPER.log | 5282302d9031610a9e0fe6c8031c954da631c2f18d06112b8c7e6259bab6e767 |
| REVIEW_EVIDENCE.json | 0bad2dbcbd6d218acb45c1f43fd1246adfa8a5b88e4a1b52eec4b15533132c4c |

## Authority, runtime and handoff

The lean-proof-review skill and proof-release requirements were applied.
Root's current coordinator and unchanged recovery PASS 115 manifests / 9379
files were reused; no recovery rerun, whole-corpus audit or experiment occurred.
The read-only driver check returned 3 because Claude leads. Exact delegate
checks passed before writes under build grant
`ed482ed65aa14b5d9541940a6429d236` and L1 grant
`1b21721064494c05bd1ebc6b9782d39f`, driver revision 7.

BUILD HOLD was observed until root's explicit release after the evidence-writer
test. Read-only preflight initially could not execute `/bin/ps` in the sandbox
(chunk9e3551); its traceback is retained in PREFLIGHT_SANDBOX_ERROR.txt.
The same preflight succeeded after approved escalation (f79dad), observing
host process RSS sum 69,958,631,424 bytes and physical RAM 137,438,953,472 bytes.
Adding the declared 12 GB remains below the 90 GB shared budget; lead held other
heavy admissions. This sum is preflight accounting, not a claim that RSS and
the supervisor's physical-footprint metric measure the same quantity.

Exactly one governed rebuild ran with 12 GB, four threads and no GPU, unchanged checker
and no alarm/timeout wrapper. The full argv is in REVIEW_EVIDENCE.json.
Reservation `5b3808de1fdf4a95b58e6f7e8ec833a3`, exec session 9504, supervisor
43027 and child43034 started 09:32:58Z and finished 09:34:37Z, elapsed 98.979 s.
Compiler maximum RSS was 6,508,396,544 bytes; supervisor sampled family peak
physical footprint was 1,786,406,552 bytes. Tool completion ae7c58 is exit 0;
authoritative WRAPPER.log and history both report normal child/supervisor
returncode 0 with reason null. No restart, runtime retry or lock cleanup was
performed. Official post-status 20f95f confirmed claim=null,
kernel_lock_held=false and legacy_lock=null. No reviewer runtime remains.

The current task packet identifies the completed author and pending review;
no author redispatch is needed. Root/lead owns review integration, canonical
task/map/state updates, commit/push/CI and grant closure. This reviewer wrote
only the assigned new build evidence directory and this new L1 review.
