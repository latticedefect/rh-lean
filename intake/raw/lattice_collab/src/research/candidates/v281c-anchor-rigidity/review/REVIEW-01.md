# V281C REVIEW-01: independent review of the anchor-rigidity combining unit (2026-11-05)

Reviewer: independent rh:reviewer subagent. I am not the author of V281C, V281 or V282.
Brief: lattice-graph/research/novel-V281C-anchor-rigidity-lean-2026-11-05/BRIEF_REVIEW.md
8d083da5018e287b8c72e1ddf3d2c179d208af6ea5fb49301a351d5eeef72e57.
Driver at review time: claude (session a3ae392c…), revision 3. No git operations were made.

**Overall verdict: PASS at the stated scope.** No corrections are needed. Scope: unconditional single-anchor
rigidity at ρ = 4 (the V279 consolidated Rigidity statement), over the window-LP constraints (W) on [y0, N] and
(P) on [1, N], with y0 = (N + 3) / 4 and the single-anchor support hypothesis, for a prime q with N < q·q and
q < y0. It is off the RH critical path: no bound on P_I, no S/I edge, TwoWidthBound stays OPEN. Nothing is proved
about anchors q ≤ √N or about several anchors (V283). No premise keeps an open supplier.

## Hashes read (all verified with sha256 before reading)
| file | sha256 |
|---|---|
| PACKET.json (lattice-graph/research/novel-V281C-…) | 58ef97c958347553887411c0178039df0bd0f7816b7833f0374814bf00cf1d23 |
| AMENDMENT_1.md | 4040e40fadf5e0a887ada8d4306ff36f111800aaeb4cdb4b1fb1f318974b0960 |
| V279 RESULT.md | c181789cba0e0dd557ad1a04053cc024c67b8755b30018cafee4b188f0047387 |
| AnchorRigidity.lean | e3f945529f609d632db8bdaeb26d53c712bb349b12a4a02e4bf3b2e0283e9f97 |
| FREEZE.json | a3b3583e4db502e09386e80da61e73f91aa3e680b8a79548f6cb3055996f6625 |
| v281-cover-infeasibility/CoverInfeasibility.lean | b0e019fd55f491939c27d7b1effb7329947ff116581ae77afb18af0988113754 |
| v281-cover-infeasibility/CoverData.lean | fc117740e11727f0a054eea2c5741a18b16bce64bd9512819fa4414bd200b731 |
| v281-cover-infeasibility/review/REVIEW-01.md | c0ebe44ce784e58b172a406a463abaf773d90ffd1467952a8b528a28bcf1161c |
| v282-window-lp-findings/WindowLPFindings.lean | 679ea1b519ea3da437b6f475283d216f16fd04e38b7ea7204fa0b537a2185c22 |
| v282-window-lp-findings/review/REVIEW-01.md | d1a4174079bd23998b669939508e22b0eb1349200445cfce4b7551b613781cb7 |

All 16 files that FREEZE.json lists (Audit.lean a1e76124…, PrintAxioms.lean 5694fd47…, INPUTS.json fe2c14c2…,
TASK.json 370bbf57…, check.py 6fd7a3c9…, and the evidence/ files) match their recorded sha256. The working tree
has only `research/candidates/v281c-anchor-rigidity/` untracked; HEAD is 543ab4f, with ec3ed65 as its parent.

## Item 1. Statements against the packet: PASS
- The three theorems at AnchorRigidity.lean:30, :33 and :41 are the PACKET `exact_statements` verbatim. I compared
  them by eye. check.py also compares them with PACKET.json byte for byte on the host and with the source after
  whitespace normalization, and my run passed both checks. The `#check` output in my PrintAxioms.log shows the
  elaborated types.
- Nat division: a = ((N + 3)/4 + q − 1)/q = ⌈y0/q⌉ with y0 = (N + 3)/4 = ⌈N/4⌉, and b = N/q = ⌊N/q⌋. This is
  correct for q > 0, and q > 0 follows from hq.
- Quantifiers: hP is on [1, N], hW is on [y0, N] with `Real.log ↑m`, and hsupp is "g = Λ on [1, N] off qℕ". The
  conclusion is g = Λ on [1, N]. No hypothesis is added or weakened.
- Pattern list (:41): it has the 13 pairs (2,4), (2,5), (3,8)–(3,11), (5,16), (5,17), (6,20), (9,32)–(9,35). These
  are identical to the packet, to V279 REVIEW_C2 item 8 and to V281 `small_patterns` (CoverInfeasibility.lean:549).

## Item 2. Relation to the V279 consolidated Rigidity statement: PASS, same strength
- Objects: V279 uses ρ = 4, y0 = ⌈N/4⌉, (W) on [y0, N], (P) on [1, N] and g − Λ supported on qℕ. Lean uses the
  same, and hsupp is that support condition restricted to [1, N]. V279 states that only (W) and (P) are used. Lean
  likewise has no (B) and no (L).
- Range of q: V279 has prime q with √N < q < y0. Lean has `q.Prime`, `N < q * q` and `q < (N + 3)/4`, which is
  equivalent over ℕ.
- Exceptions: V279 says "equals Λ unless (⌈y0/q⌉, ⌊N/q⌋) is one of the 13 patterns". `anchor_rigidity_patterns`
  is that same disjunction. The Lean statement does not claim that fakes exist at the patterns. V279 does not claim
  it here either: that is V282 E2-b.
- `anchor_rigidity` is the a ≥ 10 special case, as in V279 Addendum §6 "Consequence". It has no upper limit on a,
  matching the corrected scope that "has no x limit".
- I find no difference in strength.

## Item 3. Supplier constants used: PASS
The direct supplier dependencies come from my Audit.log, V281C_DIRECT:
- From V281: CoverFeasible, cover_infeasible and small_patterns.
- From V282: CoverFeasible, rigidity_of_infeasible, pattern_bound and **anchor_ab**.

`anchor_ab` is beyond the six constants the packet names, and FREEZE.json discloses it under "deviations". The
proof uses only its first conjunct, 2 ≤ a, at :42, to supply the `ha : 2 ≤ a` that `small_patterns` needs.
- It is a committed V282 endpoint: in FREEZE.json of ec3ed65, its statement is at line 36 and its axiom record at
  line 171.
- V282 REVIEW-01 lists it among the reviewed declarations (lines 128 and 189).
- It is used at its stated scope: a prime q with q < y0.

Each constant is used at its stated scope:
- cover_infeasible: at ha : 10 ≤ a and hb : 4a − 4 ≤ b, where hb = pattern_bound.1.
- small_patterns: at 2 ≤ a ≤ 9 and 4a − 4 ≤ b ≤ 4a. Here a ≤ 9 comes from ¬(10 ≤ a) by omega, and the bounds on b
  come from pattern_bound.
- rigidity_of_infeasible: its hS comes from cover_infeasible, or from ¬V281.CoverFeasible.

The two `CoverFeasible` definitions have identical bodies (CoverInfeasibility.lean:29, WindowLPFindings.lean:30), so
`Iff.rfl` at :30 is sound by δ-unfolding.

## Item 4. check.py: supplier verification and supplier builds: PASS
- **Host checks (check.py:89–111).** They check the PACKET, AMENDMENT and BRIEF hashes, and that the embedded
  statements equal PACKET.json. They also check that each supplier pin appears in AMENDMENT_1 and in PACKET.json.
  For each supplier, `git show <commit>:<path>` must hash to the pin and be byte-identical to the working-tree
  file. Any failure aborts. My host log reports `packet_exact_statement_check: PASS` and
  `supplier_commit_check: PASS`.
- **Inside the image.** The supplier sha256 values are rechecked before and after the build (:137, :237).
- **Build.** The suppliers are compiled in place from their committed sources with `lean -o`, into a fresh
  objects/ directory that comes first on LEAN_PATH. The order is CoverData, CoverInfeasibility, WindowLPFindings,
  then the owned modules. The imports are pinned: CoverInfeasibility imports Mathlib and CoverData, CoverData
  imports nothing, and WindowLPFindings imports only Mathlib. Every supplier log and the core log are empty.
- **Supplier objects match the supplier units' own builds.** My fresh objects are byte-identical to the objects
  frozen by the suppliers' own units:

  | object | my build | supplier unit's own freeze |
  |---|---|---|
  | CoverData.olean | 7776b3fb… | V281 FREEZE at 543ab4f: 7776b3fb… |
  | CoverInfeasibility.olean | 2253e97f… | V281 FREEZE at 543ab4f: 2253e97f… |
  | WindowLPFindings.olean | cc71ca3e… | V282 FREEZE at ec3ed65: cc71ca3e… |

  They also equal the V281C author build. AnchorRigidity.olean is 4e32e294… and is identical to the author's.

## Item 5. Hidden premises, vacuity, forbidden constructs: PASS
- **Hidden premises.** None. The only inputs are the packet hypotheses and the reviewed supplier lemmas.
  `hqN` and `hqy` are passed through unchanged to `rigidity_of_infeasible`.
- **Vacuity.**
  - g = Λ satisfies hP, hW (Σ_{d|m} Λ(d) = log m) and hsupp, so the hypotheses are consistent and the theorems
    are uniqueness statements.
  - Admissible parameters exist. For anchor_rigidity, take N = 10000 and q = 101: then 101² > N, q < y0 = 2500 and
    a = 2600/101 = 25 ≥ 10.
  - The second disjunct is reachable. Take N = 40 and q = 7: then y0 = 10, a = 2 and b = 5, so (2, 5) is listed.
- **Forbidden constructs.** The owned sources contain no sorry, admit, native_decide, ofReduceBool, axiom or
  set_option. check.py's supplementary token scan of all six sources passed. The authoritative evidence is the
  transitive audit in item 6.

## Item 6. Fresh build and transitive axiom audit: PASS (rerun, not reused)
- **Command** (Bash run_in_background, one build):
  `PYTHONDONTWRITEBYTECODE=1 python3 -B research/candidates/v281c-anchor-rigidity/check.py --output .build/v281c-review-01 --docker`
- **Result.** Exit 0, status PASS.
  - Lean 4.28.0 (commit 7e01a1bf…), in the pinned offline image sha256:615d1fbc…, with locked Mathlib heads
    verified. Default limits apply.
  - All six targets have exit code 0. Peak RSS was 7.63 GB, under the 10 GB container limit.
  - Evidence: .build/v281c-review-01/BUILD_RESULT.json a57e9ec3099bc6c600c99b8cee2b2919332ffb85f984f216ef4e652a7c33d38e,
    .build/v281c-review-01.host.log 11f5763e1705cd8a566be3ae2b5ccc08a7b47d71642dd3f8f01d40a8c0a1c3f4.
- **Complete-constant audit.** Audit.log covers all 4 constants of the module AnchorRigidity, one record each.
  - coverFeasible_iff, anchor_rigidity and anchor_rigidity_patterns: [propext, Classical.choice, Quot.sound].
  - anchor_rigidity_patterns._proof_1_1, the auxiliary generated by omega: [propext, Quot.sound].
  - `collectAxioms` is transitive through the supplier modules and Mathlib. `#print axioms` for the three endpoints
    agrees.
  - The direct dependency modules are only Init/Mathlib, CoverInfeasibility and WindowLPFindings.

## Imported assumptions and labels
- Lean proves the theorem unconditionally, from the reviewed V281 and V282 suppliers only. A label of
  `lean_verified` at this scope is supported once canonical STATE records it. The packet's integration and
  owner-approval steps for the map rows still apply.
- This is not a P_I bound, an S/I edge or an RH step.
