# V305 integration plan — pending independent acceptance

This is a plan, not a release or permission to execute. All changes below belong
to root or the sole nonauthor coordinator after the named gate. No registry,
map, canonical state, release, verifier or frozen candidate was changed by this
publication-preparation task. Every later write still needs the current driver
check and `rh_collab check-write` for its exact owned path.

1. **Complete final independent acceptance inputs.** Obtain the exact final
   intended-object review, independent rebuild and harness evidence, validation,
   receipt, freeze, plan/runner and source-review links. Verify nonauthorship
   against Claude's analytic module, Antigravity's real-axis module and Codex's
   integration/cleanup. The candidate comparisons cover all 42 source/object/log
   triples and the full 108/108/1133 candidate audit; any independent harness is
   separately counted and audited. Keep author-only PASS and source-only review
   separate from the final verdict. Resolve every null in the template from
   actual reviewed artifacts, with exact hashes; do not invent filenames,
   schemas, matching-object assertions or review counts.

2. **Prepare the small metadata projection.** Use the V303 record shapes and
   V298 release-r2 status convention, applying only the deltas in
   `PROJECTION_TEMPLATE.json`. If a generator is needed, adapt the V303 source
   and have the exact changed source reviewed before execution. Read the full
   author freeze and retain essential source/log/evidence bytes; omit actual
   rebuildable objects while recording their historical hashes. Preserve raw
   `V305Audit.log`, the exact existing compatibility log and normalization
   linkage. Final review inputs join the retained file set. Original local
   records and source-provenance history stay immutable. Do not copy a directory
   recursively or export private runtime/provider state. Create new files only
   under the root-owned `publication/`; there is no reason to introduce V304
   continuation/retry machinery or edit `tools/verify_current_proofs.py`.

3. **Review projection and make the root decision.** Review generated
   `FREEZE.json`, `AUTHOR_BUILD.json`, `REVIEW_VALIDATION.json` and the proposals
   independently for exact source/axiom/count/path/status correspondence and
   complete review links. After the final mathematical verdict and projection
   review pass, root may create `ROOT_ACCEPTANCE.json` and `RELEASE.json`.
   The release's `status = lean_verified` is the existing verifier's theorem-unit
   convention; add `proof_status = lean_conditional`,
   `remaining_inputs = ["OneSidedProjectedTwoWidthBound sigma"]` and the same
   `open_assumptions`. Canonical claim status must be `lean_conditional`.
   Keep the proposals and draft history; do not turn an author/source-only
   record into retrospective acceptance. Reconcile final file hashes without
   cycles: retained inputs → freeze → projections → acceptance → release.

4. **Integrate the publication checkout.** Under
   `/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/`, make only these
   current-facing changes after acceptance:

   | Path | Exact intended change |
   | --- | --- |
   | `research/current/STATE.json` | Append one `verified_proof_units` entry with id `v305_one_sided_projected_rh_bridge`, release path `research/candidates/v305-one-sided-projected-rh-bridge/publication/RELEASE.json` and its final SHA-256. Update frontier/checkpoint/handoff and actual job state. Keep `rh_proved = false`; add the one-sided premise to open obligations, retain all existing separate open obligations. |
   | `research/current/HANDOFF.md` | Record the accepted conditional endpoint, complete author/reviewer/projection evidence and the open arithmetic premise. Record publication state and next action accurately; no imagined live worker or automatic successor. |
   | `research/current/NEXT_TASK.md` | Replace the stale V304 publication action only when fulfilled. State that the remaining V305 input is the fixed-sign, all-epsilon, all-real-start, each-width arithmetic bound; leave selection/admission of new proof work to root. |
   | `docs/proof-map.md` | Add one conditional-bridge paragraph and one edge in its existing inline Mermaid graph, from the OPEN `OneSidedProjectedTwoWidthBound sigma` premise with sigma=±1 to actual RH. Preserve the separate V298 absolute-H and V265 bridges and all existing open S/I nodes. |
   | `README.md` | Add the same scoped latest-result statement and links to the final release and reviewed portable reproduction. Keep the explicit RH-open statement. |
   | `research/candidates/v305-one-sided-projected-rh-bridge/publication/README.md` and `REPRODUCE.md` | Publish reviewed copies of the draft scope/reproduction documents with final review links and precise executed-versus-example distinctions. Do not claim that this unexecuted recipe supplied independent acceptance. |

   Keep `formal/source-manifest.json`, `formal/build-inventory.json`, the Lake
   lock/toolchain and all prior release entries unchanged. The candidate sources
   remain at their frozen paths; no duplicate move into `formal/` is needed.

5. **Integrate canonical continuity through the existing owners.** Root prepares
   a new, provenance-linked canonical receipt under
   `lattice-graph/research/novel-V305-one-sided-projected-rh-2026-11-08/canonical-release/`.
   Use the literal basename `VALIDATION.json` and retain a recognized
   `lean-full-check.log` linkage, full raw audit, exact endpoint sources and final
   independent review. Check the existing canonical validation schema before
   writing; a receipt is not a replacement mathematical build. The canonical
   claim's suggested id is `actual_one_sided_projected_conditional_rh`, with
   dependency `actual_projected_combined_bound_and_conditional_rh`, explicit
   one-sided open premise and statement identical in scope to the Lean endpoint.
   Do not assign a claim ordinal from this draft or infer a V303/V304 dependency.

   The sole nonauthor coordinator owns `lattice-graph/research/rh-coordination/`
   `STATE.json`, `CURRENT.md`, `WORKFLOW.md` and append-only `DECISIONS.jsonl`.
   It registers the accepted `lean_conditional` claim with exact receipt/source/
   audit/review pins, completes the existing `v305_one_sided_projected_rh_bridge`
   task when its work is fulfilled, and updates the active brief/current run
   without stale jobs. Root owns the matching short paragraph and inline graph
   edge in `RH_PROOF_MAP.md`, and any affected RH-door/object-index links.
   Preserve accepted V298/V265, V200 transfer, actual height and all independent
   arithmetic/signed/moving-height obligations. A new implication does not mark
   its premise or RH proved.

6. **Complete the existing publication gates once on the changed inputs.** Root
   performs the repository's required evidence/source-publication and secret
   checks on the concrete staged set, and the required canonical recovery after
   registration. Preserve failures and diagnose a real changed-input issue;
   do not repeat broad audits or compiler runs on unchanged accepted evidence.
   Commit the focused unit, source/evidence and current map/state/handoff
   together, use the standing authorized normal push, then record actual
   local/remote SHA and same-SHA CI outcome. No next proof target starts before
   that completed-unit publication gate. This preparation performed none of
   those actions and supplies no future CI or publication success claim.

The final independent review may change the publication input schema or expose
a source defect. In that event, preserve this draft and the old freezes, make a
bounded revised source/projection plan, and use the project's existing changed-
input review rules. Never silently refresh hashes to conceal a mismatch.
