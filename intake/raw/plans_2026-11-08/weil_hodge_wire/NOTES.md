# weil_hodge_wire — seal `paths/WeilHodge.lean` in the next unit (written 2026-11-08, not started)

Tom: "Yes, wire it", then "stop multiple things are going on", then "Can we make a file in the intake to say seal this in
next time and wire it this way next time on this work". Nothing below has been staged, built or frozen.

## What to seal
Source: `intake/raw/plans_2026-11-01/paths/WeilHodge.lean` @ `aff427f0` (38 lines, namespace `RH.Paths.WeilHodge`; imports the
sealed `Theorems.Thm_RH_Hub_leaf_iff_photonFree` and `Theorems.Thm_RH_Hub_leaf_iff_mathlibRH`). `dag/backlog.tsv:76` lists it as
`UNFILED`; it has no node in `dag/nodes.yaml`, no `Theorems/` file and no entry in `dag/ROUTES.md`.

| Kind | Name | Lean |
|---|---|---|
| definition | `RH.Paths.WeilHodge.WeilHodgeIndex` | `∀ x : ℝ, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 → ¬ (0 < -(weilForm x g))` |
| statement | `RH.Paths.WeilHodge.weilHodgeIndex_iff_photonFree` | `WeilHodgeIndex ↔ PhotonFree.PhotonFreePositivity` (proof: `unfold`, `simp only [not_lt, neg_nonpos]`) |
| statement | `RH.Paths.WeilHodge.rh_iff_weilHodgeIndex` | `_root_.RiemannHypothesis ↔ WeilHodgeIndex` (proof: rewrite through the two sealed hub equivalences) |

Expected effect on the map: one more RH-equivalence in `dag/ROUTES.md`, under the Hodge name. The live path, the one open
statement (`RH.Stitch.TransferStep.widen_core`) and `FinalCheck`'s axiom line do not change. What it makes explicit:
`widen_core` at `n` is `PFLevel (n + 1)` (sealed `widen_core_iff`), which is `WeilHodgeIndex` read at the single support
`x = n + 1` (by the same `not_lt`/`neg_nonpos` unfolding; not a separate lemma in the source).

The Hodge content proper is already sealed and should be cited, not duplicated: unit 37 (`hodge/Hodge.lean`:
`RH.Hodge.pfSpan_iff_hodgeHyp`, `RH.Hodge.hodgeHyp_iff_index_le_one`, `RH.Hodge.weil_hodgeHyp_iff_index_le_one`), unit 29
(`e8_hodge/E8Hodge.lean`, `e8_hodge/HodgeRealisation.lean`, door `RH.HodgeRealisation.rh_of_hodgeRealisation`), and
`RH.Thesis.PhotonFree.photonFree_iff_rh` (the same equivalence without the Hodge label).

## How to wire it (the CLAUDE.md unit loop, in order)
0. **Before starting:** check no other session is building or freezing (`pgrep -f "lake build"` empty; `git status` shows no
   other unit's staged `Theorems/`, `Definitions/`, `dag/nodes.yaml` or lock edits). Several sessions were active on 2026-11-08
   (`level_three/kernel_block/` untracked); do not start while one is mid-unit.
1. **Stage** with the pipeline, never by hand: a unit entry under `scripts/pipeline/units/` for the one source file (whole file),
   then `scripts/pipeline/stubs_plan.py --units <unit>` for the `Definitions/Def_RH_Paths_WeilHodge.lean` bundle and the two
   `Theorems/Thm_RH_Paths_WeilHodge_*.lean` stubs (`by sorry`, `@[blueprint]`), plus their `dag/nodes.yaml` entries.
2. **Docstrings** (review row in a new `dag/triage/docstrings_<unit>.tsv`, spec `review`). The source's docstrings carry a date,
   a quote and the label "**The answer.**"; per the docstring rule they say what the Lean says, then why it is on the proof path.
   Drafts for the review (to be checked against the Lean, not frozen as written):
   * `WeilHodgeIndex`: "Hodge index for the Weil form, with the photon (pole moment) as the ample class: for every `x > 1`, no
     pole-free level-`x` window `g` has `0 < −weilForm x g`. Proof path: `photonFree_iff_rh`; at the support `x = n + 1` it is
     `PFLevel (n + 1)`, the live hole `widen_core` at `n` (`widen_core_iff`)."
   * `weilHodgeIndex_iff_photonFree`: "`WeilHodgeIndex` is photon-free positivity. Proof path: `photonFree_iff_rh`."
   * `rh_iff_weilHodgeIndex`: "Mathlib's `RiemannHypothesis` holds iff the Weil form satisfies `WeilHodgeIndex`. Proof path:
     `photonFree_iff_rh` through `RH.Hub.leaf_iff_photonFree` and `RH.Hub.leaf_iff_mathlibRH`."
3. **Fast check:** `lake build` of the new `Definitions/` bundle and the two statements; no two node ids equal up to case;
   `sh scripts/forbidden-scan.sh`.
4. **Freeze:** `sh scripts/lock-update.sh`.
5. **Solutions** generated from the source (`scripts/extract_decl_graph.lean`, `scripts/extract_sketch_info.lean`, skeleton
   subtraction) with the `-- GENERATED from intake/raw/plans_2026-11-01/paths/WeilHodge.lean@aff427f0` header and each
   statement's closing line; targeted imports (no `import Mathlib`), no Solution importing its own statement. A failure is fixed
   in the pipeline, never in the generated file.
6. **One full build, axioms, record:** `lake build`; `#print axioms` on both statements (expect the trio only); `record`.
7. **Ledger:** a `dag/transfer.yaml` row for every new `Solutions/` and `Definitions/` file, in the same commit.
8. **Checks:** `sh scripts/forbidden-scan.sh`, `sh scripts/lock-check.sh`, `/usr/bin/python3 scripts/receipts-index.py`,
   `sh scripts/mk_roots.sh`, `lake build`, `lake build FinalCheck` (axiom line as printed; expected unchanged),
   `sh scripts/blueprint.sh`, `lake env lean scripts/routes.lean && /usr/bin/python3 scripts/routes.py`,
   `lake env lean scripts/graph.lean && /usr/bin/python3 scripts/viewer.py`.
9. **Commit on main and tag** `sealed/RH_Paths_WeilHodge_weilHodgeIndex_iff_photonFree` and
   `sealed/RH_Paths_WeilHodge_rh_iff_weilHodgeIndex`; the backlog row 76 then reads as filed when `dag/backlog.tsv` is next
   regenerated.

## Not checked here
The source was read end to end on 2026-11-08 but not compiled at the pin in this session. The unit number, the exact unit-json
fields and the `record` command were not read (the session was stopped first); take them from the most recent unit.
Nearby and also `UNFILED`: `intake/raw/plans_2026-11-05/hammer/HodgeOfDensity.lean` (`dag/backlog.tsv:136`), not part of this note.
