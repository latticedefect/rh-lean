> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 23 wave 2 — the connections that touch main's objects (2026-11-01; Tom: "wire everything into Lean and the DAG", "just jam it in there", "I don't want to bloat it all up without having proof path", "I asked if it was useful and dags")

**One pass, statements and solutions together, by the vendored path of units 18–23, headline theorems only.** No blind
read-back, no Gate A stop for proved work (as unit 23). Only the files below are sealed, and in them only the theorems that
connect to objects already on main (the frozen `brandt167`/`frob167`/`mass167`, `weilForm`, `widen_core`, `B167`, FLT's
`phiTwo`/`veluQuotient2`/class sets, `EvenSectorPositive`, `xi`). Helpers stay inside the vendored modules. Branch
`node/unit23-wave2` from main 864e3fa7.

## 1. Sources

Committed first, as intake, in this branch (commit ccc75e8): `connect_flt/` (Connect167, Bridge167, Cert83, Cert41,
CONNECTIONS.md), `ricci_brandt/` (14 modules, Ricci167, NOTES.md, CONNECTIONS.md), `connect_leeyang/WeilBridge.lean` and
`NoGoXi.lean`. Left out, untracked: `connect_leeyang/{XiHub, RealZeroDoor, Composites}.lean` and its CONNECTIONS.md, and the
other agents' `connect_groups/`, `packing/`, `ruelle/`. Already on main: `flt167/Brandt167Isogeny.lean` and
`connect_weil/ConnectWeil.lean` (864e3fa).

**Its own config, `scripts/pipeline/units/unit23w2.json`, not `unit23.json --wave 2`.**
* `--wave` exists for later-wave bundles that import a sealed statement (rule J2). No bundle here does.
* The wave-2 namespace renames would rewrite unit 23's 15 sealed vendored modules: vendor.py rewrites every module of a
  config, and the renames are whole-token text renames. For example, BanachWiden states a bare `RiemannHypothesis`.
* So wave 2 is a separate config, and the sealed wave-1 files are not touched.

22 modules, all laid out and compiled in the scratchpad at the pin, each with 0 errors (warnings are linter-only). Stage 1,
the used-modules pass and Stage 2 all exited 0 for all 22. WeilBridge was recompiled with `-DautoImplicit=false`, as the
lakefile builds.

| module | intake file @ commit | taken |
|---|---|---|
| Plans.Nov01.Brandt167Isogeny | flt167/Brandt167Isogeny.lean @864e3fa | whole |
| Plans.Nov01.Connect167 | connect_flt/Connect167.lean @ccc75e8 | lines 32–38, 199–534; lines 1–198 are Brandt167Isogeny verbatim, imported as that module instead of pasted |
| Plans.Nov01.Bridge167, Cert83, Cert41 | connect_flt/ @ccc75e8 | whole |
| Plans.Nov01.ConnectWeil | connect_weil/ConnectWeil.lean @864e3fa | whole (imports the sealed Vendor.Nov01.PhotonSplit, EvenGround, WidenCore as they are) |
| Plans.Nov01.RicciBrandt.<X> (14) | ricci_brandt/<X>.lean @ccc75e8 | whole, under their own import names; RicciFlowMassGap lines reordered 6, 1–5, 7–157 (import first) |
| Plans.Nov01.WeilBridge | connect_leeyang/WeilBridge.lean @ccc75e8 | whole, lines reordered 20–44, 1–19, 45–342 (imports first) |
| Plans.Nov01.NoGoXi | connect_leeyang/NoGoXi.lean @ccc75e8 | whole |

**Frozen objects reused, not refrozen.**
* *`brandt167` and `frob167` copies.* Brandt167Isogeny copies `brandt167` (lines 40–48). Bridge167 copies `brandt167` and
  `frob167` (lines 39–50). Connect167 copies `frob167` (lines 387–388). Each copy is the literal of the frozen
  `Def_RH_Thesis_Ramanujan167`, character for character. Each is replaced, as a recorded source patch, by one line
  `open RH.Thesis.Ramanujan167`, plus the bundle's import. Every reference keeps its spelling and now names the frozen
  constant. So the statements below are about main's `brandt167` and `frob167`.
* *`ClassicalRH.BrandtData.B167`.* Under the rename `ClassicalRH → RH.Thesis`, ricci_brandt's `B167` is unit 10's frozen
  `RH.Thesis.BrandtData.B167`: the same thesis file, byte-identical per ricci_brandt/NOTES.md. The config marks
  `Def_RH_Thesis_Brandt167` as `reuse`. vendor.py cuts the copy and imports that bundle.
* *Kept as its own constant.* Only `Framework.Brandt.B167` stays separate (→ `RH.Thesis.Framework.Brandt.B167`, bundle
  `Def_RH_Thesis_Framework_Brandt`). The node `brandt167_eq_framework` is exactly the statement that it equals the frozen
  `brandt167`.

**Other recorded changes.**
* `WeilBridge_arch_variables`: section Arch used `x` and `g` undeclared, relying on autoImplicit. The pin builds with
  `autoImplicit false`, so the line `variable {x : ℝ} {g : ℝ → ℝ}` is added. This is the same line that sections Basics and
  Bridge declare.
* Namespace renames, so that every statement lives under `RH.`: `ClassicalRH`, `RHClose`, `RiemannHypothesis` → `RH.Thesis`
  (the renames of units 10 and 11), `Framework` → `RH.Thesis.Framework`, `RicciBrandt167` → `RH.Thesis.RicciBrandt167`.
  `_root_.RiemannHypothesis` is untouched.

## 2. Nodes (37) and bundles (12 new, 2 reused)

* `RH.Thesis.FLT167` (8): `fibrePoly_phiTwo_ssJ`, `veluQuotient2_j_count`, `brandt167_eq_card_isoNbr`,
  `veluQuotient2_j_count_unconditional`, `pow_167_eq_star`, `ssJ_frob167`, `frob167_fixed_iff`, `brandt167_frob_invariant`.
* `RH.Thesis.Bridge167` (2): `aut_brandt167`, `Bridge167.level_eq_frob167`.
* `RH.Thesis.Cert83`, `RH.Thesis.Cert41` (3 each): `brandt_ramanujan`, `brandt_ihara_rh`, `fibrePoly_phiTwo_ssJ`.
* `RH.ConnectWeil` (9): `weilForm_eq_weilBilin`, `archWin_all`, `weilForm_combo_all`, `gram_succ`, `pfSpan_iff_pfMat`,
  `posSpan_iff_pfMat_of_R_eq_all`, `pfSpan_iff_index_le_one`, `widenCore_iff_allSpans_all`, `riemannHypothesis_of_matrices`.
* `RH.Thesis.RicciBrandt167` (8): `ricci_fixed_space_167`, `ricci_gap_eigen`, `M167R_quad_lower`, `ricci_flow_gap_167`,
  `ricci_flow_tendsto_167`, `brandt167_eq_framework`, `brandt167_annihilated`, `concrete_ramanujan_eigen`.
* `RH.ConnectLeeYang` (4): `weil_conv_eq_weilForm`, `riemannHypothesis_of_evenSector'`, `photonFreePositivity_of_evenSector`,
  `stages_not_tendsto_xi`. The primed name gives the files `Thm_/S_RH_ConnectLeeYang_riemannHypothesis_of_evenSector'.lean`.
  Lean and Lake accept the `'`.
* **Not a node: `veluQuotient2_j_count_CM`.** Its statement cites the proof term `witness i` (`(witness i).hΔ l`). Freezing
  it would put `Witness`, `witness` and about fifteen helper declarations, proofs included, into Definitions. Its content
  is the unconditional count at i = 0, 11 plus `witCurve_zero` / `witCurve_eleven`, all in the vendored Connect167.
* **No J1 promotions:** Tom asked for the headline theorems only.

**The bundles.** Each is the closure of the nodes' statement dependencies (Stage 1 type dependencies, closed over the
non-theorem declarations), one bundle per source module.
* New: `Def_RH_Thesis_FLT167` (F167, its two `Fact` instances, ssJ, isoNbr), `Def_RH_Thesis_Bridge167`,
  `Def_RH_Thesis_Cert83`, `Def_RH_Thesis_Cert41`, `Def_RH_ConnectWeil` (13 definitions),
  `Def_RH_Thesis_BrandtData_Eichler`, `Def_RH_Thesis_Framework_Brandt`, `Def_RH_Thesis_DelignePSD167`,
  `Def_RH_Thesis_SpectralBridge`, `Def_RH_Thesis_RicciClip`, `Def_RH_Thesis_RicciPhotonProjection`,
  `Def_RH_Thesis_RicciBrandt167`.
* Reused: `Def_RH_Thesis_Ramanujan167` (through the opens) and `Def_RH_Thesis_Brandt167` (config `reuse`).

## 3. Pipeline

Three pipeline extensions, all backwards-compatible.
* **vendor.py.**
  * A config bundle marked `reuse: true` (frozen by an earlier unit) has its declarations cut like the unit's own bundles,
    and the bundle is imported. The bundle file is never rewritten.
  * A module `Plans.<X>.<D>.<M>` goes to `Vendor/<X>/<D>/<M>.lean`. For the three-part names of earlier units the path is
    unchanged.
* **stubs_plan.py.** Under `scoped_context`:
  * A leading `open X in` line of a stub gets its tokens renamed: it names a namespace, not a constant, so Stage 2 records
    no reference for it.
  * `open` front doors for `SchwartzMap` and `FourierTransform`, and for FLT's `ModularCurve` (from
    `Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials`).
  * Existing files are never overwritten, so earlier units are untouched. The first build failed on "unknown namespace"
    in four bundles and on WeilBridge's autoImplicit. The 49 new files were deleted and regenerated.

Steps:
* `stubs_plan.py --units unit23w2` wrote the 37 stubs and 12 bundles.
* `vendor.py unit23w2 <stage>` wrote the 22 `Vendor/Nov01/…` modules (`Vendor/Nov01/RicciBrandt/…` for ricci_brandt), the
  37 solutions and the closing lines.
* `lock-update.sh` (800 statements), `mk_roots.sh`.
* Ledger: 37 node rows and 53 bundle-declaration rows, stage verified. The reused bundles already have their rows.
* nodes.yaml: 37 entries.
* Blueprint chapter "The connections: FLT's 2-isogenies, the Weil-form matrices, the Ricci flow at 167 and the even sector
  (2026-11-01)", with 37 `\inputleannode`.
* LIVE_PROOF §8: the NoGoXi negative.

## 4. Checks

* Axioms of all 37 sealed statements: `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
* `lake build`: "Build completed successfully (11334 jobs)". The Solutions root imports every vendored module together, so
  there are no name collisions. The 37 `Theorems` modules with their closing lines built: "Build completed successfully
  (10252 jobs)".
* forbidden-scan clean; lock-check ok; receipts-index 51 runs; roots regenerated; blueprint built and declarations checked.
* `lake build FinalCheck` fails as expected:
  `'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`.

## 5. What this does not give

* None of the 37 closes the root.
  * `riemannHypothesis_of_matrices` reduces RH to photon-free positivity of every finite Gram matrix, which is exactly
    `widen_core`.
  * `riemannHypothesis_of_evenSector'` reduces RH to `EvenSectorPositive`.
* The FLT link is proved for the explicit graph. The bridge from FLT's quaternionic class set to the 15 rows is the
  hypothesis structure `Bridge167`, and it is open, as are Hecke commutativity and Deuring's step.
* That the `ssJ` are the supersingular j is Sage data.
* The Ricci flow results are about one finite graph at 167. Their bridge to `weilForm` (a trace formula) is not in Lean.
* `stages_not_tendsto_xi` is a negative (§8).
