> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 7, the pencil: the Wilson pencil and the elementary Lee–Yang over primes. Gate A plan

**Gate A plan. Nothing frozen until Tom confirms and the blind read-back is done.** Date 2026-10-27. Planner: Claude Opus.
Branch `replan/unit7-pencil` from main c319588. Tom: "cheap pencil please swing for it".

## 0. Scope

A small, self-contained piece of OpenAI's Bridge (`new-physics/openai-math/lean`, HEAD d95f025cd, Lean v4.34.1, Mathlib
d13f23b7), all proved there with the three standard axioms: per prime, the QED Wilson time kernel is the Hecke pencil at 2
and the positivity of its invariant metric is Ramanujan at 2 (`WilsonPencil`); every finite product of squeezed Euler
factors is zero-free on Re s > ½ through the Lee–Yang induction (`LeeYangPrimes`, elementary part); the PhotonRenorm
pieces they use. **Not on any route to the root** (unit-4 tail plan §0 item 3: `prod_sites`, `euler_sites_nonzero` are not
in the dependency graph of `riemannHypothesis_of_tailSubordinate`; nothing on that route imports `WilsonPencil`).

Sources: the intake mirror `intake/raw/openai_bridge/lean/OAI/Bridge/{WilsonPencil,LeeYangPrimes,PhotonRenorm,GraphRH}.lean`,
byte-identical to OpenAI's live files at d95f025cd (`cmp`, 2026-10-27; also `CMWindow.lean`). Each read end to end.

## 1. Stage 1 (run in OpenAI's built tree, read-only)

`scripts/extract_decl_graph.lean` with the EDIT lines `import OAI.Bridge.WilsonPencil`, `import OAI.Bridge.GraphRH` and
prefix `OAI`, run as `lake +leanprover/lean4:v4.34.1 -d <openai-math/lean> env lean stage1.lean` from the session scratchpad
(`unit7/run/decl_graph.jsonl`, 41,457 declarations; nothing written in OpenAI's tree); a used-modules pass (Mathlib modules
of each constant's type/value constants) beside it (`unit7/run/used_mods.jsonl`). Closure of the requested declarations
(type + value dependencies, spanless rows dropped):

| module | kind | declaration | lines | statement uses | proof uses (project) |
|---|---|---|---|---|---|
| PhotonRenorm | def | `heckePoly` | 46–48 | | |
| PhotonRenorm | thm | `quad_ne_zero` | 50–70 | | |
| PhotonRenorm | thm | `heckePoly_ne_zero` | 72–85 | heckePoly | quad_ne_zero |
| PhotonRenorm | def | `photonPoly` | 119–120 | | heckePoly |
| PhotonRenorm | thm | `photonPoly_eq` | 122–125 | photonPoly | |
| GraphRH | thm | `deligne_sq_le` | 30–40 | Level, lam, ι | Level.deligne |
| LeeYangPrimes | def | `LeeYang` | 44–46 | | |
| LeeYangPrimes | thm | `site` | 48–52 | | quad_ne_zero |
| LeeYangPrimes | thm | `prod_sites` | 54–64 | LeeYang | site |
| LeeYangPrimes | def | `fugacity` | 66–67 | | |
| LeeYangPrimes | thm | `norm_fugacity` | 69–73 | fugacity | |
| LeeYangPrimes | thm | `norm_fugacity_lt_one` | 75–77 | fugacity | norm_fugacity |
| LeeYangPrimes | thm | `site_eq_heckePoly` | 79–100 | fugacity, heckePoly | |
| LeeYangPrimes | thm | `euler_sites_nonzero` | 102–125 | heckePoly | prod_sites, norm_fugacity_lt_one, site_eq_heckePoly, LeeYang, fugacity |
| LeeYangPrimes | thm | `level_sites_nonzero` | 129–134 | Level, lam, ι, heckePoly | deligne_sq_le, euler_sites_nonzero |
| LeeYangPrimes | thm | `level_euler_sites_nonzero` | 136–140 | Level, fin, lam, ι, heckePoly | level_sites_nonzero |
| WilsonPencil | def | `pencil` | 37–38 | | |
| WilsonPencil | thm | `kernel_minus`, `kernel_plus` | 40–46 | pencil | |
| WilsonPencil | thm | `pencil_eq_heckePoly` | 48–50 | pencil, heckePoly | |
| WilsonPencil | thm | `pencil_massless` | 52–55 | pencil | |
| WilsonPencil | thm | `pencil_massless_photonPoly` | 57–60 | pencil, photonPoly | pencil_massless, photonPoly_eq |
| WilsonPencil | def | `T`, `M` | 62–66 | | |
| WilsonPencil | thm | `transfer_metric` | 68–72 | T, M | |
| WilsonPencil | thm | `det_metric` | 74–75 | M | |
| WilsonPencil | thm | `ramanujan_of_metric` | 77–81 | M, heckePoly | det_metric, heckePoly_ne_zero |
| WilsonPencil | thm | `photon_metric_indefinite` | 83–85 | M | det_metric |

No definition cites a theorem (`heckePoly`, `photonPoly`, `LeeYang`, `fugacity`, `pencil`, `T`, `M`: value dependencies are
defs only), so rule J2 is not engaged. `CMWindow.Level`: OpenAI's structure (CMWindow.lean:41–56, `Level`, `coeff`) is the
same text as rh-lean's frozen `Definitions/Def_RH_CMWindow_Level.lean` (brandt `Level.lean` @ 677706748) except the field
name `ι`, which rh-lean's bundle spells `iota` (the unit-2 ASCII rename). So `level_sites_nonzero` and
`level_euler_sites_nonzero` are kept, against the frozen bundle, with the reference `L.ι` → `L.iota` (a recorded field
rename in `units/unit7.json`). No new Level bundle.

## 2. Bundles (new; one per concept)

| bundle | names | source |
|---|---|---|
| `Def_RH_PhotonRenorm_HeckePoly` | `heckePoly`, `photonPoly` | PhotonRenorm |
| `Def_RH_LeeYangPrimes_Sites` | `LeeYang`, `fugacity` | LeeYangPrimes |
| `Def_RH_WilsonPencil_Pencil` | `pencil`, `T`, `M` | WilsonPencil |
| (existing, frozen) `Def_RH_CMWindow_Level` | `Level`, `coeff` | imported, not regenerated |

## 3. Nodes (21, tier Theorem; names `OAI.Bridge.` → `RH.`), by level of the node graph

Every kept theorem is a node (the smallest form: no inline helpers). `GraphRH.deligne_sq_le` (11 lines, needed by
`level_sites_nonzero`) is a node too, under the unit-4 node rule (≥ 10 lines).

| N | node | level | node deps |
|---|---|---|---|
| 1 | `RH.PhotonRenorm.quad_ne_zero` | 0 | |
| 2 | `RH.PhotonRenorm.photonPoly_eq` | 0 | |
| 3 | `RH.GraphRH.deligne_sq_le` | 0 | |
| 4 | `RH.LeeYangPrimes.norm_fugacity` | 0 | |
| 5 | `RH.LeeYangPrimes.site_eq_heckePoly` | 0 | |
| 6 | `RH.WilsonPencil.kernel_minus` | 0 | |
| 7 | `RH.WilsonPencil.kernel_plus` | 0 | |
| 8 | `RH.WilsonPencil.pencil_eq_heckePoly` | 0 | |
| 9 | `RH.WilsonPencil.pencil_massless` | 0 | |
| 10 | `RH.WilsonPencil.transfer_metric` | 0 | |
| 11 | `RH.WilsonPencil.det_metric` | 0 | |
| 12 | `RH.PhotonRenorm.heckePoly_ne_zero` | 1 | 1 |
| 13 | `RH.LeeYangPrimes.site` | 1 | 1 |
| 14 | `RH.LeeYangPrimes.norm_fugacity_lt_one` | 1 | 4 |
| 15 | `RH.WilsonPencil.pencil_massless_photonPoly` | 1 | 9, 2 |
| 16 | `RH.WilsonPencil.photon_metric_indefinite` | 1 | 11 |
| 17 | `RH.WilsonPencil.ramanujan_of_metric` | 2 | 11, 12 |
| 18 | `RH.LeeYangPrimes.prod_sites` | 2 | 13 |
| 19 | `RH.LeeYangPrimes.euler_sites_nonzero` | 3 | 18, 14, 5 |
| 20 | `RH.LeeYangPrimes.level_sites_nonzero` | 4 | 3, 19 |
| 21 | `RH.LeeYangPrimes.level_euler_sites_nonzero` | 5 | 20 |

No statement cites a theorem (no Thm → Thm imports). One wave.

## 4. Set aside, and why

- `LeeYangPrimes` section `Tail` (`TailSubordinate`, `riemannHypothesis_of_tailSubordinate`): excluded by Tom; the
  root-facing route, J2 round 5 (unit-4 tail plan §4).
- `PhotonRenorm` beyond the four pieces: `E`, `E_ne_zero`, `E_zero`, `heckePoly_differentiable`, `E_differentiable`,
  `heckePoly_two/three`, `ward*`, `E_eq_photon_div_ward`, `Lstar`, `RenormalizedTower` and its theorems,
  `renormalizedTower_exists` (a `sorry` in the source): not used by the kept declarations.
- `GraphRH.level_cusp_heckePoly_ne_zero`, `level_graphRH`: not used by the kept declarations.
- `CMWindow` beyond `Level`/`coeff` (already frozen in rh-lean): not used.

## 5. Generator

`scripts/pipeline/gen.py` gets a self-contained `"source_kind": "oai"` block (unit 6's p2m block as template; the brandt
and p2m paths untouched), driven by `scripts/pipeline/units/unit7.json`: module skeleton per file (wrapper `namespace OAI` →
`namespace RH`, `Bridge.` dropped from namespace/end/open lines, open tokens naming project namespaces absent from the
file's imports dropped), Stage 2 reference ranges rewritten (`OAI.Bridge.` → `RH.`, the field rename `ι` → `iota`), module
docstrings, `/-! -/` section comments and `#print axioms` lines dropped, Mathlib imports computed from the used-modules pass
and filtered to the pin, `@[blueprint]` before each statement, header `-- GENERATED from openai-math/lean/OAI/Bridge/<M>.lean
@ d95f025cd`.

## 6. The 0-difference check (gen.py before/after the oai block)

The change is a pure insertion (271 lines, `git diff` has no deleted line): the usage docstring gains two lines and the
`"source_kind": "oai"` block sits between the p2m block's `sys.exit(0)` and the brandt path, guarded by the config's
`source_kind` (no unit 2/3/6 config has `oai`) and ending in `sys.exit(0)`. Run: `gen.py` at HEAD (`git show HEAD:…`) and
the new `gen.py`, each in its own scratch copy of `Theorems/ Definitions/ Solutions/ scripts/pipeline/units/` (`.lake`
symlinked for the pin check), on the Stage 1/2 data kept from the original runs, with `--only-new --solutions`:

| run | inputs | old vs new: stdout | old vs new: every file in the tree | new vs committed |
|---|---|---|---|---|
| unit 2 | `--units unit2`, brandt_bridge `git archive 677706748`, scratch `unit2/` | identical | identical | 51 written solutions differ in the header only (the committed unit-2 files predate the `-- Generator:` line) plus 1 beyond the header (`S_RH_CMStrip_StripLevel_F_differentiableOn`: a unit-2-only run inlines helpers that unit 3 later promoted to nodes; the committed file is the units 2+3 output; the old generator gives the same bytes); 0 Theorems/Definitions differ |
| units 2+3 | `--units unit2,unit3`, brandt_bridge `git archive 406163015`, scratch `unit3/` | identical | identical | 126 written solutions differ only in the `-- Generator:` header line (committed with `--wave N`); 15 Theorems/Definitions "kept although regeneration differs" (pre-existing, same with the old generator) |
| unit 6 | `--units unit6` (p2m), `intake/processed/prove2me/bessel`, scratch `bessel/stage/` | identical | identical | 0 files differ (byte-identical) |

So the generator change moves nothing: every output of units 2, 3, 6 is byte-identical before and after it. The
differences against the committed tree are the generator's pre-existing header/wave drift, reproduced bit for bit by the
old generator; no committed file was touched. Scripts and outputs: session scratchpad `unit7/zerodiff/`.

Re-run after the step-3 repairs inside the oai block (an `open` continued on indented lines is joined; the source pin's
`Mathlib.Basic.*` module names translated to `Mathlib.Data.*` as on the brandt path; `extra_imports` for bundles): units 2,
2+3, 6 again byte-identical old vs new (stdout and trees).

## 7. Statements generated (step 3)

`scripts/pipeline/gen.py <scratch>/unit7/run intake/raw/openai_bridge/lean . d95f025cd --units unit7 --only-new`: 3 bundles
+ 21 stubs, all new. One recorded repair: `extra_imports` `Mathlib.LinearAlgebra.Matrix.Notation` for
`Def_RH_WilsonPencil_Pencil` (the `!![…]` notation is syntax; the used-modules pass cannot see it; first build failed with
"unexpected token ';'"). Two source-pin modules have no counterpart at the pin and are dropped (`Mathlib.Algebra.Group.
{DivInvMonoid, Monoid}`, foundational). `lake build` of the 24 new modules: "Build completed successfully (2084 jobs)."


## 8. Gate B dry run (2026-10-27; nothing committed but this section)

`scripts/pipeline/gen.py <scratch>/unit7/run intake/raw/openai_bridge/lean . d95f025cd --units unit7 --solutions` wrote the 21
solutions into the tree (each the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_<id>.solution`; node
dependencies imported as their Theorems/ stubs; no inline helper; Mathlib imports targeted; no option line, no `import Mathlib`;
Theorems/ and Definitions/ untouched: "existing files kept although regeneration differs: 0"). `mathlib_renames` hits: 0;
`proof_patches`: none needed. `lake build` of the 21 solution modules: **"Build completed successfully (2104 jobs)."** at the
default budget, first time. Scratch check file (`#p2m_type_eq <statement> P2MW.S_<id>.solution` and `#print axioms` per node,
`lake env lean`, exit 0): `#p2m_type_eq` 21/21. No closing line was written. The generated files were then removed
(`git clean -f` of exactly `Solutions/S_RH_{PhotonRenorm,GraphRH,LeeYangPrimes,WilsonPencil}_*.lean`; copies in the session
scratchpad `unit7/dry_solutions/`, log `unit7/gateB_build.log`, check `unit7/check.lean`, `check.out`), so no Solution is on
this branch.

| N | node | level | build | `#p2m_type_eq` | `#print axioms` of the solution (before closing lines) |
|---|---|---|---|---|---|
| 1 | `RH.PhotonRenorm.quad_ne_zero` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 2 | `RH.PhotonRenorm.photonPoly_eq` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 3 | `RH.GraphRH.deligne_sq_le` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 4 | `RH.LeeYangPrimes.norm_fugacity` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 5 | `RH.LeeYangPrimes.site_eq_heckePoly` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 6 | `RH.WilsonPencil.kernel_minus` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 7 | `RH.WilsonPencil.kernel_plus` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 8 | `RH.WilsonPencil.pencil_eq_heckePoly` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 9 | `RH.WilsonPencil.pencil_massless` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 10 | `RH.WilsonPencil.transfer_metric` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 11 | `RH.WilsonPencil.det_metric` | 0 | builds at default budget | ok | `[propext, Classical.choice, Quot.sound]` |
| 12 | `RH.PhotonRenorm.heckePoly_ne_zero` | 1 | builds at default budget | ok | `[propext, sorryAx, Classical.choice, Quot.sound]` (through the open unit-7 stubs it imports: `quad_ne_zero`) |
| 13 | `RH.LeeYangPrimes.site` | 1 | builds at default budget | ok | `[propext, sorryAx, Classical.choice, Quot.sound]` (through the open unit-7 stubs it imports: `quad_ne_zero`) |
| 14 | `RH.LeeYangPrimes.norm_fugacity_lt_one` | 1 | builds at default budget | ok | `[propext, sorryAx, Classical.choice, Quot.sound]` (through the open unit-7 stubs it imports: `norm_fugacity`) |
| 15 | `RH.WilsonPencil.pencil_massless_photonPoly` | 1 | builds at default budget | ok | `[propext, sorryAx, Classical.choice, Quot.sound]` (through the open unit-7 stubs it imports: `pencil_massless`, `photonPoly_eq`) |
| 16 | `RH.WilsonPencil.photon_metric_indefinite` | 1 | builds at default budget | ok | `[propext, sorryAx, Classical.choice, Quot.sound]` (through the open unit-7 stubs it imports: `det_metric`) |
| 17 | `RH.WilsonPencil.ramanujan_of_metric` | 2 | builds at default budget | ok | `[propext, sorryAx, Classical.choice, Quot.sound]` (through the open unit-7 stubs it imports: `det_metric`, `heckePoly_ne_zero`) |
| 18 | `RH.LeeYangPrimes.prod_sites` | 2 | builds at default budget | ok | `[propext, sorryAx, Classical.choice, Quot.sound]` (through the open unit-7 stubs it imports: `site`) |
| 19 | `RH.LeeYangPrimes.euler_sites_nonzero` | 3 | builds at default budget | ok | `[propext, sorryAx, Classical.choice, Quot.sound]` (through the open unit-7 stubs it imports: `prod_sites`, `norm_fugacity_lt_one`, `site_eq_heckePoly`) |
| 20 | `RH.LeeYangPrimes.level_sites_nonzero` | 4 | builds at default budget | ok | `[propext, sorryAx, Classical.choice, Quot.sound]` (through the open unit-7 stubs it imports: `deligne_sq_le`, `euler_sites_nonzero`) |
| 21 | `RH.LeeYangPrimes.level_euler_sites_nonzero` | 5 | builds at default budget | ok | `[propext, sorryAx, Classical.choice, Quot.sound]` (through the open unit-7 stubs it imports: `level_sites_nonzero`) |

Summary: **21/21 build at the default budget; no recorded `proof_patch`, no budget raise for Tom, no other failure.** The 10
`sorryAx` entries are the reductions to still-open unit-7 statements; after Gate A, closing the stubs in level order 0 → 5
(as unit 6 did) should leave all 21 at the three standard axioms. `units/unit7.json` unchanged by the dry run.
