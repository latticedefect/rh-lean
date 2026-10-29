# Unit 8, the rest of brandt_bridge: Gate A plan

**Gate A plan. Nothing frozen until Tom confirms and the blind read-back is done.** Date 2026-10-29. Planner: Claude Opus.
Branch `replan/unit8-brandt` from main 37c2bd3. Tom: "do it"; then "the whole point was to bring it all together … you
don't need 4.34, just use what we are pinned to"; "why not just copy it in and test and then fill errors". One unit, no
waves, all 24 remaining files of `intake/raw/brandt_bridge` (the 23 modules of `BrandtBridge/` plus the root
`BrandtBridge.lean`), including the six that the first brief excluded.

## 1. Build at our pin

**What was built.** The whole brandt_bridge source tree at new-physics 406163015 (`git archive 406163015 brandt_bridge`;
byte-identical to `intake/raw/brandt_bridge` for the 23 raw modules and to `intake/processed/brandt_bridge` for the 9
processed ones, `diff -rq`), copied as-is into the session scratchpad `unit8/src/` with a scratch `lakefile.lean` (one
`lean_lib BrandtBridge`, `require mathlib @ 0df444a`), this repository's `lean-toolchain` (v4.33.1) and
`lake-manifest.json`, and `.lake/packages` symlinked to this repository's (no download, no install). `lake build
BrandtBridge` compiles all 32 modules plus the root: the 23 raw ones need the 9 processed ones as imports. Nothing in
the source's own `.lake` (v4.34.1) was used.

**Result.** First build (`unit8/pin_build1.log`): 29 modules built as-is, 2 failed (ArgumentPrinciple, FreeItems), and
the modules importing ArgumentPrinciple were not attempted. After the fixes below (`unit8/pin_build2.log`): **"Build
completed successfully (8739 jobs)."** — all 32 modules and the root at Lean v4.33.1 / Mathlib 0df444a.

**Built as-is (29 + root):** BrandtProbe, BrandtTower, DualConductor, ForwardZeros, HermiteBiehler, Hurwitz,
KreinLanger, LeftEdge, LevelExplicit, LevelFull, LocalWeil, PencilGaps, PhotonRenorm, PhotonSector, ScatteringChannel,
Spectral, SymmetricLevels, TowerEvolution, WeilParity, WeilWindow, Window (the 21 raw modules other than FreeItems and
LevelExplicitEdges), and the processed Level, LevelLogDeriv, PontryaginPencil, StripLevel, StripRow, StripTendsto,
Target, Theta. (LeftEdge, LevelExplicit, LevelLogDeriv and the other importers of ArgumentPrinciple compiled unchanged
once ArgumentPrinciple was fixed.)

**Fixed (3 modules, 18 edits).** Every fix is a repair already recorded in `scripts/pipeline/units/unit3.json`
(`mathlib_renames`, `proof_patches`, each compiled at 0df444a when unit 3 recorded it), applied mechanically to the
scratch copy by `unit8/fix.py`; no new repair was needed. LevelExplicitEdges was blocked in the first build; compiled
pristine against the fixed imports it fails with exactly the errors these fixes remove (`unit8/probe/`: lines 199, 297
`logDeriv_fun_mul`, 223 `logDeriv_neg`, and the dependent unsolved goals).

| file:line (pristine) | error at 0df444a | fix |
|---|---|---|
| ArgumentPrinciple:326 | unknown identifier `logDeriv_fun_prod` | rename → `logDeriv_prod` |
| ArgumentPrinciple:324–325 | `rewrite` failed (Pi-form `show … from rfl`), `fun_prop` failure, type mismatch | proof patch `logDeriv_mul_fun_form`: the two-line Pi-form rewrite dropped (the pin's `logDeriv_mul` is the fun-form) |
| ArgumentPrinciple:416 | unknown identifier `eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE` | rename → `mem_codiscreteWithin_iff_forall_mem_nhdsNE` |
| ArgumentPrinciple:419 | (after the rename) membership form, not an implication | proof patch `codiscrete_mem_form`: `simpa using hy1 hy2` → `exact hy1.resolve_right (fun h => h hy2)` |
| FreeItems:680, 691 | unknown identifier `logDeriv_fun_comp` | rename → `logDeriv_comp` |
| FreeItems:680, 691 | (after the rename) `logDeriv_comp` is stated for `f ∘ g` | proof patches `logDeriv_comp_show_Gamma`, `logDeriv_comp_show_R`: one `show logDeriv (… ∘ HSub.hSub 2) s = _` line before each `rw` |
| FreeItems:697, 701, 704 | unknown identifier `logDeriv_fun_mul` | rename → `logDeriv_mul` |
| FreeItems:632 | unsolved goals (consequence of the above) | none of its own |
| LevelExplicitEdges:199, 201, 297, 299 | unknown identifier `logDeriv_fun_mul` | rename → `logDeriv_mul` |
| LevelExplicitEdges:223 | unknown identifier `logDeriv_neg` | local lemma `logDeriv_neg_local` (the source Mathlib's lemma over ℂ, `private`, 2 lines) inserted before `logDeriv_Lam_left_swap` |
| LevelExplicitEdges:224 | unknown identifier `logDeriv_fun_comp`; then the `f ∘ g` form | rename → `logDeriv_comp`; proof patch `logDeriv_comp_show` |

Line counts change in the fixed copies (ArgumentPrinciple −2, LevelExplicitEdges +3, FreeItems +2), so Stage 1/2 below
are run on the fixed tree and the fixed tree is the pipeline's source; the generated headers keep citing
`new-physics/brandt_bridge … @ 406163015`, and this table is the record of the difference.

**Still failing: none.**

**`sorry` at our pin (warnings, as in the source):** exactly three declarations, `PhotonSector.photonTower_exists`
(PhotonSector:405), `PhotonRenorm.renormalizedTower_exists` (PhotonRenorm:229), and one in SymmetricLevels (line 136).
BrandtProbe, BrandtTower and PencilGaps contain no `sorry` in code; the word occurs only in their docstrings (BrandtProbe:21,
BrandtTower:32, 542 name `cusp_bound_zero_index` as "a named sorry" of an earlier version; PencilGaps:17 says "Nothing is
`sorry`'d").
