> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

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

**Pipeline fixes after the build (PhotonSector, 11 edits, line count unchanged).** The scoped notation
`@[inherit_doc] scoped notation "χ₋₃" => chiNeg3` (PhotonSector:235) is not a declaration, so Stage 2 gives it no fact and
no bundle can carry it, while the skeleton copies it into every PhotonSector-derived file (first trial build of a bundle:
"Unknown constant `chiNeg3`"). Fix: its 10 code uses (PhotonSector:237, 242, 250, 257, 261, 266, 271, 278, 292, 293; never inside backticks or comments) spelled `chiNeg3`, and line 235 blanked. Rebuilt: "Build completed
successfully (8739 jobs)."; Stage 1/2 re-run (914 declarations: the notation's row is gone). Full list with lines:
`unit8/fixlog.json` (29 entries).

**Still failing: none.**

**`sorry` at our pin (warnings, as in the source):** exactly three declarations, `PhotonSector.photonTower_exists`
(PhotonSector:405), `PhotonRenorm.renormalizedTower_exists` (PhotonRenorm:229), and one in SymmetricLevels (line 136).
BrandtProbe, BrandtTower and PencilGaps contain no `sorry` in code; the word occurs only in their docstrings (BrandtProbe:21,
BrandtTower:32, 542 name `cusp_bound_zero_index` as "a named sorry" of an earlier version; PencilGaps:17 says "Nothing is
`sorry`'d").

## 2. The decision: what unit 8 connects to

**Scope.** Every declaration of the 23 raw modules that is not yet in the repository, after the build at our pin
(§1). Per file (Stage 1 graph at the pin, `unit8/runpin/decl_graph.jsonl`, 914 declarations; compiler auxiliaries dropped):
*ported* = a `dag/transfer.yaml` row (not re-frozen); *inlined* = already carried as a private helper inside a sealed
solution (consumed, unit 3 rule; not re-frozen); *bundled* = a definition, or a structure field, in an existing or new
Def bundle; *nodes* = new statements of this Gate A (wave 1 in `units/unit8.json`); *J2* = statements deferred only by
rule J2(i) (§6); *open* = frozen open statements whose source proof uses a source `sorry` (§5); *reused* / *set aside*: §7.

| file | ported | inlined | new bundles (defs) | nodes | of which open | J2-deferred | reused | set aside |
|---|---|---|---|---|---|---|---|---|
| BrandtProbe | 5 | 0 | 3 (3) | 8 | 0 | 0 | 0 | 0 |
| BrandtTower | 38 | 11 | 0 (0) | 9 | 0 | 0 | 0 | 0 |
| DualConductor | 6 | 6 | 0 (0) | 2 | 0 | 0 | 0 | 0 |
| ForwardZeros | 2 | 3 | 0 (0) | 2 | 0 | 0 | 0 | 1 |
| FreeItems | 1 | 0 | 2 (2) | 26 | 0 | 0 | 0 | 0 |
| HermiteBiehler | 0 | 0 | 1 (2) | 5 | 0 | 0 | 0 | 0 |
| Hurwitz | 2 | 0 | 0 (0) | 4 | 0 | 0 | 0 | 0 |
| KreinLanger | 16 | 1 | 3 (4) | 12 | 0 | 21 | 0 | 0 |
| LeftEdge | 10 | 7 | 0 (0) | 1 | 0 | 0 | 0 | 0 |
| LevelExplicit | 20 | 7 | 0 (0) | 2 | 0 | 0 | 0 | 0 |
| LevelExplicitEdges | 13 | 7 | 0 (0) | 4 | 0 | 0 | 0 | 0 |
| LevelFull | 5 | 9 | 0 (0) | 2 | 0 | 0 | 0 | 0 |
| LocalWeil | 10 | 13 | 2 (3) | 5 | 0 | 0 | 0 | 0 |
| PencilGaps | 4 | 3 | 1 (1) | 13 | 0 | 0 | 0 | 0 |
| PhotonRenorm | 0 | 0 | 6 (10) | 12 | 1 | 1 | 3 | 0 |
| PhotonSector | 0 | 0 | 4 (12) | 23 | 1 | 0 | 0 | 1 |
| ScatteringChannel | 0 | 0 | 1 (2) | 10 | 0 | 0 | 0 | 0 |
| Spectral | 4 | 1 | 0 (0) | 2 | 0 | 0 | 0 | 0 |
| SymmetricLevels | 0 | 0 | 2 (5) | 5 | 1 | 1 | 0 | 1 |
| TowerEvolution | 0 | 0 | 2 (4) | 3 | 0 | 0 | 0 | 0 |
| WeilParity | 0 | 0 | 6 (15) | 37 | 0 | 0 | 0 | 0 |
| WeilWindow | 4 | 0 | 4 (6) | 3 | 0 | 0 | 0 | 0 |
| Window | 0 | 5 | 0 (0) | 1 | 0 | 0 | 0 | 0 |
| **total** | 140 | 73 | 31 new + 5 J2 + 1 reused | **191** | 3 | 23 | 3 | 3 |

**What it connects to (honestly).** Nothing in unit 8 is in the import closure of the root
`RH.riemann_hypothesis`, whose reduction (unit 1) is frozen: `FinalCheck` is unaffected either way.
- **The L(η) component** (units 2, 3): Level*/LeftEdge/DualConductor/LevelExplicit*/ForwardZeros/HermiteBiehler/LevelFull/
  Spectral/Window/BrandtTower/BrandtProbe/PencilGaps/LocalWeil/KreinLanger/TowerEvolution/ScatteringChannel/WeilWindow
  statements are about an abstract `StripTarget`/`StripLevel`/`BrandtTower`/`Level` (unit 2 §0: these prove things for
  L(η), not ζ; no `StripTarget` has `L = ζ`). They extend the second component below the sealed unit 2/3 nodes.
- **The ζ Weil-form component** (new): `WeilParity` defines the Weil distribution of ζ's prime side (von Mangoldt comb,
  pole terms, `Re ψ(¼ + ir/2)`) and proves its parity split; `FreeItems`' digamma series and archimedean bounds feed it.
- **Statements that conclude Mathlib's `RiemannHypothesis`** (6 frozen here, all conditional): `WeilParity.riemannHypothesis_of_sectors`
  (hypotheses `WeilCriterion` := Weil positivity → RH, and both sector positivities: RH-strength),
  `PencilGaps.riemannHypothesis_of_eichlerGram_sectors` (same, with Gram realisations), `Hurwitz.riemannHypothesis_of_zeroFree_limit`
  (a zero-free locally uniform approximation of an L vanishing at ζ's zeros), `PhotonSector.riemannHypothesis_of_photonTower`
  (a locally zero-free `PhotonTower`), `PhotonRenorm.riemannHypothesis_of_renormalized`, `SymmetricLevels.riemannHypothesis_of_symmetricLevels`
  (a `SymmetricLevelTower`, whose existence is the open `symmetricLevelTower_exists`). Each is a reduction to an input
  that nothing proves; none touches the root node. Wiring any of them under the root would be a change of the root's frozen
  reduction, a separate Gate A for Tom. **The two that restate the root are set aside** (§7).
- **ζ-facing definitions**: `PhotonSector.Leta0 s = riemannZeta s * L(χ₋₃, s)`, `regularizedL`, `photon_LSeries`
  (`Σσ₁(n)n^{-s} = ζ(s)ζ(s−1)`); `ScatteringChannel` is elementary algebra on Γ₀(p) scattering phases (no L-function).

## 3. Def bundles (one per concept; new)

| bundle | module | definitions | status |
|---|---|---|---|
| `Def_RH_WeilParity_Weil` | WeilParity | `poleTerm`, `primeTerm`, `digammaC`, `cosTransform`, `archWeight`, `archTerm`, `weil` | new, this Gate A |
| `Def_RH_WeilParity_Conv` | WeilParity | `conv` | new, this Gate A |
| `Def_RH_WeilParity_ParityZ` | WeilParity | `parityZ` | new, this Gate A |
| `Def_RH_WeilParity_Sectors` | WeilParity | `IsTest`, `WeilPositive`, `EvenSectorPositive`, `OddSectorPositive` | new, this Gate A |
| `Def_RH_WeilParity_WeilCriterion` | WeilParity | `WeilCriterion` | new, this Gate A |
| `Def_RH_WeilParity_ArchIntegrable` | WeilParity | `ArchIntegrable` | new, this Gate A |
| `Def_RH_WeilWindow_WeilOf` | WeilWindow | `primeTermOf`, `archTermOf`, `weilOf` | new, this Gate A |
| `Def_RH_WeilWindow_WeilCriterionOf` | WeilWindow | `WeilCriterionOf` | new, this Gate A |
| `Def_RH_WeilWindow_WindowPositive` | WeilWindow | `WindowPositive` | new, this Gate A |
| `Def_RH_WeilWindow_RowCoeff` | WeilWindow | `rowCoeff` | new, this Gate A |
| `Def_RH_DigammaSeries_LogGammaSeq` | FreeItems | `logGammaSeq` | new, this Gate A |
| `Def_RH_Ostmann_DensityDigammaTerm` | FreeItems | `densityDigammaTerm` | new, this Gate A |
| `Def_RH_CMStrip_HBDominant` | HermiteBiehler | `HBDominant`, `HBDominantOn` | new, this Gate A |
| `Def_RH_BrandtProbe_ShortSum` | BrandtProbe | `shortSum` | new, this Gate A |
| `Def_RH_BrandtProbe_RowSieve` | BrandtProbe | `RowSieve` | new, this Gate A |
| `Def_RH_BrandtProbe_ProbeClauses` | BrandtProbe | `ProbeClauses` | new, this Gate A |
| `Def_RH_HilbertPolya_Tower` | TowerEvolution | `Tower`, `evolution` | new, this Gate A |
| `Def_RH_HilbertPolya_LemmaA` | TowerEvolution | `LemmaA` | new, this Gate A |
| `Def_RH_KreinLanger_OpM` | KreinLanger | `opM` | new, this Gate A |
| `Def_RH_KreinLanger_HamTower` | KreinLanger | `hamTower` | **deferred by J2(i)** (§6) |
| `Def_RH_KreinLanger_Flow` | KreinLanger | `flow`, `flowV` | **deferred by J2(i)** (§6) |
| `Def_RH_LocalWeil_OddWindowPositive` | LocalWeil | `OddWindowPositive` | new, this Gate A |
| `Def_RH_LocalWeil_FrickeParityGram` | LocalWeil | `orbitVec`, `FrickeParityGram` | new, this Gate A |
| `Def_RH_PencilGaps_BrandtTower` | PencilGaps | `brandtTower` | new, this Gate A |
| `Def_RH_ScatteringChannel_Delta` | ScatteringChannel | `Dscat`, `delta` | new, this Gate A |
| `Def_RH_PhotonSector_Leta0` | PhotonSector | `chiNeg3`, `Leta0`, `regularizedL` | new, this Gate A |
| `Def_RH_DualCancel_Coeffs` | PhotonSector | `mainCoeff`, `dualCoeff`, `A`, `B` | new, this Gate A |
| `Def_RH_PhotonSector_PhotonTower` | PhotonSector | `U`, `PhotonTower`, `LocallyZeroFree` | new, this Gate A |
| `Def_RH_PhotonSector_PhotonTowerConst` | PhotonSector | `const` | **deferred by J2(i)** (§6) |
| `Def_RH_PhotonRenorm_HeckePoly` | PhotonRenorm | `heckePoly`, `photonPoly` | reused: the frozen unit-7 bundle (identical definitions; regeneration differs only in imports and comments) |
| `Def_RH_PhotonRenorm_E` | PhotonRenorm | `E` | new, this Gate A |
| `Def_RH_PhotonRenorm_Ward` | PhotonRenorm | `ward` | new, this Gate A |
| `Def_RH_PhotonRenorm_Lstar` | PhotonRenorm | `Lstar` | new, this Gate A |
| `Def_RH_PhotonRenorm_RenormalizedTower` | PhotonRenorm | `RenormalizedTower`, `LocallyZeroFree` | new, this Gate A |
| `Def_RH_PhotonRenorm_ToPhotonTower` | PhotonRenorm | `toPhotonTower` | **deferred by J2(i)** (§6) |
| `Def_RH_SymmetricLevels_SymmetricLevelTower` | SymmetricLevels | `SymmetricLevelTower` | new, this Gate A |
| `Def_RH_SymmetricLevels_ToPhotonTower` | SymmetricLevels | `toPhotonTower` | **deferred by J2(i)** (§6) |

Structure fields (theorem- or def-kind projections such as `HilbertPolya.Tower.selfAdjoint`, `PhotonTower.Φ`,
`SymmetricLevelTower.Ξ`) travel with their structure's bundle and are not nodes. Order inside a module matters (a bundle
imports the earlier bundles of its module): `Def_RH_PhotonSector_Leta0` (with `chiNeg3`) precedes `Def_RH_DualCancel_Coeffs`
so that the module's `open … ArithmeticFunction` line resolves (first trial build: "unknown namespace `ArithmeticFunction`").

## 4. Nodes (all tier Theorem), by level

Names: `BrandtBridge.Bridge.` / `BrandtBridge.` → `RH.`; id = name with dots → underscores. Two renames (`decl_renames`): `CMStrip.window_le_N₀` → `RH.CMStrip.window_le_N0` (subscript), `DigammaSeries.norm_inv_add_one_sub_inv_le'` → `RH.DigammaSeries.norm_inv_add_one_sub_inv_le_linear` (prime; its bound is the linear-decay one). Every kept theorem is a node (unit 7 rule: no inline helpers among new material). Deps = unit-8 node numbers (Stage 1 type/value deps + Stage 2 refs). Statements are quoted in Appendix A, binders and conclusion unchanged.

| N | node | source (fixed tree lines) | level | deps | note |
|---|---|---|---|---|---|
| 1 | `RH.BrandtProbe.rows_short_sum_of_sieve` | BrandtProbe:145–157 | 0 |  |  |
| 2 | `RH.BrandtProbe.row_mellin_eq_completed` | BrandtProbe:200–207 | 0 |  |  |
| 3 | `RH.BrandtTower.ip_self_eq_re` | BrandtTower:117–123 | 0 |  |  |
| 4 | `RH.BrandtTower.ip_mulVec_photon` | BrandtTower:169–172 | 0 |  |  |
| 5 | `RH.BrandtTower.cusp_bound_all_pos` | BrandtTower:523–532 | 0 |  |  |
| 6 | `RH.CMStrip.gamma_pair_shift` | DualConductor:109–114 | 0 |  |  |
| 7 | `RH.CMStrip.window_le_N0` | DualConductor:116–119 | 0 |  |  |
| 8 | `RH.CMStrip.strip_limit_of_zeros` | ForwardZeros:49–71 | 0 |  |  |
| 9 | `RH.CMStrip.strip_zeroFree_iff` | ForwardZeros:176–184 | 0 |  |  |
| 10 | `RH.DigammaSeries.norm_natCast_add_one` | FreeItems:41–45 | 0 |  |  |
| 11 | `RH.DigammaSeries.sum_inv_natCast_add_one` | FreeItems:47–52 | 0 |  |  |
| 12 | `RH.DigammaSeries.sum_inv_natCast_add_one_real` | FreeItems:54–59 | 0 |  |  |
| 13 | `RH.DigammaSeries.inv_add_one_sub_inv_eq` | FreeItems:61–66 | 0 |  |  |
| 14 | `RH.DigammaSeries.summable_one_div_natCast_add_one_sq` | FreeItems:115–119 | 0 |  |  |
| 15 | `RH.DigammaSeries.hasSum_sub_succ_of_tendsto_zero` | FreeItems:121–132 | 0 |  |  |
| 16 | `RH.DigammaSeries.logGammaSeq_succ_sub` | FreeItems:198–232 | 0 |  |  |
| 17 | `RH.DigammaSeries.exp_logGammaSeq` | FreeItems:314–330 | 0 |  |  |
| 18 | `RH.FreeItems.cosTransform_eq_fourier` | FreeItems:720–748 | 0 |  |  |
| 19 | `RH.FreeItems.archWeight_eq_digamma` | FreeItems:803–805 | 0 |  |  |
| 20 | `RH.FreeItems.continuous_archWeight` | FreeItems:829–848 | 0 |  |  |
| 21 | `RH.FreeItems.integrable_of_bounds` | FreeItems:860–882 | 0 |  |  |
| 22 | `RH.CMStrip.StripLevel.completed_ne_zero_of_lt` | HermiteBiehler:58–63 | 0 |  |  |
| 23 | `RH.Hurwitz.hurwitz_ne_zero` | Hurwitz:103–174 | 0 |  |  |
| 24 | `RH.Hurwitz.ne_zero_of_locally_zeroFree_limit` | Hurwitz:188–198 | 0 |  |  |
| 25 | `RH.KreinLanger.W_sq` | KreinLanger:116–116 | 0 |  |  |
| 26 | `RH.KreinLanger.W_ip_isometry` | KreinLanger:118–120 | 0 |  |  |
| 27 | `RH.KreinLanger.ham_comm_T` | KreinLanger:164–168 | 0 |  |  |
| 28 | `RH.KreinLanger.ham_comm_W` | KreinLanger:170–173 | 0 |  |  |
| 29 | `RH.KreinLanger.opM_T` | KreinLanger:182–182 | 0 |  |  |
| 30 | `RH.KreinLanger.opM_toE` | KreinLanger:184–186 | 0 |  |  |
| 31 | `RH.KreinLanger.exp_apply_of_ker` | KreinLanger:285–296 | 0 |  |  |
| 35 | `RH.CMStrip.StripLevel.Lam_ne_zero_of_small_re` | LeftEdge:210–212 | 0 |  |  |
| 36 | `RH.CMStrip.StripLevel.level_explicit_formula_simple` | LevelExplicit:120–130 | 0 |  |  |
| 37 | `RH.CMStrip.StripLevel.level_explicit_formula_edges_simple` | LevelExplicit:203–220 | 0 |  |  |
| 38 | `RH.CMStrip.StripLevel.logDeriv_Lam_right_real` | LevelExplicitEdges:205–210 | 0 |  |  |
| 39 | `RH.CMStrip.StripLevel.continuousOn_logDeriv_Lam_horizontal` | LevelExplicitEdges:364–376 | 0 |  |  |
| 40 | `RH.BrandtTower.ip_mulVec_split_of_eigen` | LevelFull:104–145 | 0 |  |  |
| 41 | `RH.LocalWeil.pen_photonFree_nonneg` | LocalWeil:122–125 | 0 |  |  |
| 42 | `RH.LocalWeil.pen_row_nonneg` | LocalWeil:139–143 | 0 |  |  |
| 43 | `RH.LocalWeil.pen_row_hecke_nonneg` | LocalWeil:145–149 | 0 |  |  |
| 44 | `RH.LocalWeil.orbitVec_frickeOdd` | LocalWeil:424–431 | 0 |  |  |
| 45 | `RH.PencilGaps.exists_vec_ip_self` | PencilGaps:100–118 | 0 |  |  |
| 46 | `RH.PencilGaps.evenSectorPositive_of_eichlerGram` | PencilGaps:193–199 | 0 |  |  |
| 47 | `RH.PencilGaps.oddSectorPositive_of_eichlerGram` | PencilGaps:201–207 | 0 |  |  |
| 48 | `RH.PhotonRenorm.E_ne_zero` | PhotonRenorm:94–96 | 0 | None |  |
| 49 | `RH.PhotonRenorm.E_zero` | PhotonRenorm:98–100 | 0 |  |  |
| 50 | `RH.PhotonRenorm.heckePoly_differentiable` | PhotonRenorm:102–108 | 0 |  |  |
| 51 | `RH.PhotonRenorm.heckePoly_two` | PhotonRenorm:130–132 | 0 |  |  |
| 52 | `RH.PhotonRenorm.heckePoly_three` | PhotonRenorm:134–136 | 0 |  |  |
| 53 | `RH.PhotonRenorm.ward_one` | PhotonRenorm:152–157 | 0 | None |  |
| 54 | `RH.PhotonRenorm.E_eq_photon_div_ward` | PhotonRenorm:159–168 | 0 | None |  |
| 55 | `RH.PhotonRenorm.renormalizedTower_exists` | PhotonRenorm:227–231 | 0 |  | **open in source** |
| 56 | `RH.DualCancel.mainCoeff_eq` | PhotonSector:78–85 | 0 |  |  |
| 57 | `RH.DualCancel.dualCoeff_eq` | PhotonSector:87–94 | 0 |  |  |
| 58 | `RH.DualCancel.sum_B_mul_char` | PhotonSector:108–131 | 0 |  |  |
| 59 | `RH.DualCancel.sum_A_mul_char` | PhotonSector:156–179 | 0 |  |  |
| 60 | `RH.DualCancel.B_char_eq_zero` | PhotonSector:190–199 | 0 |  |  |
| 61 | `RH.PhotonSector.chiNeg3_two` | PhotonSector:237–239 | 0 |  |  |
| 62 | `RH.PhotonSector.Leta0_ne_zero_of_one_lt_re` | PhotonSector:252–257 | 0 |  |  |
| 63 | `RH.PhotonSector.Leta0_differentiableAt` | PhotonSector:259–261 | 0 |  |  |
| 64 | `RH.PhotonSector.regularizedL_eq` | PhotonSector:268–269 | 0 |  |  |
| 65 | `RH.PhotonSector.regularizedL_one` | PhotonSector:271–272 | 0 |  |  |
| 66 | `RH.PhotonSector.photon_LSeries` | PhotonSector:300–330 | 0 |  |  |
| 67 | `RH.PhotonSector.photonTower_exists` | PhotonSector:402–407 | 0 |  | **open in source** |
| 68 | `RH.ScatteringChannel.Dscat_ge` | ScatteringChannel:41–44 | 0 |  |  |
| 69 | `RH.ScatteringChannel.key_ineq` | ScatteringChannel:65–77 | 0 |  |  |
| 70 | `RH.BrandtTower.exists_cusp_spectral_data` | Spectral:115–209 | 0 |  |  |
| 71 | `RH.SymmetricLevels.SymmetricLevelTower.real_on_line` | SymmetricLevels:65–73 | 0 |  |  |
| 72 | `RH.SymmetricLevels.SymmetricLevelTower.zero_quadruple` | SymmetricLevels:75–79 | 0 |  |  |
| 73 | `RH.SymmetricLevels.SymmetricLevelTower.locallyZeroFree` | SymmetricLevels:81–90 | 0 |  |  |
| 74 | `RH.SymmetricLevels.symmetricLevelTower_exists` | SymmetricLevels:134–138 | 0 |  | **open in source** |
| 75 | `RH.HilbertPolya.Tower.evolution_coe` | TowerEvolution:56–58 | 0 |  |  |
| 76 | `RH.HilbertPolya.coefficient_bound` | TowerEvolution:60–65 | 0 |  |  |
| 77 | `RH.WeilParity.integral_odd` | WeilParity:80–84 | 0 |  |  |
| 78 | `RH.WeilParity.poleTerm_comp_neg` | WeilParity:86–92 | 0 |  |  |
| 79 | `RH.WeilParity.primeTerm_comp_neg` | WeilParity:94–99 | 0 |  |  |
| 80 | `RH.WeilParity.cosTransform_comp_neg` | WeilParity:101–107 | 0 |  |  |
| 81 | `RH.WeilParity.poleTerm_neg` | WeilParity:118–120 | 0 |  |  |
| 82 | `RH.WeilParity.primeTerm_neg` | WeilParity:122–127 | 0 |  |  |
| 83 | `RH.WeilParity.cosTransform_neg` | WeilParity:129–131 | 0 |  |  |
| 84 | `RH.WeilParity.conv_eq_convolution` | WeilParity:196–203 | 0 |  |  |
| 85 | `RH.WeilParity.hasCompactSupport_comp_neg` | WeilParity:210–212 | 0 |  |  |
| 86 | `RH.WeilParity.conv_even_odd` | WeilParity:219–228 | 0 |  |  |
| 87 | `RH.WeilParity.conv_odd_even` | WeilParity:230–239 | 0 |  |  |
| 88 | `RH.WeilParity.conv_add_left` | WeilParity:241–249 | 0 |  |  |
| 89 | `RH.WeilParity.conv_add_right` | WeilParity:251–260 | 0 |  |  |
| 90 | `RH.WeilParity.conv_smul_smul` | WeilParity:296–303 | 0 |  |  |
| 91 | `RH.WeilParity.ne_zero_of_norm_lt` | WeilParity:328–332 | 0 |  |  |
| 92 | `RH.WeilParity.blaschke_identity` | WeilParity:343–349 | 0 |  |  |
| 93 | `RH.WeilParity.weil_add` | WeilParity:397–428 | 0 |  |  |
| 94 | `RH.WeilParity.primeSummable` | WeilParity:430–456 | 0 |  |  |
| 95 | `RH.WeilParity.isTest_parts` | WeilParity:458–474 | 0 |  |  |
| 96 | `RH.WeilParity.sectors_of_weilPositive` | WeilParity:495–497 | 0 |  |  |
| 97 | `RH.WeilWindow.primeTermOf_window` | WeilWindow:70–85 | 0 |  |  |
| 98 | `RH.WeilWindow.L_ne_zero_of_windows` | WeilWindow:134–155 | 0 |  |  |
| 99 | `RH.BrandtProbe.Window.inverse_window_bound_poly` | Window:186–195 | 0 |  |  |
| 100 | `RH.BrandtTower.ip_self_re_nonneg` | BrandtTower:125–127 | 1 | 3 |  |
| 101 | `RH.BrandtTower.ip_self_im` | BrandtTower:129–130 | 1 | 3 |  |
| 102 | `RH.BrandtTower.ip_mulVec_split` | BrandtTower:193–229 | 1 | 4 |  |
| 103 | `RH.BrandtTower.cusp_bound_all` | BrandtTower:534–546 | 1 | 5 |  |
| 104 | `RH.DigammaSeries.norm_inv_add_one_sub_inv_le` | FreeItems:68–89 | 1 | 13, 10 |  |
| 105 | `RH.DigammaSeries.norm_inv_add_one_sub_inv_le_linear` | FreeItems:91–113 | 1 | 10 |  |
| 106 | `RH.DigammaSeries.tsum_one_div_natCast_add_add_one_sq_le` | FreeItems:134–187 | 1 | 15, 14 |  |
| 107 | `RH.DigammaSeries.cauchySeq_logGammaSeq` | FreeItems:234–312 | 1 | 16, 10, 14 |  |
| 108 | `RH.FreeItems.cosTransform_decay` | FreeItems:750–801 | 1 | 18 |  |
| 109 | `RH.FreeItems.isTest_conv` | FreeItems:892–899 | 1 | 84 |  |
| 110 | `RH.CMStrip.StripLevel.F_ne_zero_of_lt` | HermiteBiehler:65–79 | 1 | 22 |  |
| 111 | `RH.Hurwitz.ne_zero_of_zeroFree_limit` | Hurwitz:176–186 | 1 | 23 |  |
| 112 | `RH.KreinLanger.W_pen_isometry` | KreinLanger:122–127 | 1 | 26 |  |
| 113 | `RH.KreinLanger.opM_mul` | KreinLanger:188–192 | 1 | 30 |  |
| 114 | `RH.KreinLanger.opM_isSymmetric` | KreinLanger:199–209 | 1 | 30 |  |
| 118 | `RH.CMStrip.StripLevel.hEdge_intervalIntegrable` | LevelExplicitEdges:378–386 | 1 | 39 |  |
| 119 | `RH.BrandtTower.pairing_bound_full` | LevelFull:147–157 | 1 | 40 |  |
| 120 | `RH.LocalWeil.oddSectorPositive_windows_of_frickeParityGram` | LocalWeil:433–448 | 1 | 44 |  |
| 121 | `RH.PencilGaps.evenSectorPositive_of_eichlerGram_pol` | PencilGaps:209–214 | 1 | 46 |  |
| 122 | `RH.PencilGaps.oddSectorPositive_of_eichlerGram_pol` | PencilGaps:216–221 | 1 | 47 |  |
| 123 | `RH.PencilGaps.evenSectorPositive_iff_exists_eichlerGram` | PencilGaps:223–240 | 1 | 46, 45 |  |
| 124 | `RH.PencilGaps.oddSectorPositive_iff_exists_eichlerGram` | PencilGaps:242–259 | 1 | 45, 47 |  |
| 125 | `RH.PencilGaps.brandt_coefficient_bound` | PencilGaps:368–374 | 1 | 76 |  |
| 126 | `RH.PhotonRenorm.E_differentiable` | PhotonRenorm:110–111 | 1 | 50 |  |
| 127 | `RH.PhotonRenorm.ward_two` | PhotonRenorm:141–145 | 1 | None, 51 |  |
| 128 | `RH.PhotonRenorm.ward_three` | PhotonRenorm:147–150 | 1 | None, 52 |  |
| 130 | `RH.DualCancel.dualCoeff_eq_zero_of_antisymm` | PhotonSector:96–106 | 1 | 57 |  |
| 131 | `RH.DualCancel.sum_mul_char_eq_zero_of_antisymm` | PhotonSector:133–148 | 1 | 58 |  |
| 132 | `RH.DualCancel.dualCoeff_char_eq_zero` | PhotonSector:201–204 | 1 | 60, 57 |  |
| 133 | `RH.DualCancel.mainCoeff_char` | PhotonSector:206–217 | 1 | 56 |  |
| 134 | `RH.PhotonSector.chiNeg3_ne_one` | PhotonSector:241–247 | 1 | 61 |  |
| 135 | `RH.PhotonSector.riemannHypothesis_of_photonTower` | PhotonSector:382–400 | 1 | 62, 64 |  |
| 136 | `RH.ScatteringChannel.Dscat_pos` | ScatteringChannel:46–50 | 1 | 68 |  |
| 137 | `RH.BrandtTower.exists_level` | Spectral:211–240 | 1 | 70 |  |
| 139 | `RH.HilbertPolya.signal_isBigO_of_lemmaA` | TowerEvolution:76–89 | 1 | 76 |  |
| 140 | `RH.WeilParity.archTerm_comp_neg` | WeilParity:109–111 | 1 | 80 |  |
| 141 | `RH.WeilParity.archTerm_neg` | WeilParity:133–136 | 1 | 83 |  |
| 142 | `RH.WeilParity.weil_add_odd` | WeilParity:150–189 | 1 | 77 |  |
| 143 | `RH.WeilParity.conv_continuous` | WeilParity:205–208 | 1 | 84 |  |
| 144 | `RH.WeilParity.conv_hasCompactSupport` | WeilParity:214–217 | 1 | 84, 85 |  |
| 145 | `RH.WeilParity.conv_square_blocks` | WeilParity:262–269 | 1 | 88, 89 |  |
| 146 | `RH.WeilParity.nonvanishing_of_ratio_bound` | WeilParity:334–341 | 1 | 91 |  |
| 147 | `RH.WeilParity.blaschke_norm_le` | WeilParity:351–359 | 1 | 92 |  |
| 148 | `RH.WeilWindow.brandt_primeTerm_window` | WeilWindow:121–132 | 1 | 97 |  |
| 149 | `RH.BrandtProbe.RowFamily.cuspMass_nonneg` | BrandtProbe:65–65 | 2 | 100 |  |
| 150 | `RH.BrandtProbe.rows_short_sum_trivial` | BrandtProbe:86–107 | 2 | 103 |  |
| 151 | `RH.BrandtProbe.rows_pairing_total` | BrandtProbe:159–173 | 2 | 102 |  |
| 152 | `RH.BrandtTower.pairing_bound_prime` | BrandtTower:231–237 | 2 | 102 |  |
| 153 | `RH.BrandtTower.pairing_bound` | BrandtTower:548–561 | 2 | 103, 102 |  |
| 154 | `RH.DigammaSeries.hasSum_digamma_of_re_pos` | FreeItems:334–463 | 2 | 107, 17, 104, 11, 14 |  |
| 155 | `RH.CMStrip.StripLevel.F_ne_zero_of_HB` | HermiteBiehler:81–83 | 2 | 110 |  |
| 156 | `RH.CMStrip.L_ne_zero_of_HBOn` | HermiteBiehler:85–97 | 2 | 110 |  |
| 157 | `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` | Hurwitz:260–275 | 2 | 111 |  |
| 158 | `RH.KreinLanger.opM_commute` | KreinLanger:194–197 | 2 | 113 |  |
| 163 | `RH.CMStrip.StripLevel.hEdge_integrable_of_boundary_zero_free` | LevelExplicitEdges:388–399 | 2 | 118 |  |
| 164 | `RH.PencilGaps.windowPositive_of_eichlerGram` | PencilGaps:127–140 | 2 | 101 |  |
| 165 | `RH.PhotonRenorm.riemannHypothesis_of_renormalized` | PhotonRenorm:222–225 | 2 | 129, 135 |  |
| 166 | `RH.DualCancel.sum_eq_zero_of_antisymm` | PhotonSector:150–154 | 2 | 131 |  |
| 167 | `RH.DualCancel.main_weight_real_char_eq_zero` | PhotonSector:181–186 | 2 | 59, 131 |  |
| 168 | `RH.PhotonSector.regularizedL_differentiable` | PhotonSector:274–298 | 2 | 63, 134, 64, 65 |  |
| 169 | `RH.PhotonSector.cm_char_cusp` | PhotonSector:343–353 | 2 | 132, 133 |  |
| 170 | `RH.ScatteringChannel.delta_add_eq` | ScatteringChannel:52–63 | 2 | 136 |  |
| 171 | `RH.ScatteringChannel.delta_sum` | ScatteringChannel:134–142 | 2 | 136 |  |
| 172 | `RH.ScatteringChannel.delta_diff` | ScatteringChannel:172–180 | 2 | 136 |  |
| 173 | `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels` | SymmetricLevels:130–132 | 2 | 135, 138 |  |
| 174 | `RH.WeilParity.weil_comp_neg` | WeilParity:113–116 | 2 | 140, 78, 79 |  |
| 175 | `RH.WeilParity.weil_neg` | WeilParity:138–141 | 2 | 141, 81, 82 |  |
| 176 | `RH.WeilParity.weil_parity_split` | WeilParity:271–288 | 2 | 143, 86, 144, 87, 145, 142 |  |
| 177 | `RH.BrandtProbe.rows_pairing_bound` | BrandtProbe:67–72 | 3 | 153 |  |
| 178 | `RH.BrandtProbe.row_pairing_bound_nonprincipal` | BrandtProbe:74–80 | 3 | 153 |  |
| 179 | `RH.Ostmann.density_digamma_hasSum` | FreeItems:477–482 | 3 | 154 |  |
| 180 | `RH.CMStrip.L_ne_zero_of_HB` | HermiteBiehler:99–108 | 3 | 156 |  |
| 184 | `RH.PencilGaps.windowPositive_of_eichlerGram_pol` | PencilGaps:142–150 | 3 | 164 |  |
| 185 | `RH.PencilGaps.windowPositive_iff_exists_eichlerGram` | PencilGaps:152–174 | 3 | 45, 164 |  |
| 186 | `RH.PencilGaps.L_ne_zero_of_windows_of_eichlerGram` | PencilGaps:176–184 | 3 | 164, 98 |  |
| 187 | `RH.PhotonSector.cm_dual_cancel_orthogonal_photon` | PhotonSector:332–341 | 3 | 167, 166 |  |
| 188 | `RH.ScatteringChannel.delta_residual_le` | ScatteringChannel:79–116 | 3 | 68, 136, 170, 69 |  |
| 189 | `RH.ScatteringChannel.delta_sum_residual_le` | ScatteringChannel:144–170 | 3 | 68, 136, 171 |  |
| 190 | `RH.ScatteringChannel.delta_diff_le` | ScatteringChannel:182–201 | 3 | 68, 136, 172 |  |
| 191 | `RH.WeilParity.weil_odd` | WeilParity:143–148 | 3 | 174, 175 |  |
| 192 | `RH.WeilParity.weil_lee_yang_partition` | WeilParity:305–316 | 3 | 90, 176 |  |
| 193 | `RH.WeilParity.weilPositive_of_sectors` | WeilParity:476–493 | 3 | 143, 144, 95, 94, 93, 176 |  |
| 194 | `RH.BrandtProbe.row_coeff_bound` | BrandtProbe:180–198 | 4 | 149, 178 |  |
| 195 | `RH.Ostmann.density_digamma_tail_bound` | FreeItems:484–505 | 4 | 104, 14, 106, 179 |  |
| 199 | `RH.KreinLanger.windowPositive_of_eichlerRealisation` | KreinLanger:447–456 | 4 | 184 |  |
| 201 | `RH.ScatteringChannel.delta_tendsto` | ScatteringChannel:118–132 | 4 | 188 |  |
| 202 | `RH.WeilParity.parity_oddPart_zero` | WeilParity:318–324 | 4 | 192 |  |
| 203 | `RH.WeilParity.riemannHypothesis_of_sectors` | WeilParity:499–505 | 4 | 193 |  |
| 204 | `RH.Ostmann.sharp_digamma_strip` | FreeItems:508–599 | 5 | 11, 179, 195 |  |
| 207 | `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors` | PencilGaps:261–271 | 5 | 46, 47, 203 |  |
| 208 | `RH.WeilParity.parity_nonvanishing` | WeilParity:361–372 | 5 | 146, 202 |  |
| 209 | `RH.FreeItems.archWeight_abs_le` | FreeItems:807–827 | 6 | 19, 204 |  |
| 211 | `RH.FreeItems.archWeight_abs_le_linear` | FreeItems:850–858 | 7 | 209 |  |
| 213 | `RH.FreeItems.archIntegrable_of_isTest` | FreeItems:884–890 | 8 | 211, 20, 108, 21 |  |
| 214 | `RH.FreeItems.archIntegrable_conv` | FreeItems:901–903 | 9 | 213, 109 |  |

## 5. Open in source (frozen as open statements; no solution planned)

The source proof of each depends on a source `sorry` (Stage 1 closure at the pin; `#print axioms` of the dry-run solution
lists `sorryAx`). Frozen `by sorry` like any open statement; they stay open until something proves them.

- N55 `RH.PhotonRenorm.renormalizedTower_exists`
- N67 `RH.PhotonSector.photonTower_exists`
- N74 `RH.SymmetricLevels.symmetricLevelTower_exists`

`PhotonRenorm.riemannHypothesis_of_renormalized` and `SymmetricLevels.riemannHypothesis_of_symmetricLevels` are *not*
open in source (they are proved from their tower hypothesis); their solutions wait for the J2-deferred `toPhotonTower`
bundles (§6, §8).

## 6. Deferred by rule J2(i) (the only staging left)

Rule J2(i) (unit 3 plan §6, applied by `gen.py`): a Def bundle whose body cites a theorem that is a node imports that
node's stub and is generated only once the stub is sealed. Five bundles cite unit-8 theorems, so they, and the statements
whose *types* use them, cannot be frozen in the same Gate A; they are recorded in `units/unit8.json` as wave 2 and their
Gate A follows the Gate B seal of the cited nodes.
- `Def_RH_KreinLanger_HamTower` (`hamTower`; cites N`opM_isSymmetric` and the sealed `ham_selfAdjoint_ip`) and
  `Def_RH_KreinLanger_Flow` (`flow`, `flowV`, built on it): the 21 flow statements of the unit-3 flow-block inventory plus
  `flow_coefficient_bound` and `brandtFlow_*` — 21 KreinLanger statements. The `flow_add` stub trap (unit-3 wave-4 plan §5:
  its span starts with a `set_option synthInstance.maxHeartbeats` line) is therefore not met here.
- `Def_RH_PhotonSector_PhotonTowerConst` (`PhotonTower.const`; cites `regularizedL_differentiable`).
- `Def_RH_PhotonRenorm_ToPhotonTower`, `Def_RH_SymmetricLevels_ToPhotonTower` (`toPhotonTower`; cite `E_ne_zero`,
  `E_differentiable`, `g_analytic`, … of their modules) and the statements `RenormalizedTower.toPhotonTower_locallyZeroFree`,
  `SymmetricLevelTower.toPhotonTower_locallyZeroFree`.

  - `RH.KreinLanger.flowV_apply`
  - `RH.KreinLanger.brandtFlow_kernel_card_negEigen_le_one`
  - `RH.KreinLanger.brandtFlow_kernel_posSemidef`
  - `RH.KreinLanger.flow_coe`
  - `RH.KreinLanger.toE_flowV`
  - `RH.KreinLanger.flow_coefficient_bound`
  - `RH.PhotonRenorm.RenormalizedTower.toPhotonTower_locallyZeroFree`
  - `RH.SymmetricLevels.SymmetricLevelTower.toPhotonTower_locallyZeroFree`
  - `RH.KreinLanger.flow_add`
  - `RH.KreinLanger.flow_zero`
  - `RH.KreinLanger.flowV_ip_isometry`
  - `RH.KreinLanger.flowV_photon`
  - `RH.KreinLanger.flow_comm_of_commute`
  - `RH.KreinLanger.flowV_add`
  - `RH.KreinLanger.flowV_zero`
  - `RH.KreinLanger.flow_comm_T`
  - `RH.KreinLanger.flow_comm_W`
  - `RH.KreinLanger.flowV_comm_of_commute`
  - `RH.KreinLanger.brandtFlow_kernelMatIp_stationary`
  - `RH.KreinLanger.flowV_comm_T`
  - `RH.KreinLanger.flowV_comm_W`
  - `RH.KreinLanger.flowV_pen_isometry`
  - `RH.KreinLanger.brandtFlow_kernelMat_stationary`

## 7. Reused, set aside

- **Reused, not re-frozen (3 nodes, 1 bundle):** brandt's `PhotonRenorm.{quad_ne_zero, heckePoly_ne_zero, photonPoly_eq}`
  and `heckePoly`, `photonPoly` are textually identical to the unit-7 nodes and bundle frozen from openai-math
  (`Theorems/Thm_RH_PhotonRenorm_*`, `Definitions/Def_RH_PhotonRenorm_HeckePoly`); `gen.py` keeps the existing files
  (regeneration differs only in imports and `/-! … -/` section comments). They are in `units/unit8.json` as wave 0 so that
  brandt statements citing them import the existing stubs; no new registry or ledger row.
- **Set aside, for Tom:** `PhotonSector.riemannHypothesis_of_photon : RiemannHypothesis` and
  `SymmetricLevels.riemannHypothesis_of_symmetric : RiemannHypothesis` — no hypotheses: frozen, they would restate the
  root, which ARCHITECTURE principle 1 forbids ("no file may restate or weaken it"). Both are open in source (they use
  the `sorry`'d `photonTower_exists`, `symmetricLevelTower_exists`). The conditional forms (`riemannHypothesis_of_photonTower`,
  `riemannHypothesis_of_symmetricLevels`) and the open existence statements are frozen.
- **Not a node:** `ForwardZeros.L_continuousAt` (private, its only user `L_continuousOn` is already inlined in a sealed
  solution); the notation `χ₋₃` (not a declaration; spelled out, §1).

## 8. Generator, drift, and what the run reports

- Source for Stage 1/2 and generation: the fixed tree `unit8/src/` (§1, 29 recorded edits in 4 files, all in proofs or
  non-declaration lines; no statement text of a new node is touched). `gen.py` unchanged. Run:
  `gen.py <scratch>/runpin <scratch>/src . 406163015 --units unit2,unit3,unit8 --wave 1 --only-new`.
- One recorded repair in `units/unit8.json` (solutions only): proof patch `level_field_iota` for `BrandtTower.exists_level`
  (structure-instance label `ι :=` → `iota :=`; the frozen `Level` bundle's field name; dry run error "`ι` is not a field
  of structure `CMWindow.Level`").
- **Drift report of the statement run:** "existing files kept although regeneration differs": 90 = 86 committed
  unit-2/3 files whose regeneration differs only in `import` and `open` lines (unit 3 is no longer the last unit, so its
  wave cap is off, and the new WeilParity/WeilWindow bundles are now importable, so `open WeilParity` survives) + the 4
  reused PhotonRenorm files (comments/imports). No statement text differs; no committed file is rewritten.
- **Gate B prerequisite (found by the dry run):** the unit-3 `proof_patches` (`old` must occur exactly once) no longer
  match, because the fixed source already carries them, so `gen.py --solutions` stops on
  `exists_factor_of_finite_divisor`. The dry run used a scratch copy of `unit3.json` with `proof_patches` emptied. Options
  for Gate B: (a) the same override recorded in the run, (b) a one-line `gen.py` change that reports a proof patch whose
  `new` text is already present as "already in the source" instead of asserting (needs the 0-difference check), (c) run
  unit-3 comparisons against the pristine tree.
- Mathlib drift v4.34.1 → v4.33.1: exactly the §1 table; nothing else at the pin (all 32 modules build).

**Checks on the branch (step 5, after the statement commit b2eae70), as printed:**
- `lake build Definitions Theorems`: "Build completed successfully (4490 jobs)."; 198 `declaration uses \`sorry\`` warnings =
  the 191 new stubs + the 7 pre-existing open statements (the leaf `RH_zeta_ne_zero_of_half_lt_re`, the six shell-swap
  statements); no error.
- `lake build` (Solutions, default): "Build completed successfully (4110 jobs)."
- `sh scripts/forbidden-scan.sh`: "forbidden-scan: clean". `sh scripts/lock-check.sh`: "lock-check: ok" (statements.lock 413).
- `sh scripts/mk_roots.sh`: "roots regenerated" (no change after the statement commit).
- `/usr/bin/python3 scripts/receipts-index.py`: "INDEX.md: 18 run(s)" (no change).
- `sh scripts/blueprint.sh`: "blueprint: web built at blueprint/web, declarations checked" (exit 0).
- `lake build FinalCheck`: fails by design, as on main: "'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx,
  Classical.choice, Quot.sound]" (the one open leaf; no unit-8 module is in the root's import closure).
- `dag/nodes.yaml`, `dag/transfer.yaml`: the new entries parse as YAML on their own; the files as a whole did not parse
  with PyYAML before this branch either (pre-existing unquoted `::` values, e.g. transfer.yaml line 4, nodes.yaml line 22).
- Registry prose: `statement:` of each new node is the source docstring verbatim (or "no source docstring"), marked as
  not machine-checked; no hand-written KaTeX prose was produced for 191 statements. The blind read-back reads the Lean.

## 9. Gate B dry run (2026-10-29; scratch only, nothing committed but this section)

In a fresh scratch copy of the branch at 98c8dc7 (session scratchpad `unit8/dry/`: the repository's lakefile, pin,
`Definitions/ Theorems/ Solutions/`, `scripts/pipeline/`, `.lake/packages` symlinked, `.lake/build` cloned), with one
scratch-only change, `units/unit3.json` `proof_patches` emptied (§8: the fixed source already carries them):
`gen.py <scratch>/runpin <scratch>/src . 406163015 --units unit2,unit3,unit8 --wave 1 --solutions` → "191 solutions
written"; "existing solutions outside the active wave kept, regeneration identical: 80"; "… although regeneration differs
(drift): 100" (import/open lines, as §8; none rewritten); patches applied: `RH_BrandtTower_exists_level: proof patch
level_field_iota`. No Solution file is on the branch.

`lake build` of the 191 solution modules (`unit8/dry_build.log`): **189/191 build at the default budget**, no
`maxHeartbeats` or other option, no further repair. The 2 that fail are exactly the J2 case of §6:
- `S_RH_PhotonRenorm_riemannHypothesis_of_renormalized`, `S_RH_SymmetricLevels_riemannHypothesis_of_symmetricLevels`:
  "Invalid field `toPhotonTower`: The environment does not contain `RH.PhotonRenorm.RenormalizedTower.toPhotonTower`"
  (resp. `RH.SymmetricLevels.SymmetricLevelTower.toPhotonTower`): their proofs use the J2-deferred `toPhotonTower`
  bundles. Their statements are frozen here; their solutions wait for those bundles.

Check file (`unit8/dry/check_u8.lean`, `lake env lean`, exit 0) over the 189: `#p2m_type_eq` **189/189**; `#print axioms`
of the solutions (before any closing line): **93 × `[propext, Classical.choice, Quot.sound]`**, **96 × `[propext,
sorryAx, Classical.choice, Quot.sound]`**. Of the 96, 3 are the open-in-source statements of §5 (`renormalizedTower_exists`,
`photonTower_exists`, `symmetricLevelTower_exists`: a `sorry` in their own source proof); the other 93 carry `sorryAx` only
through the still-open unit-8 stubs they import (reductions), as units 6 and 7 did before their closing lines. Closing
lines in level order 0 → 9 at Gate B should leave those 93 at the three standard axioms; the 3 open ones and anything
whose solution imports them stay open.

Summary: **189/191 build, 189/189 type-equal, 0 drift repairs beyond §1 and `level_field_iota`; 2 blocked by J2 only.**

## Appendix A. The statements, quoted from the source (fixed tree; binders and conclusion unchanged)

**N1 `RH.BrandtProbe.rows_short_sum_of_sieve`** — BrandtProbe:145–157
```lean
theorem rows_short_sum_of_sieve (F : RowFamily B T) {C ε : ℝ} (hs : RowSieve F C ε) (K : ℕ) (a : ℕ → ℂ) :
    ∑ r, ‖F.shortSum r a K‖ ≤
      Real.sqrt ((Fintype.card F.R : ℝ) *
        (C * ((p : ℝ) + K) ^ (1 + ε) * (∑ n ∈ Finset.Ico 1 K, ‖a n‖ ^ 2) * ∑ r, F.cuspMass r ^ 2))
```
**N2 `RH.BrandtProbe.row_mellin_eq_completed`** — BrandtProbe:200–207
```lean
theorem row_mellin_eq_completed (F : RowFamily B T) (Dl : DualRow F) (r : F.R)
    (hS : ∀ n : ℕ, ‖F.coeff r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖Dl.D r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) (s : ℂ) :
    MellinConvergent (Theta.theta (F.coeff r) Dl.q) s ∧
      mellin (Theta.theta (F.coeff r) Dl.q) s = Theta.completed (F.coeff r) (Dl.D r) Dl.q s
```
**N3 `RH.BrandtTower.ip_self_eq_re`** — BrandtTower:117–123
```lean
lemma ip_self_eq_re (v : Fin B.H → ℂ) :
    B.ip v v = (((∑ i, ‖v i‖ ^ 2 * (B.weight i)⁻¹ : ℝ)) : ℂ)
```
**N4 `RH.BrandtTower.ip_mulVec_photon`** — BrandtTower:169–172
```lean
lemma ip_mulVec_photon (n : ℕ) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) :
    B.ip v (B.T n *ᵥ photon B.H) = (sigma n : ℂ) * B.ip v (photon B.H)
```
**N5 `RH.BrandtTower.cusp_bound_all_pos`** — BrandtTower:523–532
```lean
theorem cusp_bound_all_pos (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.ip w (B.T n *ᵥ w)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * (B.ip w w).re
```
**N6 `RH.CMStrip.gamma_pair_shift`** — DualConductor:109–114
```lean
theorem gamma_pair_shift (s : ℂ) (h : 1 - s ≠ 0 ∧ ∀ m : ℕ, 1 - s ≠ -m) :
    Complex.Gamma (2 - s) = (1 - s) * Complex.Gamma (1 - s)
```
**N7 `RH.CMStrip.window_le_N0`** — DualConductor:116–119
```lean
theorem window_le_N₀ (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0) : L.N ≤ N₀
```
**N8 `RH.CMStrip.strip_limit_of_zeros`** — ForwardZeros:49–71
```lean
theorem strip_limit_of_zeros (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {z : ℕ → ℂ} {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (hz : Tendsto z atTop (𝓝 ρ)) (hzero : ∀ᶠ n in atTop, (levels (φ n)).F (z n) = 0) :
    T.L ρ = 0
```
**N9 `RH.CMStrip.strip_zeroFree_iff`** — ForwardZeros:176–184
```lean
theorem strip_zeroFree_iff (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) :
    (∀ s : ℂ, 1 / 2 < s.re → T.L s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | 1 / 2 < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0
```
**N10 `RH.DigammaSeries.norm_natCast_add_one`** — FreeItems:41–45
```lean
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1
```
**N11 `RH.DigammaSeries.sum_inv_natCast_add_one`** — FreeItems:47–52
```lean
lemma sum_inv_natCast_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ = ((harmonic n : ℚ) : ℂ)
```
**N12 `RH.DigammaSeries.sum_inv_natCast_add_one_real`** — FreeItems:54–59
```lean
lemma sum_inv_natCast_add_one_real (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 1)⁻¹ = ((harmonic n : ℚ) : ℝ)
```
**N13 `RH.DigammaSeries.inv_add_one_sub_inv_eq`** — FreeItems:61–66
```lean
lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹
```
**N14 `RH.DigammaSeries.summable_one_div_natCast_add_one_sq`** — FreeItems:115–119
```lean
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2)
```
**N15 `RH.DigammaSeries.hasSum_sub_succ_of_tendsto_zero`** — FreeItems:121–132
```lean
lemma hasSum_sub_succ_of_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {a : ℕ → E} (h0 : Tendsto a atTop (𝓝 0))
    (hs : Summable fun n => a n - a (n + 1)) :
    HasSum (fun n => a n - a (n + 1)) (a 0)
```
**N16 `RH.DigammaSeries.logGammaSeq_succ_sub`** — FreeItems:198–232
```lean
lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1))
```
**N17 `RH.DigammaSeries.exp_logGammaSeq`** — FreeItems:314–330
```lean
lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n
```
**N18 `RH.FreeItems.cosTransform_eq_fourier`** — FreeItems:720–748
```lean
lemma cosTransform_eq_fourier {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (r : ℝ) :
    cosTransform g r = (𝓕 (fun u : ℝ => (g u : ℂ)) (r / (2 * π))).re
```
**N19 `RH.FreeItems.archWeight_eq_digamma`** — FreeItems:803–805
```lean
lemma archWeight_eq_digamma (r : ℝ) :
    archWeight r = (Complex.digamma (1 / 4 + ((r / 2 : ℝ) : ℂ) * I)).re
```
**N20 `RH.FreeItems.continuous_archWeight`** — FreeItems:829–848
```lean
lemma continuous_archWeight : Continuous archWeight
```
**N21 `RH.FreeItems.integrable_of_bounds`** — FreeItems:860–882
```lean
lemma integrable_of_bounds {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (C K : ℝ)
    (hC : ∀ r, |a r| * (1 + |r|) ^ 3 ≤ C) (hK : ∀ r, |b r| ≤ K * (1 + |r|)) :
    Integrable (fun r => a r * b r)
```
**N22 `RH.CMStrip.StripLevel.completed_ne_zero_of_lt`** — HermiteBiehler:58–63
```lean
lemma StripLevel.completed_ne_zero_of_lt (L : StripLevel T) {s : ℂ}
    (h : ‖completed L.D L.coeff L.q s‖ < ‖completed L.coeff L.D L.q s‖) :
    completed L.coeff L.D L.q s ≠ 0
```
**N23 `RH.Hurwitz.hurwitz_ne_zero`** — Hurwitz:103–174
```lean
theorem hurwitz_ne_zero {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) U) (hFne : ∀ k, ∀ z ∈ U, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    {z₁ : ℂ} (hz₁ : z₁ ∈ U) (hf₁ : f z₁ ≠ 0) :
    ∀ z ∈ U, f z ≠ 0
```
**N24 `RH.Hurwitz.ne_zero_of_locally_zeroFree_limit`** — Hurwitz:188–198
```lean
theorem ne_zero_of_locally_zeroFree_limit (L : ℂ → ℂ) (_hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0) (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ K ⊆ {s : ℂ | 1 / 2 < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F L atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : L s ≠ 0
```
**N25 `RH.KreinLanger.W_sq`** — KreinLanger:116–116
```lean
theorem W_sq : B.T p * B.T p = 1
```
**N26 `RH.KreinLanger.W_ip_isometry`** — KreinLanger:118–120
```lean
theorem W_ip_isometry (u v : Fin B.H → ℂ) :
    B.ip (B.T p *ᵥ u) (B.T p *ᵥ v) = B.ip u v
```
**N27 `RH.KreinLanger.ham_comm_T`** — KreinLanger:164–168
```lean
theorem ham_comm_T (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (n : ℕ) (hn : 0 < n) :
    Commute (ham B ℓ) (B.T n)
```
**N28 `RH.KreinLanger.ham_comm_W`** — KreinLanger:170–173
```lean
theorem ham_comm_W (ℓ : ℕ) : Commute (ham B ℓ) (B.T p)
```
**N29 `RH.KreinLanger.opM_T`** — KreinLanger:182–182
```lean
lemma opM_T (n : ℕ) : opM B (B.T n) = B.Op n
```
**N30 `RH.KreinLanger.opM_toE`** — KreinLanger:184–186
```lean
lemma opM_toE (M : Matrix (Fin B.H) (Fin B.H) ℂ) (v : Fin B.H → ℂ) :
    opM B M (B.toE v) = B.toE (M *ᵥ v)
```
**N31 `RH.KreinLanger.exp_apply_of_ker`** — KreinLanger:285–296
```lean
lemma exp_apply_of_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) (x : E) (hx : X x = 0) : NormedSpace.exp X x = x
```
**N32 `RH.KreinLanger.flowV_apply`** (J2-deferred) — KreinLanger:302–304
```lean
lemma flowV_apply (ℓ : ℕ) (t : ℝ) (u : Fin B.H → ℂ) :
    flowV B ℓ t u = B.fromE ((flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))
      (B.toE u))
```
**N33 `RH.KreinLanger.brandtFlow_kernel_card_negEigen_le_one`** (J2-deferred) — KreinLanger:496–501
```lean
theorem brandtFlow_kernel_card_negEigen_le_one (ℓ ℓ' : ℕ) (hℓ' : ℓ'.Prime) (hℓ'p : Nat.Coprime ℓ' p)
    (hH : 0 < B.H) {m : ℕ} (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    ∃ hK : (kernelMat B ℓ' (flowV B ℓ) e₀ t).IsHermitian,
      (Finset.univ.filter fun i => hK.eigenvalues i < 0).card ≤ 1
```
**N34 `RH.KreinLanger.brandtFlow_kernel_posSemidef`** (J2-deferred) — KreinLanger:508–510
```lean
theorem brandtFlow_kernel_posSemidef (ℓ : ℕ) {m : ℕ} (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    (kernelMatIp B (flowV B ℓ) e₀ t).PosSemidef
```
**N35 `RH.CMStrip.StripLevel.Lam_ne_zero_of_small_re`** — LeftEdge:210–212
```lean
theorem Lam_ne_zero_of_small_re : ∃ A : ℝ, ∀ s : ℂ, s.re ≤ A → L.Lam s ≠ 0
```
**N36 `RH.CMStrip.StripLevel.level_explicit_formula_simple`** — LevelExplicit:120–130
```lean
theorem level_explicit_formula_simple {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x)
    (hsimple : ∀ ρ ∈ zerosIn L a b T, analyticOrderNatAt L.Lam ρ = 1) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, h ρ =
      rectIntegral (fun s => h s * logDeriv L.Lam s) (llc a T) (urc b T)
```
**N37 `RH.CMStrip.StripLevel.level_explicit_formula_edges_simple`** — LevelExplicit:203–220
```lean
theorem level_explicit_formula_edges_simple {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hb : 9 / 2 < b)
    (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x)
    (hsimple : ∀ ρ ∈ zerosIn L a b T, analyticOrderNatAt L.Lam ρ = 1) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, h ρ =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
            (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I))))
```
**N38 `RH.CMStrip.StripLevel.logDeriv_Lam_right_real`** — LevelExplicitEdges:205–210
```lean
theorem logDeriv_Lam_right_real {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.Lam s =
      ((Real.log (Real.sqrt L.q / (2 * π)) : ℝ) : ℂ) + logDeriv Complex.Gamma s
        - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s
```
**N39 `RH.CMStrip.StripLevel.continuousOn_logDeriv_Lam_horizontal`** — LevelExplicitEdges:364–376
```lean
theorem continuousOn_logDeriv_Lam_horizontal (a b T : ℝ)
    (hz : ∀ x ∈ Set.uIcc a b, L.Lam ((x : ℂ) + T * Complex.I) ≠ 0) :
    ContinuousOn (fun x : ℝ => logDeriv L.Lam ((x : ℂ) + T * Complex.I)) (Set.uIcc a b)
```
**N40 `RH.BrandtTower.ip_mulVec_split_of_eigen`** — LevelFull:104–145
```lean
theorem ip_mulVec_split_of_eigen (hH : 0 < B.H) (n : ℕ) (c : ℝ)
    (hc : B.T n *ᵥ photon B.H = ((c : ℝ) : ℂ) • photon B.H) (v : Fin B.H → ℂ) :
    B.ip v (B.T n *ᵥ v) =
      ((c * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ) +
        B.ip (B.cusp v) (B.T n *ᵥ B.cusp v)
```
**N41 `RH.LocalWeil.pen_photonFree_nonneg`** — LocalWeil:122–125
```lean
theorem pen_photonFree_nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (u : Fin B.H → ℂ)
    (hu : B.ip (photon B.H) u = 0) : 0 ≤ (B.pen ℓ u u).re
```
**N42 `RH.LocalWeil.pen_row_nonneg`** — LocalWeil:139–143
```lean
theorem pen_row_nonneg {T : Target} (F : RowFamily B T) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : Nat.Coprime ℓ p) (r : F.R) (hr : r ≠ F.principal) :
    0 ≤ (B.pen ℓ (F.rowVec r) (F.rowVec r)).re
```
**N43 `RH.LocalWeil.pen_row_hecke_nonneg`** — LocalWeil:145–149
```lean
theorem pen_row_hecke_nonneg {T : Target} (F : RowFamily B T) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : Nat.Coprime ℓ p) (r : F.R) (hr : r ≠ F.principal) (n : ℕ) (hn : Nat.Coprime n p) :
    0 ≤ (B.pen ℓ (B.T n *ᵥ F.rowVec r) (B.T n *ᵥ F.rowVec r)).re
```
**N44 `RH.LocalWeil.orbitVec_frickeOdd`** — LocalWeil:424–431
```lean
lemma orbitVec_frickeOdd (ℓ M : ℕ) (coef : ℕ → ℂ) (v : Fin B.H → ℂ) (hv : B.T p *ᵥ v = -v) :
    B.T p *ᵥ orbitVec B ℓ M coef v = -orbitVec B ℓ M coef v
```
**N45 `RH.PencilGaps.exists_vec_ip_self`** — PencilGaps:100–118
```lean
lemma exists_vec_ip_self (hH : 0 < B.H) {x : ℝ} (hx : 0 ≤ x) :
    ∃ w : Fin B.H → ℂ, B.ip w w = (x : ℂ)
```
**N46 `RH.PencilGaps.evenSectorPositive_of_eichlerGram`** — PencilGaps:193–199
```lean
theorem evenSectorPositive_of_eichlerGram (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (v g) (v g)).re) :
    EvenSectorPositive
```
**N47 `RH.PencilGaps.oddSectorPositive_of_eichlerGram`** — PencilGaps:201–207
```lean
theorem oddSectorPositive_of_eichlerGram (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B.ip (v g) (v g)).re) :
    OddSectorPositive
```
**N48 `RH.PhotonRenorm.E_ne_zero`** — PhotonRenorm:94–96
```lean
theorem E_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : E s ≠ 0
```
**N49 `RH.PhotonRenorm.E_zero`** — PhotonRenorm:98–100
```lean
theorem E_zero : E 0 = 9
```
**N50 `RH.PhotonRenorm.heckePoly_differentiable`** — PhotonRenorm:102–108
```lean
theorem heckePoly_differentiable (a : ℝ) {p : ℕ} (hp : p ≠ 0) :
    Differentiable ℂ (heckePoly a p)
```
**N51 `RH.PhotonRenorm.heckePoly_two`** — PhotonRenorm:130–132
```lean
theorem heckePoly_two (s : ℂ) : heckePoly 0 2 s = photonPoly 2 s + 3 * (2 : ℂ) ^ (-s)
```
**N52 `RH.PhotonRenorm.heckePoly_three`** — PhotonRenorm:134–136
```lean
theorem heckePoly_three (s : ℂ) : heckePoly 1 3 s = photonPoly 3 s + 3 * (3 : ℂ) ^ (-s)
```
**N53 `RH.PhotonRenorm.ward_one`** — PhotonRenorm:152–157
```lean
theorem ward_one (a : ℝ) {p : ℕ} (hp : p ≠ 0) : ward a p 1 = 0
```
**N54 `RH.PhotonRenorm.E_eq_photon_div_ward`** — PhotonRenorm:159–168
```lean
theorem E_eq_photon_div_ward {s : ℂ} (hs : 1 / 2 < s.re) (h2 : ward 0 2 s ≠ 0) (h3 : ward 1 3 s ≠ 0) :
    E s = photonPoly 2 s / ward 0 2 s * (photonPoly 3 s / ward 1 3 s)
```
**N55 `RH.PhotonRenorm.renormalizedTower_exists`** (open in source) — PhotonRenorm:227–231
```lean
theorem renormalizedTower_exists : ∃ T : RenormalizedTower, T.LocallyZeroFree
```
**N56 `RH.DualCancel.mainCoeff_eq`** — PhotonSector:78–85
```lean
theorem mainCoeff_eq (c R : G → ℂ) : mainCoeff c R = ∑ g, A c g * R g
```
**N57 `RH.DualCancel.dualCoeff_eq`** — PhotonSector:87–94
```lean
theorem dualCoeff_eq (c R : G → ℂ) : dualCoeff c R = ∑ g, B c g * R g
```
**N58 `RH.DualCancel.sum_B_mul_char`** — PhotonSector:108–131
```lean
theorem sum_B_mul_char (c : G → ℂ) (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) :
    ∑ g, B c g * χ g = conj (∑ x, c x * χ x) * ∑ y, c y * χ y
```
**N59 `RH.DualCancel.sum_A_mul_char`** — PhotonSector:156–179
```lean
theorem sum_A_mul_char (c : G → ℂ) (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) :
    ∑ g, A c g * χ g = conj (∑ x, c x * χ x) * ∑ y, c y * χ y
```
**N60 `RH.DualCancel.B_char_eq_zero`** — PhotonSector:190–199
```lean
theorem B_char_eq_zero (ψ : AddChar G ℂ) (hψ : ψ * ψ ≠ 1) (g : G) : B (fun x => ψ x) g = 0
```
**N61 `RH.PhotonSector.chiNeg3_two`** — PhotonSector:237–239
```lean
theorem chiNeg3_two : chiNeg3 2 = -1
```
**N62 `RH.PhotonSector.Leta0_ne_zero_of_one_lt_re`** — PhotonSector:252–257
```lean
theorem Leta0_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : Leta0 s ≠ 0
```
**N63 `RH.PhotonSector.Leta0_differentiableAt`** — PhotonSector:259–261
```lean
theorem Leta0_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ Leta0 s
```
**N64 `RH.PhotonSector.regularizedL_eq`** — PhotonSector:268–269
```lean
theorem regularizedL_eq {s : ℂ} (h1 : s ≠ 1) : regularizedL s = (s - 1) * Leta0 s
```
**N65 `RH.PhotonSector.regularizedL_one`** — PhotonSector:271–272
```lean
theorem regularizedL_one : regularizedL 1 = DirichletCharacter.LFunction chiNeg3 1
```
**N66 `RH.PhotonSector.photon_LSeries`** — PhotonSector:300–330
```lean
theorem photon_LSeries {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => ((sigma 1 n : ℕ) : ℂ)) s = riemannZeta s * riemannZeta (s - 1)
```
**N67 `RH.PhotonSector.photonTower_exists`** (open in source) — PhotonSector:402–407
```lean
theorem photonTower_exists : ∃ T : PhotonTower, T.LocallyZeroFree
```
**N68 `RH.ScatteringChannel.Dscat_ge`** — ScatteringChannel:41–44
```lean
theorem Dscat_ge (p r : ℝ) (hp : 1 ≤ p) : (p-1)^2 ≤ Dscat p r
```
**N69 `RH.ScatteringChannel.key_ineq`** — ScatteringChannel:65–77
```lean
theorem key_ineq (p : ℝ) (hp : 4 ≤ p) :
    Real.sqrt p * (2*Real.sqrt p*(p-1) + 2*p + 2) ≤ 6*(p-1)^2
```
**N70 `RH.BrandtTower.exists_cusp_spectral_data`** — Spectral:115–209
```lean
theorem exists_cusp_spectral_data (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (lam : Fin m → ℕ → ℝ),
      (∀ f, 0 ≤ w f) ∧
      (∑ f, w f = (B.ip P P).re) ∧
      (∀ f, lam f 1 = 1) ∧
      (∀ f n, 0 < n → Nat.Coprime n p → |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n) ∧
      (∀ n, 0 < n → Nat.Coprime n p → B.ip P (B.T n *ᵥ P) = ((∑ f, w f * lam f n : ℝ) : ℂ))
```
**N71 `RH.SymmetricLevels.SymmetricLevelTower.real_on_line`** — SymmetricLevels:65–73
```lean
theorem real_on_line (k : ℕ) (t : ℝ) : (T.Ξ k (1 / 2 + t * I)).im = 0
```
**N72 `RH.SymmetricLevels.SymmetricLevelTower.zero_quadruple`** — SymmetricLevels:75–79
```lean
theorem zero_quadruple (k : ℕ) {s : ℂ} (hs : T.Ξ k s = 0) :
    T.Ξ k (1 - s) = 0 ∧ T.Ξ k (starRingEnd ℂ s) = 0 ∧ T.Ξ k (1 - starRingEnd ℂ s) = 0
```
**N73 `RH.SymmetricLevels.SymmetricLevelTower.locallyZeroFree`** — SymmetricLevels:81–90
```lean
theorem locallyZeroFree : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Ξ k z ≠ 0
```
**N74 `RH.SymmetricLevels.symmetricLevelTower_exists`** (open in source) — SymmetricLevels:134–138
```lean
theorem symmetricLevelTower_exists : Nonempty SymmetricLevelTower
```
**N75 `RH.HilbertPolya.Tower.evolution_coe`** — TowerEvolution:56–58
```lean
theorem Tower.evolution_coe (T : Tower E) (k : ℕ) (t : ℝ) :
    (T.evolution k t : E →L[ℂ] E) = NormedSpace.exp (Complex.I • ((t : ℂ) • T.A k))
```
**N76 `RH.HilbertPolya.coefficient_bound`** — TowerEvolution:60–65
```lean
theorem coefficient_bound (T : Tower E) (k : ℕ) (t : ℝ) (u v : E) :
    ‖⟪u, (T.evolution k t : E →L[ℂ] E) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖
```
**N77 `RH.WeilParity.integral_odd`** — WeilParity:80–84
```lean
theorem integral_odd {F : ℝ → ℝ} (hF : ∀ u, F (-u) = -F u) : ∫ u, F u = 0
```
**N78 `RH.WeilParity.poleTerm_comp_neg`** — WeilParity:86–92
```lean
theorem poleTerm_comp_neg (g : ℝ → ℝ) : poleTerm (fun u => g (-u)) = poleTerm g
```
**N79 `RH.WeilParity.primeTerm_comp_neg`** — WeilParity:94–99
```lean
theorem primeTerm_comp_neg (g : ℝ → ℝ) : primeTerm (fun u => g (-u)) = primeTerm g
```
**N80 `RH.WeilParity.cosTransform_comp_neg`** — WeilParity:101–107
```lean
theorem cosTransform_comp_neg (g : ℝ → ℝ) (r : ℝ) :
    cosTransform (fun u => g (-u)) r = cosTransform g r
```
**N81 `RH.WeilParity.poleTerm_neg`** — WeilParity:118–120
```lean
theorem poleTerm_neg (g : ℝ → ℝ) : poleTerm (fun u => -g u) = -poleTerm g
```
**N82 `RH.WeilParity.primeTerm_neg`** — WeilParity:122–127
```lean
theorem primeTerm_neg (g : ℝ → ℝ) : primeTerm (fun u => -g u) = -primeTerm g
```
**N83 `RH.WeilParity.cosTransform_neg`** — WeilParity:129–131
```lean
theorem cosTransform_neg (g : ℝ → ℝ) (r : ℝ) : cosTransform (fun u => -g u) r = -cosTransform g r
```
**N84 `RH.WeilParity.conv_eq_convolution`** — WeilParity:196–203
```lean
theorem conv_eq_convolution (g k : ℝ → ℝ) :
    conv g k = convolution g (fun t => k (-t)) (ContinuousLinearMap.lsmul ℝ ℝ) volume
```
**N85 `RH.WeilParity.hasCompactSupport_comp_neg`** — WeilParity:210–212
```lean
theorem hasCompactSupport_comp_neg {k : ℝ → ℝ} (hkc : HasCompactSupport k) :
    HasCompactSupport (fun t => k (-t))
```
**N86 `RH.WeilParity.conv_even_odd`** — WeilParity:219–228
```lean
theorem conv_even_odd {g k : ℝ → ℝ} (hg : ∀ u, g (-u) = g u) (hk : ∀ u, k (-u) = -k u) (u : ℝ) :
    conv g k (-u) = -conv g k u
```
**N87 `RH.WeilParity.conv_odd_even`** — WeilParity:230–239
```lean
theorem conv_odd_even {g k : ℝ → ℝ} (hg : ∀ u, g (-u) = -g u) (hk : ∀ u, k (-u) = k u) (u : ℝ) :
    conv g k (-u) = -conv g k u
```
**N88 `RH.WeilParity.conv_add_left`** — WeilParity:241–249
```lean
theorem conv_add_left {g₁ g₂ k : ℝ → ℝ} (h₁ : Continuous g₁) (hc₁ : HasCompactSupport g₁)
    (h₂ : Continuous g₂) (hc₂ : HasCompactSupport g₂) (hk : Continuous k) (u : ℝ) :
    conv (fun y => g₁ y + g₂ y) k u = conv g₁ k u + conv g₂ k u
```
**N89 `RH.WeilParity.conv_add_right`** — WeilParity:251–260
```lean
theorem conv_add_right {g k₁ k₂ : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (h₁ : Continuous k₁) (h₂ : Continuous k₂) (u : ℝ) :
    conv g (fun y => k₁ y + k₂ y) u = conv g k₁ u + conv g k₂ u
```
**N90 `RH.WeilParity.conv_smul_smul`** — WeilParity:296–303
```lean
theorem conv_smul_smul (g : ℝ → ℝ) (z u : ℝ) :
    conv (fun y => z * g y) (fun y => z * g y) u = z ^ 2 * conv g g u
```
**N91 `RH.WeilParity.ne_zero_of_norm_lt`** — WeilParity:328–332
```lean
theorem ne_zero_of_norm_lt {a b : ℂ} (h : ‖a‖ < ‖b‖) : b + a ≠ 0
```
**N92 `RH.WeilParity.blaschke_identity`** — WeilParity:343–349
```lean
theorem blaschke_identity (a z : ℂ) :
    Complex.normSq (starRingEnd ℂ a + z) - Complex.normSq (1 + a * z) =
      (Complex.normSq a - 1) * (1 - Complex.normSq z)
```
**N93 `RH.WeilParity.weil_add`** — WeilParity:397–428
```lean
theorem weil_add {f k : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hk : Continuous k)
    (hkc : HasCompactSupport k) (haf : ArchIntegrable f) (hak : ArchIntegrable k)
    (hsum : Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (f (Real.log n) + f (-Real.log n)))
    (hsumk : Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (k (Real.log n) + k (-Real.log n))) :
    weil (fun u => f u + k u) = weil f + weil k
```
**N94 `RH.WeilParity.primeSummable`** — WeilParity:430–456
```lean
theorem primeSummable {f : ℝ → ℝ} (hfc : HasCompactSupport f) :
    Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (f (Real.log n) + f (-Real.log n))
```
**N95 `RH.WeilParity.isTest_parts`** — WeilParity:458–474
```lean
theorem isTest_parts {g : ℝ → ℝ} (hg : IsTest g) :
    IsTest (fun u => (g u + g (-u)) / 2) ∧ IsTest (fun u => (g u - g (-u)) / 2)
```
**N96 `RH.WeilParity.sectors_of_weilPositive`** — WeilParity:495–497
```lean
theorem sectors_of_weilPositive (h : WeilPositive) : EvenSectorPositive ∧ OddSectorPositive
```
**N97 `RH.WeilWindow.primeTermOf_window`** — WeilWindow:70–85
```lean
theorem primeTermOf_window {a b a' b' : ArithmeticFunction ℂ} {c : ℂ} (hc : c ≠ 0)
    (ha : a * a' = 1) (hb : b * b' = 1) {N : ℕ} (hN : 0 < N) (hw : ∀ n, n < N → a n = c * b n)
    (g : ℝ → ℝ) (hg : ∀ u, Real.log N ≤ |u| → g u = 0) :
    primeTermOf a a' g = primeTermOf b b' g
```
**N98 `RH.WeilWindow.L_ne_zero_of_windows`** — WeilWindow:134–155
```lean
theorem L_ne_zero_of_windows (T : StripTarget) (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ)
    (hW : WeilCriterionOf T a' k) (hpos : ∀ N : ℕ, WindowPositive (etaCoeff T) a' k N)
    (s : ℂ) (hs : 1 / 2 < s.re) : T.L s ≠ 0
```
**N99 `RH.BrandtProbe.Window.inverse_window_bound_poly`** — Window:186–195
```lean
theorem inverse_window_bound_poly {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1) {C k : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ n, ‖a n‖ ≤ C * (n : ℝ) ^ k) {m : ℝ} (hm : 0 < m) (h1 : m ≤ ‖a 1‖) :
    ∃ (K C' : ℝ), 0 ≤ C' ∧ ∀ n, ‖a' n‖ ≤ C' * (n : ℝ) ^ K
```
**N100 `RH.BrandtTower.ip_self_re_nonneg`** — BrandtTower:125–127
```lean
lemma ip_self_re_nonneg (v : Fin B.H → ℂ) : 0 ≤ (B.ip v v).re
```
**N101 `RH.BrandtTower.ip_self_im`** — BrandtTower:129–130
```lean
lemma ip_self_im (v : Fin B.H → ℂ) : (B.ip v v).im = 0
```
**N102 `RH.BrandtTower.ip_mulVec_split`** — BrandtTower:193–229
```lean
theorem ip_mulVec_split (hH : 0 < B.H) (n : ℕ) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) :
    B.ip v (B.T n *ᵥ v) =
      ((sigma n * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ) +
        B.ip (B.cusp v) (B.T n *ᵥ B.cusp v)
```
**N103 `RH.BrandtTower.cusp_bound_all`** — BrandtTower:534–546
```lean
theorem cusp_bound_all (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.ip w (B.T n *ᵥ w)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * (B.ip w w).re
```
**N104 `RH.DigammaSeries.norm_inv_add_one_sub_inv_le`** — FreeItems:68–89
```lean
lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2)
```
**N105 `RH.DigammaSeries.norm_inv_add_one_sub_inv_le_linear`** — FreeItems:91–113
```lean
lemma norm_inv_add_one_sub_inv_le' {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ 2 / (a * ((m : ℝ) + 1))
```
**N106 `RH.DigammaSeries.tsum_one_div_natCast_add_add_one_sq_le`** — FreeItems:134–187
```lean
lemma tsum_one_div_natCast_add_add_one_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ (N : ℝ)⁻¹
```
**N107 `RH.DigammaSeries.cauchySeq_logGammaSeq`** — FreeItems:234–312
```lean
lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z)
```
**N108 `RH.FreeItems.cosTransform_decay`** — FreeItems:750–801
```lean
lemma cosTransform_decay {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Continuous (cosTransform g) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |cosTransform g r| * (1 + |r|) ^ 3 ≤ C
```
**N109 `RH.FreeItems.isTest_conv`** — FreeItems:892–899
```lean
theorem isTest_conv {g : ℝ → ℝ} (hg : IsTest g) : IsTest (conv g g)
```
**N110 `RH.CMStrip.StripLevel.F_ne_zero_of_lt`** — HermiteBiehler:65–79
```lean
theorem StripLevel.F_ne_zero_of_lt (L : StripLevel T) {s : ℂ} (hs : 0 < s.re)
    (h : ‖completed L.D L.coeff L.q s‖ < ‖completed L.coeff L.D L.q s‖) : L.F s ≠ 0
```
**N111 `RH.Hurwitz.ne_zero_of_zeroFree_limit`** — Hurwitz:176–186
```lean
theorem ne_zero_of_zeroFree_limit (L : ℂ → ℂ) (_hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0) (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F L atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : L s ≠ 0
```
**N112 `RH.KreinLanger.W_pen_isometry`** — KreinLanger:122–127
```lean
theorem W_pen_isometry (ℓ : ℕ) (u v : Fin B.H → ℂ) :
    B.pen ℓ (B.T p *ᵥ u) (B.T p *ᵥ v) = B.pen ℓ u v
```
**N113 `RH.KreinLanger.opM_mul`** — KreinLanger:188–192
```lean
lemma opM_mul (M N : Matrix (Fin B.H) (Fin B.H) ℂ) : opM B (M * N) = opM B M * opM B N
```
**N114 `RH.KreinLanger.opM_isSymmetric`** — KreinLanger:199–209
```lean
lemma opM_isSymmetric (M : Matrix (Fin B.H) (Fin B.H) ℂ)
    (hM : ∀ u v, B.ip (M *ᵥ u) v = B.ip u (M *ᵥ v)) : (opM B M).IsSymmetric
```
**N115 `RH.KreinLanger.flow_coe`** (J2-deferred) — KreinLanger:222–225
```lean
lemma flow_coe (ℓ : ℕ) (t : ℝ) :
    (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) =
      NormedSpace.exp (Complex.I • ((t : ℂ) • LinearMap.toContinuousLinearMap (opM B (ham B ℓ))))
```
**N116 `RH.KreinLanger.toE_flowV`** (J2-deferred) — KreinLanger:306–309
```lean
lemma toE_flowV (ℓ : ℕ) (t : ℝ) (u : Fin B.H → ℂ) :
    B.toE (flowV B ℓ t u) = (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))
      (B.toE u)
```
**N117 `RH.KreinLanger.flow_coefficient_bound`** (J2-deferred) — KreinLanger:484–487
```lean
theorem flow_coefficient_bound (ℓ : ℕ) (t : ℝ) (u v : EuclideanSpace ℂ (Fin B.H)) :
    ‖inner ℂ u ((flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) v)‖ ≤ ‖u‖ * ‖v‖
```
**N118 `RH.CMStrip.StripLevel.hEdge_intervalIntegrable`** — LevelExplicitEdges:378–386
```lean
theorem hEdge_intervalIntegrable (a b T : ℝ) (h : ℂ → ℂ)
    (hz : ∀ x ∈ Set.uIcc a b, L.Lam ((x : ℂ) + T * Complex.I) ≠ 0)
    (hh : ContinuousOn (fun x : ℝ => h ((x : ℂ) + T * Complex.I)) (Set.uIcc a b)) :
    IntervalIntegrable
      (fun x : ℝ => h ((x : ℂ) + T * Complex.I) * logDeriv L.Lam ((x : ℂ) + T * Complex.I))
      MeasureTheory.volume a b
```
**N119 `RH.BrandtTower.pairing_bound_full`** — LevelFull:147–157
```lean
theorem pairing_bound_full (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (v : Fin B.H → ℂ) :
    ‖B.ip v (B.T n *ᵥ v)‖ ≤
      sigma n * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass
        + (n.divisors.card : ℝ) * Real.sqrt n * (B.ip (B.cusp v) (B.cusp v)).re
```
**N120 `RH.LocalWeil.oddSectorPositive_windows_of_frickeParityGram`** — LocalWeil:433–448
```lean
theorem oddSectorPositive_windows_of_frickeParityGram {T : StripTarget} (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ)
    (F : RowFamily B T.toTarget) (ℓ N : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (h : FrickeParityGram B a' k F ℓ N) : OddWindowPositive (etaCoeff T) a' k N
```
**N121 `RH.PencilGaps.evenSectorPositive_of_eichlerGram_pol`** — PencilGaps:209–214
```lean
theorem evenSectorPositive_of_eichlerGram_pol (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, g (-u) = g u) → (∀ u, h (-u) = h u) →
      weil (conv g h) = (B.ip (v g) (v h)).re) :
    EvenSectorPositive
```
**N122 `RH.PencilGaps.oddSectorPositive_of_eichlerGram_pol`** — PencilGaps:216–221
```lean
theorem oddSectorPositive_of_eichlerGram_pol (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, g (-u) = -g u) → (∀ u, h (-u) = -h u) →
      weil (conv g h) = (B.ip (v g) (v h)).re) :
    OddSectorPositive
```
**N123 `RH.PencilGaps.evenSectorPositive_iff_exists_eichlerGram`** — PencilGaps:223–240
```lean
theorem evenSectorPositive_iff_exists_eichlerGram (hH : 0 < B.H) :
    EvenSectorPositive ↔ ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ),
      ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (v g) (v g)).re
```
**N124 `RH.PencilGaps.oddSectorPositive_iff_exists_eichlerGram`** — PencilGaps:242–259
```lean
theorem oddSectorPositive_iff_exists_eichlerGram (hH : 0 < B.H) :
    OddSectorPositive ↔ ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ),
      ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B.ip (v g) (v g)).re
```
**N125 `RH.PencilGaps.brandt_coefficient_bound`** — PencilGaps:368–374
```lean
theorem brandt_coefficient_bound (n : ℕ → ℕ) (k : ℕ) (t : ℝ) (u v : EuclideanSpace ℂ (Fin B.H)) :
    ‖inner ℂ u (((brandtTower B n).evolution k t : EuclideanSpace ℂ (Fin B.H) →L[ℂ]
      EuclideanSpace ℂ (Fin B.H)) v)‖ ≤ ‖u‖ * ‖v‖
```
**N126 `RH.PhotonRenorm.E_differentiable`** — PhotonRenorm:110–111
```lean
theorem E_differentiable : Differentiable ℂ E
```
**N127 `RH.PhotonRenorm.ward_two`** — PhotonRenorm:141–145
```lean
theorem ward_two {s : ℂ} (hs : 1 / 2 < s.re) :
    ward 0 2 s = 1 - 3 * ((2 : ℂ) ^ (-s) / heckePoly 0 2 s)
```
**N128 `RH.PhotonRenorm.ward_three`** — PhotonRenorm:147–150
```lean
theorem ward_three {s : ℂ} (hs : 1 / 2 < s.re) :
    ward 1 3 s = 1 - 3 * ((3 : ℂ) ^ (-s) / heckePoly 1 3 s)
```
**N129 `RH.PhotonRenorm.RenormalizedTower.toPhotonTower_locallyZeroFree`** (J2-deferred) — PhotonRenorm:216–220
```lean
theorem RenormalizedTower.toPhotonTower_locallyZeroFree (T : RenormalizedTower)
    (hzf : T.LocallyZeroFree) : T.toPhotonTower.LocallyZeroFree
```
**N130 `RH.DualCancel.dualCoeff_eq_zero_of_antisymm`** — PhotonSector:96–106
```lean
theorem dualCoeff_eq_zero_of_antisymm (c R : G → ℂ) (hR : ∀ g, R (-g) = R g)
    (hB : ∀ g, B c (-g) = -B c g) : dualCoeff c R = 0
```
**N131 `RH.DualCancel.sum_mul_char_eq_zero_of_antisymm`** — PhotonSector:133–148
```lean
theorem sum_mul_char_eq_zero_of_antisymm (c : G → ℂ) (hB : ∀ g, B c (-g) = -B c g)
    (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) : ∑ x, c x * χ x = 0
```
**N132 `RH.DualCancel.dualCoeff_char_eq_zero`** — PhotonSector:201–204
```lean
theorem dualCoeff_char_eq_zero (ψ : AddChar G ℂ) (hψ : ψ * ψ ≠ 1) (R : G → ℂ) :
    dualCoeff (fun x => ψ x) R = 0
```
**N133 `RH.DualCancel.mainCoeff_char`** — PhotonSector:206–217
```lean
theorem mainCoeff_char (ψ : AddChar G ℂ) (R : G → ℂ) :
    mainCoeff (fun x => ψ x) R = (Fintype.card G : ℂ) * ∑ g, ψ g * R g
```
**N134 `RH.PhotonSector.chiNeg3_ne_one`** — PhotonSector:241–247
```lean
theorem chiNeg3_ne_one : chiNeg3 ≠ 1
```
**N135 `RH.PhotonSector.riemannHypothesis_of_photonTower`** — PhotonSector:382–400
```lean
theorem riemannHypothesis_of_photonTower (T : PhotonTower) (hzf : T.LocallyZeroFree) :
    RiemannHypothesis
```
**N136 `RH.ScatteringChannel.Dscat_pos`** — ScatteringChannel:46–50
```lean
theorem Dscat_pos (p r : ℝ) (hp : 1 < p) : 0 < Dscat p r
```
**N137 `RH.BrandtTower.exists_level`** — Spectral:211–240
```lean
theorem exists_level (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0)
    (hmass : (B.ip P P).re = 6) :
    ∃ L : Bridge.CMWindow.Level, ∀ n, 0 < n → Nat.Coprime n p → L.coeff n = B.ip P (B.T n *ᵥ P)
```
**N138 `RH.SymmetricLevels.SymmetricLevelTower.toPhotonTower_locallyZeroFree`** (J2-deferred) — SymmetricLevels:123–126
```lean
theorem toPhotonTower_locallyZeroFree : T.toPhotonTower.LocallyZeroFree
```
**N139 `RH.HilbertPolya.signal_isBigO_of_lemmaA`** — TowerEvolution:76–89
```lean
theorem signal_isBigO_of_lemmaA {Tw : Tower E} {T : Target} {c : ℝ} (h : LemmaA Tw T c) :
    T.signal c =O[atTop] (fun x : ℝ => x ^ (1 / 2 + c))
```
**N140 `RH.WeilParity.archTerm_comp_neg`** — WeilParity:109–111
```lean
theorem archTerm_comp_neg (g : ℝ → ℝ) : archTerm (fun u => g (-u)) = archTerm g
```
**N141 `RH.WeilParity.archTerm_neg`** — WeilParity:133–136
```lean
theorem archTerm_neg (g : ℝ → ℝ) : archTerm (fun u => -g u) = -archTerm g
```
**N142 `RH.WeilParity.weil_add_odd`** — WeilParity:150–189
```lean
theorem weil_add_odd {f k : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hk : Continuous k) (hkc : HasCompactSupport k) (hodd : ∀ u, k (-u) = -k u) :
    weil (fun u => f u + k u) = weil f
```
**N143 `RH.WeilParity.conv_continuous`** — WeilParity:205–208
```lean
theorem conv_continuous {g k : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (hk : Continuous k) :
    Continuous (conv g k)
```
**N144 `RH.WeilParity.conv_hasCompactSupport`** — WeilParity:214–217
```lean
theorem conv_hasCompactSupport {g k : ℝ → ℝ} (hgc : HasCompactSupport g) (hkc : HasCompactSupport k) :
    HasCompactSupport (conv g k)
```
**N145 `RH.WeilParity.conv_square_blocks`** — WeilParity:262–269
```lean
theorem conv_square_blocks {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (ho : Continuous go) (hoc : HasCompactSupport go) (u : ℝ) :
    conv (fun y => ge y + go y) (fun y => ge y + go y) u =
      (conv ge ge u + conv go go u) + (conv ge go u + conv go ge u)
```
**N146 `RH.WeilParity.nonvanishing_of_ratio_bound`** — WeilParity:334–341
```lean
theorem nonvanishing_of_ratio_bound {g h w : ℂ} (hg : g ≠ 0) (hw : ‖w‖ < 1) (hratio : ‖h‖ ≤ ‖g‖) :
    g + w * h ≠ 0
```
**N147 `RH.WeilParity.blaschke_norm_le`** — WeilParity:351–359
```lean
theorem blaschke_norm_le {a z : ℂ} (ha : Complex.normSq a ≤ 1) (hz : Complex.normSq z ≤ 1) :
    ‖starRingEnd ℂ a + z‖ ≤ ‖1 + a * z‖
```
**N148 `RH.WeilWindow.brandt_primeTerm_window`** — WeilWindow:121–132
```lean
theorem brandt_primeTerm_window (F : RowFamily B T.toTarget) (hN : 0 < F.N) (hc : F.c = 6)
    {a' r' : ArithmeticFunction ℂ} (ha : etaCoeff T * a' = 1) (hr : rowCoeff F hN * r' = 1)
    (g : ℝ → ℝ) (hg : ∀ u, Real.log F.N ≤ |u| → g u = 0) :
    primeTermOf (etaCoeff T) a' g = primeTermOf (rowCoeff F hN) r' g
```
**N149 `RH.BrandtProbe.RowFamily.cuspMass_nonneg`** — BrandtProbe:65–65
```lean
lemma RowFamily.cuspMass_nonneg (r : F.R) : 0 ≤ F.cuspMass r
```
**N150 `RH.BrandtProbe.rows_short_sum_trivial`** — BrandtProbe:86–107
```lean
theorem rows_short_sum_trivial (hH : 0 < B.H) (K : ℕ) (hp : ∀ n, 0 < n → n < K → Nat.Coprime n p) (a : ℕ → ℂ) :
    ∑ r, ‖F.shortSum r a K‖ ≤
      (∑ n ∈ Finset.Ico 1 K, ‖a n‖ * (n.divisors.card : ℝ) * Real.sqrt n) * ∑ r, F.cuspMass r
```
**N151 `RH.BrandtProbe.rows_pairing_total`** — BrandtProbe:159–173
```lean
theorem rows_pairing_total (F : RowFamily B T) (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) :
    ∑ r, B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r) =
      ((sigma n * ‖B.ip (photon B.H) (F.rowVec F.principal)‖ ^ 2 / B.mass : ℝ) : ℂ) +
        ∑ r, B.ip (F.cuspRow r) (B.T n *ᵥ F.cuspRow r)
```
**N152 `RH.BrandtTower.pairing_bound_prime`** — BrandtTower:231–237
```lean
theorem pairing_bound_prime (hH : 0 < B.H) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (v : Fin B.H → ℂ) :
    ‖B.ip v (B.T ℓ *ᵥ v) - ((sigma ℓ * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ)‖ ≤
      2 * Real.sqrt ℓ * (B.ip (B.cusp v) (B.cusp v)).re
```
**N153 `RH.BrandtTower.pairing_bound`** — BrandtTower:548–561
```lean
theorem pairing_bound (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) :
    ‖B.ip v (B.T n *ᵥ v)‖ ≤
      sigma n * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass
        + (n.divisors.card : ℝ) * Real.sqrt n * (B.ip (B.cusp v) (B.cusp v)).re
```
**N154 `RH.DigammaSeries.hasSum_digamma_of_re_pos`** — FreeItems:334–463
```lean
lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant)
```
**N155 `RH.CMStrip.StripLevel.F_ne_zero_of_HB`** — HermiteBiehler:81–83
```lean
theorem StripLevel.F_ne_zero_of_HB (L : StripLevel T) {θ : ℝ} (hθ : 0 ≤ θ) (h : HBDominant L θ) {s : ℂ} (hs : θ < s.re) :
    L.F s ≠ 0
```
**N156 `RH.CMStrip.L_ne_zero_of_HBOn`** — HermiteBiehler:85–97
```lean
theorem L_ne_zero_of_HBOn (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hHB : ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, HBDominantOn (levels k) K)
    (s : ℂ) (hs : θ < s.re) : T.L s ≠ 0
```
**N157 `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit`** — Hurwitz:260–275
```lean
theorem riemannHypothesis_of_zeroFree_limit (L : ℂ → ℂ) (_hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F L atTop {s : ℂ | 1 / 2 < s.re}) :
    RiemannHypothesis
```
**N158 `RH.KreinLanger.opM_commute`** — KreinLanger:194–197
```lean
lemma opM_commute {M N : Matrix (Fin B.H) (Fin B.H) ℂ} (h : Commute M N) :
    Commute (opM B M) (opM B N)
```
**N159 `RH.KreinLanger.flow_add`** (J2-deferred) — KreinLanger:253–271
```lean
theorem flow_add (ℓ : ℕ) (s t : ℝ) : flow B ℓ (s + t) = flow B ℓ s * flow B ℓ t
```
**N160 `RH.KreinLanger.flow_zero`** (J2-deferred) — KreinLanger:273–281
```lean
theorem flow_zero (ℓ : ℕ) : flow B ℓ 0 = 1
```
**N161 `RH.KreinLanger.flowV_ip_isometry`** (J2-deferred) — KreinLanger:311–315
```lean
theorem flowV_ip_isometry (ℓ : ℕ) (t : ℝ) (u v : Fin B.H → ℂ) :
    B.ip (flowV B ℓ t u) (flowV B ℓ t v) = B.ip u v
```
**N162 `RH.KreinLanger.flowV_photon`** (J2-deferred) — KreinLanger:360–369
```lean
theorem flowV_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (t : ℝ) :
    flowV B ℓ t (photon B.H) = photon B.H
```
**N163 `RH.CMStrip.StripLevel.hEdge_integrable_of_boundary_zero_free`** — LevelExplicitEdges:388–399
```lean
theorem hEdge_integrable_of_boundary_zero_free {a b T T' : ℝ} (hab : a ≤ b) (h : ℂ → ℂ)
    (hz : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0) (hT' : |T'| = T)
    (hh : ContinuousOn (fun x : ℝ => h ((x : ℂ) + T' * Complex.I)) (Set.uIcc a b)) :
    IntervalIntegrable
      (fun x : ℝ => h ((x : ℂ) + T' * Complex.I) * logDeriv L.Lam ((x : ℂ) + T' * Complex.I))
      MeasureTheory.volume a b
```
**N164 `RH.PencilGaps.windowPositive_of_eichlerGram`** — PencilGaps:127–140
```lean
theorem windowPositive_of_eichlerGram (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ)
    (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      weilOf a a' k (conv g g) = B.ip (v g) (v g)) :
    WindowPositive a a' k N
```
**N165 `RH.PhotonRenorm.riemannHypothesis_of_renormalized`** — PhotonRenorm:222–225
```lean
theorem riemannHypothesis_of_renormalized (T : RenormalizedTower) (hzf : T.LocallyZeroFree) :
    RiemannHypothesis
```
**N166 `RH.DualCancel.sum_eq_zero_of_antisymm`** — PhotonSector:150–154
```lean
theorem sum_eq_zero_of_antisymm (c : G → ℂ) (hB : ∀ g, B c (-g) = -B c g) : ∑ x, c x = 0
```
**N167 `RH.DualCancel.main_weight_real_char_eq_zero`** — PhotonSector:181–186
```lean
theorem main_weight_real_char_eq_zero (c : G → ℂ) (hB : ∀ g, B c (-g) = -B c g)
    (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) : ∑ g, A c g * χ g = 0
```
**N168 `RH.PhotonSector.regularizedL_differentiable`** — PhotonSector:274–298
```lean
theorem regularizedL_differentiable : Differentiable ℂ regularizedL
```
**N169 `RH.PhotonSector.cm_char_cusp`** — PhotonSector:343–353
```lean
theorem cm_char_cusp {G : Type*} [AddCommGroup G] [Fintype G] (ψ : AddChar G ℂ) (hψ : ψ * ψ ≠ 1)
    (R : G → ℂ) :
    DualCancel.dualCoeff (fun x => ψ x) R = 0 ∧
      DualCancel.mainCoeff (fun x => ψ x) R = (Fintype.card G : ℂ) * ∑ g, ψ g * R g ∧
      ∑ x, ψ x = 0
```
**N170 `RH.ScatteringChannel.delta_add_eq`** — ScatteringChannel:52–63
```lean
theorem delta_add_eq (p r sgn : ℝ) (hp : 1 < p) :
    delta p r sgn + Real.log p / π =
      Real.log p / (2*π*Dscat p r) *
        (sgn*2*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)
          - 2*p*Real.cos (2*(r*Real.log p)) + 2)
```
**N171 `RH.ScatteringChannel.delta_sum`** — ScatteringChannel:134–142
```lean
theorem delta_sum (p r : ℝ) (hp : 1 < p) :
    delta p r 1 + delta p r (-1) =
      -2*Real.log p*p*(p - Real.cos (2*(r*Real.log p)))/(π*Dscat p r)
```
**N172 `RH.ScatteringChannel.delta_diff`** — ScatteringChannel:172–180
```lean
theorem delta_diff (p r : ℝ) (hp : 1 < p) :
    delta p r 1 - delta p r (-1) =
      2*Real.log p*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)/(π*Dscat p r)
```
**N173 `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels`** — SymmetricLevels:130–132
```lean
theorem riemannHypothesis_of_symmetricLevels (T : SymmetricLevelTower) : RiemannHypothesis
```
**N174 `RH.WeilParity.weil_comp_neg`** — WeilParity:113–116
```lean
theorem weil_comp_neg (g : ℝ → ℝ) : weil (fun u => g (-u)) = weil g
```
**N175 `RH.WeilParity.weil_neg`** — WeilParity:138–141
```lean
theorem weil_neg (g : ℝ → ℝ) : weil (fun u => -g u) = -weil g
```
**N176 `RH.WeilParity.weil_parity_split`** — WeilParity:271–288
```lean
theorem weil_parity_split {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) :
    weil (conv (fun y => ge y + go y) (fun y => ge y + go y)) =
      weil (fun u => conv ge ge u + conv go go u)
```
**N177 `RH.BrandtProbe.rows_pairing_bound`** — BrandtProbe:67–72
```lean
theorem rows_pairing_bound (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) :
    ∑ r, ‖B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)‖ ≤
      ∑ r, (sigma n * ‖B.ip (photon B.H) (F.rowVec r)‖ ^ 2 / B.mass
        + (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r)
```
**N178 `RH.BrandtProbe.row_pairing_bound_nonprincipal`** — BrandtProbe:74–80
```lean
theorem row_pairing_bound_nonprincipal (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (r : F.R)
    (hr : r ≠ F.principal) :
    ‖B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r
```
**N179 `RH.Ostmann.density_digamma_hasSum`** — FreeItems:477–482
```lean
theorem density_digamma_hasSum (z : ℂ) (hz : 0 < z.re) :
    HasSum (densityDigammaTerm z) (Complex.digamma z + Real.eulerMascheroniConstant)
```
**N180 `RH.CMStrip.L_ne_zero_of_HB`** — HermiteBiehler:99–108
```lean
theorem L_ne_zero_of_HB (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hHB : ∀ᶠ k in atTop, HBDominant (levels k) θ)
    (s : ℂ) (hs : θ < s.re) : T.L s ≠ 0
```
**N181 `RH.KreinLanger.flow_comm_of_commute`** (J2-deferred) — KreinLanger:227–238
```lean
theorem flow_comm_of_commute (ℓ : ℕ) (t : ℝ) (N : Matrix (Fin B.H) (Fin B.H) ℂ)
    (h : Commute (ham B ℓ) N) :
    Commute (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))
      (LinearMap.toContinuousLinearMap (opM B N))
```
**N182 `RH.KreinLanger.flowV_add`** (J2-deferred) — KreinLanger:317–322
```lean
theorem flowV_add (ℓ : ℕ) (s t : ℝ) : flowV B ℓ (s + t) = flowV B ℓ s ∘ₗ flowV B ℓ t
```
**N183 `RH.KreinLanger.flowV_zero`** (J2-deferred) — KreinLanger:324–328
```lean
theorem flowV_zero (ℓ : ℕ) : flowV B ℓ 0 = LinearMap.id
```
**N184 `RH.PencilGaps.windowPositive_of_eichlerGram_pol`** — PencilGaps:142–150
```lean
theorem windowPositive_of_eichlerGram_pol (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ)
    (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      (∀ u, Real.log N / 2 ≤ |u| → h u = 0) → weilOf a a' k (conv g h) = B.ip (v g) (v h)) :
    WindowPositive a a' k N
```
**N185 `RH.PencilGaps.windowPositive_iff_exists_eichlerGram`** — PencilGaps:152–174
```lean
theorem windowPositive_iff_exists_eichlerGram (hH : 0 < B.H) (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ) :
    WindowPositive a a' k N ↔ ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ),
      ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
        weilOf a a' k (conv g g) = B.ip (v g) (v g)
```
**N186 `RH.PencilGaps.L_ne_zero_of_windows_of_eichlerGram`** — PencilGaps:176–184
```lean
theorem L_ne_zero_of_windows_of_eichlerGram (T : StripTarget) (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ)
    (hW : WeilCriterionOf T a' k) (p : ℕ → ℕ) (B : ∀ N, BrandtTower (p N))
    (v : ∀ N, (ℝ → ℝ) → (Fin (B N).H → ℂ))
    (hG : ∀ N : ℕ, ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      weilOf (etaCoeff T) a' k (conv g g) = (B N).ip (v N g) (v N g))
    (s : ℂ) (hs : 1 / 2 < s.re) : T.L s ≠ 0
```
**N187 `RH.PhotonSector.cm_dual_cancel_orthogonal_photon`** — PhotonSector:332–341
```lean
theorem cm_dual_cancel_orthogonal_photon {G : Type*} [AddCommGroup G] [Fintype G] (c : G → ℂ)
    (hB : ∀ g, DualCancel.B c (-g) = -DualCancel.B c g) :
    ∑ x, c x = 0 ∧ ∑ g, DualCancel.A c g = 0
```
**N188 `RH.ScatteringChannel.delta_residual_le`** — ScatteringChannel:79–116
```lean
theorem delta_residual_le (p r sgn : ℝ) (hp : 4 ≤ p) (hsgn : |sgn| = 1) :
    |delta p r sgn + Real.log p / π| ≤ 3 * Real.log p / (π * Real.sqrt p)
```
**N189 `RH.ScatteringChannel.delta_sum_residual_le`** — ScatteringChannel:144–170
```lean
theorem delta_sum_residual_le (p r : ℝ) (hp : 1 < p) :
    |delta p r 1 + delta p r (-1) + 2*Real.log p/π| ≤ 2*Real.log p*(p+1)/(π*(p-1)^2)
```
**N190 `RH.ScatteringChannel.delta_diff_le`** — ScatteringChannel:182–201
```lean
theorem delta_diff_le (p r : ℝ) (hp : 1 < p) :
    |delta p r 1 - delta p r (-1)| ≤ 2*Real.log p*Real.sqrt p/(π*(p-1))
```
**N191 `RH.WeilParity.weil_odd`** — WeilParity:143–148
```lean
theorem weil_odd {g : ℝ → ℝ} (hg : ∀ u, g (-u) = -g u) : weil g = 0
```
**N192 `RH.WeilParity.weil_lee_yang_partition`** — WeilParity:305–316
```lean
theorem weil_lee_yang_partition {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) (z : ℝ) :
    parityZ ge go z = weil (fun u => conv ge ge u + z ^ 2 * conv go go u)
```
**N193 `RH.WeilParity.weilPositive_of_sectors`** — WeilParity:476–493
```lean
theorem weilPositive_of_sectors (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (heven : EvenSectorPositive) (hodd : OddSectorPositive) : WeilPositive
```
**N194 `RH.BrandtProbe.row_coeff_bound`** — BrandtProbe:180–198
```lean
theorem row_coeff_bound (F : RowFamily B T) (hH : 0 < B.H) (r : F.R) (hr : r ≠ F.principal)
    (hmass : F.cuspMass r ≤ 6) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) :
    ‖F.coeff r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)
```
**N195 `RH.Ostmann.density_digamma_tail_bound`** — FreeItems:484–505
```lean
theorem density_digamma_tail_bound (z : ℂ) (hz : 1 / 8 ≤ z.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖ ≤
      8 * (‖z‖ + 1) / N
```
**N196 `RH.KreinLanger.flow_comm_T`** (J2-deferred) — KreinLanger:240–245
```lean
theorem flow_comm_T (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (t : ℝ) (n : ℕ) (hn : 0 < n) :
    Commute (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))
      (LinearMap.toContinuousLinearMap (B.Op n))
```
**N197 `RH.KreinLanger.flow_comm_W`** (J2-deferred) — KreinLanger:247–251
```lean
theorem flow_comm_W (ℓ : ℕ) (t : ℝ) :
    Commute (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))
      (LinearMap.toContinuousLinearMap (B.Op p))
```
**N198 `RH.KreinLanger.flowV_comm_of_commute`** (J2-deferred) — KreinLanger:330–348
```lean
theorem flowV_comm_of_commute (ℓ : ℕ) (t : ℝ) (N : Matrix (Fin B.H) (Fin B.H) ℂ)
    (h : Commute (ham B ℓ) N) (u : Fin B.H → ℂ) :
    flowV B ℓ t (N *ᵥ u) = N *ᵥ flowV B ℓ t u
```
**N199 `RH.KreinLanger.windowPositive_of_eichlerRealisation`** — KreinLanger:447–456
```lean
theorem windowPositive_of_eichlerRealisation (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ)
    (Q : (ℝ → ℝ) → (ℝ → ℝ) → ℂ) (hQ : EichlerRealisation B Q)
    (hwin : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      (∀ u, Real.log N / 2 ≤ |u| → h u = 0) → weilOf a a' k (conv g h) = Q g h) :
    WindowPositive a a' k N
```
**N200 `RH.KreinLanger.brandtFlow_kernelMatIp_stationary`** (J2-deferred) — KreinLanger:503–506
```lean
theorem brandtFlow_kernelMatIp_stationary (ℓ : ℕ) {m : ℕ} (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) (i j : Fin m) :
    kernelMatIp B (flowV B ℓ) e₀ t i j = B.ip e₀ (flowV B ℓ (t j - t i) e₀)
```
**N201 `RH.ScatteringChannel.delta_tendsto`** — ScatteringChannel:118–132
```lean
theorem delta_tendsto (r sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun p : ℝ => delta p r sgn + Real.log p / π) atTop (𝓝 0)
```
**N202 `RH.WeilParity.parity_oddPart_zero`** — WeilParity:318–324
```lean
theorem parity_oddPart_zero {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) (z : ℝ) :
    (parityZ ge go z - parityZ ge go (-z)) / 2 = 0
```
**N203 `RH.WeilParity.riemannHypothesis_of_sectors`** — WeilParity:499–505
```lean
theorem riemannHypothesis_of_sectors (hW : WeilCriterion)
    (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (heven : EvenSectorPositive) (hodd : OddSectorPositive) : RiemannHypothesis
```
**N204 `RH.Ostmann.sharp_digamma_strip`** — FreeItems:508–599
```lean
theorem sharp_digamma_strip (z : ℂ) (hz : 1 / 8 ≤ z.re) (hz3 : z.re ≤ 3) :
    ‖Complex.digamma z - (Real.log (|z.im| + 2) : ℂ)‖ ≤
      59 + |Real.eulerMascheroniConstant|
```
**N205 `RH.KreinLanger.flowV_comm_T`** (J2-deferred) — KreinLanger:350–353
```lean
theorem flowV_comm_T (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (t : ℝ) (n : ℕ) (hn : 0 < n)
    (u : Fin B.H → ℂ) : flowV B ℓ t (B.T n *ᵥ u) = B.T n *ᵥ flowV B ℓ t u
```
**N206 `RH.KreinLanger.flowV_comm_W`** (J2-deferred) — KreinLanger:355–358
```lean
theorem flowV_comm_W (ℓ : ℕ) (t : ℝ) (u : Fin B.H → ℂ) :
    flowV B ℓ t (B.T p *ᵥ u) = B.T p *ᵥ flowV B ℓ t u
```
**N207 `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors`** — PencilGaps:261–271
```lean
theorem riemannHypothesis_of_eichlerGram_sectors (hW : WeilCriterion)
    (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (ve : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hGe : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (ve g) (ve g)).re)
    (vo : (ℝ → ℝ) → (Fin B'.H → ℂ))
    (hGo : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B'.ip (vo g) (vo g)).re) :
    RiemannHypothesis
```
**N208 `RH.WeilParity.parity_nonvanishing`** — WeilParity:361–372
```lean
theorem parity_nonvanishing {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) {w : ℂ} (hw : ‖w‖ < 1)
    (hg : (((parityZ ge go 1 + parityZ ge go (-1)) / 2 : ℝ) : ℂ) ≠ 0) :
    (((parityZ ge go 1 + parityZ ge go (-1)) / 2 : ℝ) : ℂ) +
      w * (((parityZ ge go 1 - parityZ ge go (-1)) / 2 : ℝ) : ℂ) ≠ 0
```
**N209 `RH.FreeItems.archWeight_abs_le`** — FreeItems:807–827
```lean
theorem archWeight_abs_le (r : ℝ) :
    |archWeight r| ≤ (59 + |Real.eulerMascheroniConstant|) + Real.log (|r| / 2 + 2)
```
**N210 `RH.KreinLanger.flowV_pen_isometry`** (J2-deferred) — KreinLanger:371–375
```lean
theorem flowV_pen_isometry (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (ℓ' : ℕ) (hℓ'0 : 0 < ℓ') (t : ℝ)
    (u v : Fin B.H → ℂ) : B.pen ℓ' (flowV B ℓ t u) (flowV B ℓ t v) = B.pen ℓ' u v
```
**N211 `RH.FreeItems.archWeight_abs_le_linear`** — FreeItems:850–858
```lean
lemma archWeight_abs_le_linear (r : ℝ) :
    |archWeight r| ≤ (60 + |Real.eulerMascheroniConstant|) * (1 + |r|)
```
**N212 `RH.KreinLanger.brandtFlow_kernelMat_stationary`** (J2-deferred) — KreinLanger:489–494
```lean
theorem brandtFlow_kernelMat_stationary (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (ℓ' : ℕ) (hℓ'0 : 0 < ℓ')
    {m : ℕ} (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) (i j : Fin m) :
    kernelMat B ℓ' (flowV B ℓ) e₀ t i j = B.pen ℓ' e₀ (flowV B ℓ (t j - t i) e₀)
```
**N213 `RH.FreeItems.archIntegrable_of_isTest`** — FreeItems:884–890
```lean
theorem archIntegrable_of_isTest (f : ℝ → ℝ) (hf : IsTest f) : ArchIntegrable f
```
**N214 `RH.FreeItems.archIntegrable_conv`** — FreeItems:901–903
```lean
theorem archIntegrable_conv {g : ℝ → ℝ} (hg : IsTest g) : ArchIntegrable (conv g g)
```

## 10. Gate A read-back and drops (2026-10-29)

Blind read-back: `dag/readbacks/2026-10-29_unit8_brandt.md` (two Opus auditors, Lean only; 179/191 OK, no statement false).
Dropped at Tom's word ("drop the ones that don't work"), ledger rows → `dropped` with the reason, stubs, registry entries,
blueprint lines and `units/unit8.json` entries removed, lock regenerated (407):
- N55 `RH.PhotonRenorm.renormalizedTower_exists`, N67 `RH.PhotonSector.photonTower_exists`,
  N74 `RH.SymmetricLevels.symmetricLevelTower_exists`: unconditional RH-strength targets (each equivalent to RH together with
  RH for L(χ₋₃) on Re s > ½), open in source. §5 is now empty.
- `RH.CMStrip.L_ne_zero_of_HB`, `RH.CMStrip.L_ne_zero_of_HBOn`, `RH.CMStrip.StripLevel.F_ne_zero_of_HB`: the domination
  hypothesis cannot hold for θ < 1 (real coefficients give equal completed norms on Re s = 1; the source's own Correction
  note, HermiteBiehler.lean:29). Checked by the orchestrator against the stub and the definition. The bundle
  `Def_RH_CMStrip_HBDominant` stays: two other stubs import it.
Unit 8 now freezes 185 statements, none open in source; in the dry run 183 of them build (the two that wait for the held
`toPhotonTower` bundles are unchanged). Removal only, so no second read-back.
