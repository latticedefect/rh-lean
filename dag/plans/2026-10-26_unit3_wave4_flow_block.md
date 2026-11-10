> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 3, the deferred Krein–Langer flow block: inventory (plan addendum)

**Inventory for Tom to confirm. Not statements, not generated code.** Nothing here touches `Theorems/`, `Definitions/`,
`Solutions/`, `scripts/pipeline/units/unit3.json` or `gen.py`.

Date 2026-10-26 · Source `intake/raw/brandt_bridge/BrandtBridge/KreinLanger.lean` and `TowerEvolution.lean` (byte-identical
to `new-physics/brandt_bridge` at 406163015, Lean v4.34.1, Mathlib d13f23b7) · Target pin Lean v4.33.1 / Mathlib 0df444a ·
Stage 1 graph `unit2/decl_graph.jsonl` and Stage 2 spans `sketch_info.KreinLanger.jsonl` (the unit-3 scratch copies).
Context: plan `dag/plans/2026-10-25_unit3_finite_level.md` §6 J5 (the block was deferred), §7 (KreinLanger: 37 declarations
left in intake = these 35 + `W_sq` + `windowPositive_of_eichlerRealisation`). Prepared on `replan/unit3-wave3` after the
wave-3 Gate A commit.

## 0. Summary

- **35 declarations** (the J5 list): **4 definitions** (`opM`, `hamTower`, `flow`, `flowV`) and **31 theorems**.
- **Axioms, printed by Lean on the built source tree** (`lake env lean` in `new-physics/brandt_bridge`, scratch file
  `flow_axioms.lean`): **35 × `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`**. Also printed:
  `HilbertPolya.Tower.evolution`, `Tower.evolution_coe` and `coefficient_bound`, each standard.
- **New bundles: 4.** Three from KreinLanger (`Def_RH_KreinLanger_OpM`, `Def_RH_KreinLanger_HamTower`,
  `Def_RH_KreinLanger_Flow` with `flow` and `flowV`) and one from TowerEvolution (`Def_RH_HilbertPolya_Tower` with `Tower`
  and `evolution`). Six definitions in all: the 4 of the block plus the structure `Tower` and the def `evolution`.
- **Nodes: 31**, all tier Theorem, all in `RH.KreinLanger`. They would be plan N127–N157 in the processing order of §4.
- **J2 cases: 1.** `hamTower`'s body cites `opM_isSymmetric` (a new node of this block) and `ham_selfAdjoint_ip` (N56,
  sealed). No other definition cites a theorem: `opM`, `flow`, `flowV`, `Tower` and `evolution` cite only definitions and
  Mathlib.
- **Waves: 2**, forced by J2(i) as in plan §8.
  - Wave 4: bundle OpM and 10 nodes.
  - Wave 5: bundles HilbertPolya_Tower, HamTower and Flow, and 21 nodes. HamTower's Gate A waits until
    `opM_isSymmetric` is sealed.
- **Edges into sealed nodes: 11.**
  - Unit 3 wave 1: `T_comm_prime`, `ham_selfAdjoint_ip`, `ham_photon`, `kernelMat_stationary`,
    `kernel_card_negEigen_le_one`, `kernelMatIp_stationary`, `kernel_posSemidef`.
  - Unit 2/2b: `ip_mulVec_left`, `ip_eq_inner`, `fromE_toE`, `toE_fromE`.
  - `ham_selfAdjoint_ip` (one of the 7) is cited only in J2, through the HamTower bundle.
  - No outside declaration uses any of the 35.
- **Inline cross-module helpers: 2.** `HilbertPolya.Tower.evolution_coe` goes in `flow_coe`'s solution and
  `HilbertPolya.coefficient_bound` in `flow_coefficient_bound`'s. Each has one user in the block (§3).
- **Mathlib names at the pin.** Every dotted identifier in the block's source text plus the `flow_add` patch was
  `#check`ed at 0df444a: 57 tokens, 50 resolve. The 7 failures are local names, not Mathlib: `T.A`, `T.evolution`,
  `T.selfAdjoint`, `Tower.evolution`, `Tower.evolution_coe`, `hH'.eigenvalues`, and the option name
  `synthInstance.maxHeartbeats`. Resolution is not elaboration: whether each proof elaborates at the pin is a Gate B
  matter.
- **Forbidden constructs:** one, `set_option synthInstance.maxHeartbeats 400000 in` before `flow_add`
  (KreinLanger:253). §5 covers the recorded patch and a Gate A trap that it does not cover.

## 1. The 35 declarations

Key to the columns:
- **cites** comes from the Stage 1 graph (type and value dependencies) together with the Stage 2 references inside the
  span, so `rfl` lemmas used by `rw`/`simp` are caught.
  - "flow block" lists the members of the 35 that a declaration cites.
  - "sealed nodes" lists `sealed/` statements already on main.
  - In the bundle column, `BT_*` is `Def_RH_BrandtTower_*`, `KL_*` is `Def_RH_KreinLanger_*`, and `HP.*` is the
    TowerEvolution declarations `HilbertPolya.*`.
- **wave · level:** the level is the longest chain of in-block theorem dependencies.
- **axioms:** as printed on the source tree.

| # | declaration | kind | lines | gist | cites: flow block | cites: sealed nodes | cites: bundles (BrandtTower_*, KreinLanger_*) / TowerEvolution | proposed | wave · level | blueprint label | axioms |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `ham_comm_T` | theorem | 164–168 | H_ℓ commutes with T n (n > 0, ℓ prime, ℓ ∤ p) | — | `T_comm_prime` | KL_Ham, BT_Tower | node `RH.KreinLanger.ham_comm_T` | 4 · 0 | `thm:kreinlanger-ham-comm-t` | propext,Classical.choice,Quot.sound |
| 2 | `ham_comm_W` | theorem | 170–173 | H_ℓ commutes with W = T p | — | — | KL_Ham, BT_Tower | node `RH.KreinLanger.ham_comm_W` | 4 · 0 | `thm:kreinlanger-ham-comm-w` | propext,Classical.choice,Quot.sound |
| 3 | `W_ip_isometry` | theorem | 118–120 | W is an ip-isometry | — | `ip_mulVec_left` | BT_Metric, BT_Tower | node `RH.KreinLanger.W_ip_isometry` | 4 · 0 | `thm:kreinlanger-w-ip-isometry` | propext,Classical.choice,Quot.sound |
| 4 | `W_pen_isometry` | theorem | 122–127 | W preserves pen ℓ | `W_ip_isometry` | — | BT_Metric, BT_Pencil, BT_Tower | node `RH.KreinLanger.W_pen_isometry` | 4 · 1 | `thm:kreinlanger-w-pen-isometry` | propext,Classical.choice,Quot.sound |
| 5 | `opM` | def | 177–180 | M ↦ toE ∘ M ∘ fromE | — | — | BT_Euclid, BT_Tower | bundle `Def_RH_KreinLanger_OpM` | 4 · — | — | propext,Classical.choice,Quot.sound |
| 6 | `opM_T` | theorem | 182–182 | opM (T n) = Op n (rfl) | `opM` | — | BT_Euclid, BT_Tower | node `RH.KreinLanger.opM_T` | 4 · 0 | `thm:kreinlanger-opm-t` | propext,Classical.choice,Quot.sound |
| 7 | `opM_toE` | theorem | 184–186 | opM M (toE v) = toE (M v) | `opM` | `fromE_toE` | BT_Euclid, BT_Tower | node `RH.KreinLanger.opM_toE` | 4 · 0 | `thm:kreinlanger-opm-toe` | propext,Classical.choice,Quot.sound |
| 8 | `opM_mul` | theorem | 188–192 | opM (M N) = opM M · opM N | `opM`, `opM_toE` | `toE_fromE` | BT_Euclid, BT_Tower | node `RH.KreinLanger.opM_mul` | 4 · 1 | `thm:kreinlanger-opm-mul` | propext,Classical.choice,Quot.sound |
| 9 | `opM_commute` | theorem | 194–197 | commuting matrices give commuting operators | `opM`, `opM_mul` | — | BT_Tower | node `RH.KreinLanger.opM_commute` | 4 · 2 | `thm:kreinlanger-opm-commute` | propext,Classical.choice,Quot.sound |
| 10 | `opM_isSymmetric` | theorem | 199–209 | ip-self-adjoint M gives a symmetric opM M | `opM`, `opM_toE` | `ip_eq_inner`, `toE_fromE` | BT_Euclid, BT_Metric, BT_Tower | node `RH.KreinLanger.opM_isSymmetric` | 4 · 1 | `thm:kreinlanger-opm-issymmetric` | propext,Classical.choice,Quot.sound |
| 11 | `hamTower` | def | 211–216 | k ↦ opM (H_{ℓ k}) as a HilbertPolya.Tower | `opM`, `opM_isSymmetric` | `ham_selfAdjoint_ip` | KL_Ham, BT_Tower, HP.Tower, HP.Tower.mk | bundle `Def_RH_KreinLanger_HamTower` | 5 · — | — | propext,Classical.choice,Quot.sound |
| 12 | `flow` | def | 218–220 | e^{itH_ℓ} = (hamTower (fun _ => ℓ)).evolution 0 t | `hamTower` | — | BT_Tower, HP.Tower.evolution | bundle `Def_RH_KreinLanger_Flow` | 5 · — | — | propext,Classical.choice,Quot.sound |
| 13 | `flow_coe` | theorem | 222–225 | flow ℓ t = exp(i·t·opM H_ℓ) | `flow`, `hamTower`, `opM` | — | KL_Ham, BT_Tower, HP.Tower.evolution_coe | node `RH.KreinLanger.flow_coe` | 5 · 0 | `thm:kreinlanger-flow-coe` | propext,Classical.choice,Quot.sound |
| 14 | `flow_comm_of_commute` | theorem | 227–238 | N commuting with H_ℓ ⇒ flow commutes with opM N | `flow`, `flow_coe`, `opM`, `opM_commute` | — | KL_Ham, BT_Tower | node `RH.KreinLanger.flow_comm_of_commute` | 5 · 3 | `thm:kreinlanger-flow-comm-of-commute` | propext,Classical.choice,Quot.sound |
| 15 | `flow_comm_T` | theorem | 240–245 | flow commutes with Op n | `flow`, `flow_comm_of_commute`, `ham_comm_T` | — | BT_Euclid, BT_Tower | node `RH.KreinLanger.flow_comm_T` | 5 · 4 | `thm:kreinlanger-flow-comm-t` | propext,Classical.choice,Quot.sound |
| 16 | `flow_comm_W` | theorem | 247–251 | flow commutes with Op p | `flow`, `flow_comm_of_commute`, `ham_comm_W` | — | BT_Euclid, BT_Tower | node `RH.KreinLanger.flow_comm_W` | 5 · 4 | `thm:kreinlanger-flow-comm-w` | propext,Classical.choice,Quot.sound |
| 17 | `flow_add` | theorem | 254–271 | group law (source: synthInstance raise; recorded patch) | `flow`, `flow_coe`, `opM` | — | KL_Ham, BT_Tower | node `RH.KreinLanger.flow_add` | 5 · 1 | `thm:kreinlanger-flow-add` | propext,Classical.choice,Quot.sound |
| 18 | `flow_zero` | theorem | 273–281 | flow ℓ 0 = 1 | `flow`, `flow_coe`, `opM` | — | KL_Ham, BT_Tower | node `RH.KreinLanger.flow_zero` | 5 · 1 | `thm:kreinlanger-flow-zero` | propext,Classical.choice,Quot.sound |
| 19 | `exp_apply_of_ker` | theorem | 285–296 | X x = 0 ⇒ exp X x = x (any complete normed ℂ-space) | — | — | — (Mathlib only) | node `RH.KreinLanger.exp_apply_of_ker` | 4 · 0 | `thm:kreinlanger-exp-apply-of-ker` | propext,Classical.choice,Quot.sound |
| 20 | `flowV` | def | 298–300 | fromE ∘ flow ∘ toE on ℂ^H | `flow` | — | BT_Euclid, BT_Tower | bundle `Def_RH_KreinLanger_Flow` | 5 · — | — | propext,Classical.choice,Quot.sound |
| 21 | `flowV_apply` | theorem | 302–304 | unfolding (rfl) | `flow`, `flowV` | — | BT_Euclid, BT_Tower | node `RH.KreinLanger.flowV_apply` | 5 · 0 | `thm:kreinlanger-flowv-apply` | propext,Classical.choice,Quot.sound |
| 22 | `toE_flowV` | theorem | 306–309 | toE (flowV u) = flow (toE u) | `flow`, `flowV`, `flowV_apply` | `toE_fromE` | BT_Euclid, BT_Tower | node `RH.KreinLanger.toE_flowV` | 5 · 1 | `thm:kreinlanger-toe-flowv` | propext,Classical.choice,Quot.sound |
| 23 | `flowV_ip_isometry` | theorem | 311–315 | flowV is ip-unitary | `flow`, `flowV`, `toE_flowV` | `ip_eq_inner` | BT_Euclid, BT_Metric, BT_Tower | node `RH.KreinLanger.flowV_ip_isometry` | 5 · 2 | `thm:kreinlanger-flowv-ip-isometry` | propext,Classical.choice,Quot.sound |
| 24 | `flowV_add` | theorem | 317–322 | group law on ℂ^H | `flow`, `flowV`, `flowV_apply`, `flow_add` | `toE_fromE` | BT_Euclid, BT_Tower | node `RH.KreinLanger.flowV_add` | 5 · 2 | `thm:kreinlanger-flowv-add` | propext,Classical.choice,Quot.sound |
| 25 | `flowV_zero` | theorem | 324–328 | flowV ℓ 0 = id | `flow`, `flowV`, `flowV_apply`, `flow_zero` | `fromE_toE` | BT_Euclid, BT_Tower | node `RH.KreinLanger.flowV_zero` | 5 · 2 | `thm:kreinlanger-flowv-zero` | propext,Classical.choice,Quot.sound |
| 26 | `flowV_comm_of_commute` | theorem | 330–348 | N commuting with H_ℓ commutes with flowV | `flow`, `flowV`, `flow_comm_of_commute`, `opM`, `opM_toE`, `toE_flowV` | `fromE_toE` | BT_Euclid, KL_Ham, BT_Tower | node `RH.KreinLanger.flowV_comm_of_commute` | 5 · 4 | `thm:kreinlanger-flowv-comm-of-commute` | propext,Classical.choice,Quot.sound |
| 27 | `flowV_comm_T` | theorem | 350–353 | flowV commutes with T n | `flowV`, `flowV_comm_of_commute`, `ham_comm_T` | — | BT_Tower | node `RH.KreinLanger.flowV_comm_T` | 5 · 5 | `thm:kreinlanger-flowv-comm-t` | propext,Classical.choice,Quot.sound |
| 28 | `flowV_comm_W` | theorem | 355–358 | flowV commutes with W | `flowV`, `flowV_comm_of_commute`, `ham_comm_W` | — | BT_Tower | node `RH.KreinLanger.flowV_comm_W` | 5 · 5 | `thm:kreinlanger-flowv-comm-w` | propext,Classical.choice,Quot.sound |
| 29 | `flowV_photon` | theorem | 360–369 | flowV fixes the photon | `exp_apply_of_ker`, `flow`, `flowV`, `flowV_apply`, `flow_coe`, `opM`, `opM_toE` | `fromE_toE`, `ham_photon` | BT_Euclid, KL_Ham, BT_Tower | node `RH.KreinLanger.flowV_photon` | 5 · 1 | `thm:kreinlanger-flowv-photon` | propext,Classical.choice,Quot.sound |
| 30 | `flowV_pen_isometry` | theorem | 371–375 | flowV preserves pen ℓ′ | `flowV`, `flowV_comm_T`, `flowV_ip_isometry` | — | BT_Metric, BT_Pencil, BT_Tower | node `RH.KreinLanger.flowV_pen_isometry` | 5 · 6 | `thm:kreinlanger-flowv-pen-isometry` | propext,Classical.choice,Quot.sound |
| 31 | `flow_coefficient_bound` | theorem | 484–487 | ‖⟪u, flow v⟫‖ ≤ ‖u‖‖v‖ | `flow`, `hamTower` | — | BT_Tower, HP.coefficient_bound | node `RH.KreinLanger.flow_coefficient_bound` | 5 · 0 | `thm:kreinlanger-flow-coefficient-bound` | propext,Classical.choice,Quot.sound |
| 32 | `brandtFlow_kernelMat_stationary` | theorem | 489–494 | pencil kernel of flowV is stationary | `flowV`, `flowV_add`, `flowV_pen_isometry` | `kernelMat_stationary` | KL_Kernel, BT_Pencil, BT_Tower | node `RH.KreinLanger.brandtFlow_kernelMat_stationary` | 5 · 7 | `thm:kreinlanger-brandtflow-kernelmat-stationary` | propext,Classical.choice,Quot.sound |
| 33 | `brandtFlow_kernel_card_negEigen_le_one` | theorem | 496–501 | pencil kernel of flowV has ≤ 1 negative eigenvalue | `flowV` | `kernel_card_negEigen_le_one` | KL_Kernel, BT_Tower | node `RH.KreinLanger.brandtFlow_kernel_card_negEigen_le_one` | 5 · 0 | `thm:kreinlanger-brandtflow-kernel-card-negeigen-le-one` | propext,Classical.choice,Quot.sound |
| 34 | `brandtFlow_kernelMatIp_stationary` | theorem | 503–506 | Eichler kernel of flowV is stationary | `flowV`, `flowV_add`, `flowV_ip_isometry` | `kernelMatIp_stationary` | KL_Kernel, BT_Metric, BT_Tower | node `RH.KreinLanger.brandtFlow_kernelMatIp_stationary` | 5 · 3 | `thm:kreinlanger-brandtflow-kernelmatip-stationary` | propext,Classical.choice,Quot.sound |
| 35 | `brandtFlow_kernel_posSemidef` | theorem | 508–510 | Eichler kernel of flowV is PSD | `flowV` | `kernel_posSemidef` | KL_Kernel, BT_Tower | node `RH.KreinLanger.brandtFlow_kernel_posSemidef` | 5 · 0 | `thm:kreinlanger-brandtflow-kernel-possemidef` | propext,Classical.choice,Quot.sound |


## 2. Bundles (one per concept)

| new bundle | contents (source lines) | namespace | wave | cites a theorem (J2)? | notes |
|---|---|---|---|---|---|
| `Def_RH_KreinLanger_OpM` | `opM` (KreinLanger:177-180) | `RH.KreinLanger` | 4 | no (defs `toE`, `fromE`, `Matrix.mulVecLin`) | imports BT_Tower, BT_Euclid by the module closure |
| `Def_RH_HilbertPolya_Tower` | structure `Tower` (TowerEvolution:43-46), `Tower.evolution` (50-54) | `RH.HilbertPolya` | 5 | no (`selfAdjoint.expUnitary`, `IsSelfAdjoint.smul`: Mathlib) | TowerEvolution imports `BrandtBridge.Target`, so the bundle imports `Def_RH_Target`; it carries the module's `open scoped Classical InnerProductSpace`. Could be wave 4: it cites nothing; wave 5 keeps it next to its only users |
| `Def_RH_KreinLanger_HamTower` | `hamTower` (KreinLanger:211-216) | `RH.KreinLanger` | 5 | **yes**: `selfAdjoint` field proof cites `opM_isSymmetric` (new node, wave 4) and `ham_selfAdjoint_ip` (N56, sealed) | gen.py's J2 rule imports both stubs and refuses while either is `by sorry`, so this bundle cannot be generated in wave 4 |
| `Def_RH_KreinLanger_Flow` | `flow` (218-220), `flowV` (298-300) | `RH.KreinLanger` | 5 | no (`flow` cites the defs `hamTower` and `Tower.evolution`; `flowV` cites `flow`, `toE`, `fromE`) | must come after HamTower in `unit3.json`'s bundle order (same module: a bundle imports the earlier bundles of its module) |

Alternative: `hamTower`, `flow` and `flowV` in one bundle (`Def_RH_KreinLanger_Flow`). The J2 import and the wave are the same
either way. The plan's per-concept rule gives two bundles.

## 3. TowerEvolution

- **The dependency.** The block needs `HilbertPolya.Tower` because `hamTower` is a `Tower`. It needs
  `HilbertPolya.Tower.evolution` because `flow` is `(hamTower B fun _ => ℓ).evolution 0 t`.
  - These go in a bundle of their own, `Def_RH_HilbertPolya_Tower`. TowerEvolution is a separate source module, already
    in the project import closure of KreinLanger.
  - The bundle's Stage 2 facts exist (`sketch_info.TowerEvolution.jsonl`).
- **The two theorems.**
  - `Tower.evolution_coe` (TowerEvolution:56-58) is cited only by `flow_coe`.
  - `coefficient_bound` (60-65) is cited only by `flow_coefficient_bound` in the block. In intake it is also used by
    `signal_isBigO_of_lemmaA` and by `PencilGaps.brandt_coefficient_bound`.
  - The proposal is to inline both by J1, as private copies, the same way as the Window helpers in N75.
  - Alternative: promote them as nodes `RH.HilbertPolya.Tower.evolution_coe` and `RH.HilbertPolya.coefficient_bound`
    (wave 5, level 0). That would be +2 nodes, and `coefficient_bound` is the Lemma-A side that unit 5 may want.
- **Left in intake:** `LemmaA` and `signal_isBigO_of_lemmaA`, as in plan §7.

## 4. Processing order (J2(i): two Gate-A waves)

Levels count only in-block theorem dependencies. The N numbers continue the unit-3 numbering, which stops at 126.

**Wave 4, Gate A:** bundle `Def_RH_KreinLanger_OpM` and 10 statements.
- Level 0: N127 `ham_comm_T`, N128 `ham_comm_W`, N129 `W_ip_isometry`, N130 `opM_T`, N131 `opM_toE`,
  N132 `exp_apply_of_ker`.
- Level 1: N133 `W_pen_isometry`, N134 `opM_mul`, N135 `opM_isSymmetric`.
- Level 2: N136 `opM_commute`.
- Gate B in level order. The sealing of N135 is what unblocks wave 5.

**Wave 5, Gate A:** bundles `Def_RH_HilbertPolya_Tower`, `Def_RH_KreinLanger_HamTower` (J2) and `Def_RH_KreinLanger_Flow`,
and 21 statements.
- Level 0: N137 `flow_coe`, N138 `flowV_apply`, N139 `flow_coefficient_bound`,
  N140 `brandtFlow_kernel_card_negEigen_le_one`, N141 `brandtFlow_kernel_posSemidef`.
- Level 1: N142 `flow_add`, N143 `flow_zero`, N144 `toE_flowV`, N145 `flowV_photon`.
- Level 2: N146 `flowV_ip_isometry`, N147 `flowV_add`, N148 `flowV_zero`.
- Level 3: N149 `flow_comm_of_commute`, N150 `brandtFlow_kernelMatIp_stationary`.
- Level 4: N151 `flow_comm_T`, N152 `flow_comm_W`, N153 `flowV_comm_of_commute`.
- Level 5: N154 `flowV_comm_T`, N155 `flowV_comm_W`.
- Level 6: N156 `flowV_pen_isometry`.
- Level 7: N157 `brandtFlow_kernelMat_stationary`.
- Gate B in level order.

**Why some theorems are nodes.**
- All 31 theorems are promoted because the source's item list names them (the J5 list; the J8 analogue).
- Strict J1 would instead inline the 8 theorems with exactly one node user: `W_ip_isometry` (in N133), `opM_mul` (N136),
  `opM_commute` (N149), `flow_add` (N147), `flow_zero` (N148), `exp_apply_of_ker` (N145), `flowV_comm_T` (N156) and
  `flowV_pen_isometry` (N157). That gives −8 nodes.
- `opM_isSymmetric` has no node user but must be a node, because the HamTower bundle cites it (J2).
- Two theorems are `rfl` unfoldings: `opM_T` (no user in the block) and `flowV_apply` (4 users). They could live in their
  bundles as trivial lemmas, like `llc_re` in `Def_RH_CMStrip_Window`. That gives −2 nodes.

**Under J2(ii)** (Def-embedded theorems), waves 4 and 5 collapse into one, but `opM_isSymmetric` would then be duplicated
inside the HamTower bundle.

**Branches.** `replan/unit3-wave4`, then `node/unit3-wave4`, then `replan/unit3-wave5`, then `node/unit3-wave5`, the
same pattern as waves 1–3. Each Gate B uses `gen.py --wave N --solutions` (only the active wave's solutions are written).

## 5. The `flow_add` patch

**Where it is.** `scripts/pipeline/units/unit3.json` → `patches` → `BrandtBridge.Bridge.KreinLanger.flow_add`, marked
`"wave": 3` (it was changed from 2 at wave-2 Gate B).
- **Recorded reason:** the source sets `synthInstance.maxHeartbeats 400000`, which is forbidden. The patch supplies the two
  instances by hand: `NormedAlgebra ℚ` through `restrictScalars`, and `CompleteSpace`.
- **Wave it should carry: 5**, the wave of `flow_add`'s solution (N142, or the solution of N147 if J1 inlines it).
  - At wave 3 the mark is harmless. `flow_add` is in no wave-3 node's inline closure, and wave 3 wrote no solutions.
  - From wave 4 on it would be "active" with nothing to act on.
- **Tested here, on the source tree, without the raise** (scratch `flow_add_test.lean`, `lake env lean` in
  `new-physics/brandt_bridge`):
  - The patched proof elaborates.
  - `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
  - The bare statement `flow B ℓ (s + t) = flow B ℓ s * flow B ℓ t` elaborates.
  - Whether the patched proof elaborates at the pin is a Gate B matter. All of its Mathlib names resolve there (§0).
- **Trap at Gate A (not covered by the patch).**
  - `flow_add`'s Stage 2 span starts at line 253, so it includes `set_option synthInstance.maxHeartbeats 400000 in`.
  - `patches` apply only in solution mode. The generated statement stub `Theorems/Thm_RH_KreinLanger_flow_add.lean`
    would therefore carry the `set_option … in` line, and `statements.lock` would freeze it.
  - `forbidden-scan.sh` does not catch it: its pattern has no `maxHeartbeats`.
  - Fix options for Tom, each a one-line `gen.py` change made before the wave-5 Gate A run:
    - (a) in stub mode, strip a leading `set_option … in` prefix from a kept declaration;
    - (b) apply a declaration's recorded `patch` to its statement part as well, cutting at `:=`.
  - Either fix gives a stub without the option. The statement needs no raise, as tested above.
- **Plan §6 J5's first option** asked whether `flow_add` elaborates without the raise. It does, at the source pin, in
  the patched form. The plan's other J5 obstacle was J2 for `hamTower`; §2 and §4 settle it with the wave split.

## 6. What Tom would confirm

1. The 4 bundles of §2 (or 3, with `hamTower`, `flow` and `flowV` in one Flow bundle).
2. 31 nodes, or −8 under strict J1, or −2 if the two `rfl` lemmas go into bundles.
3. Inline versus promote for `evolution_coe` and `coefficient_bound` (§3).
4. The two waves 4 and 5 (J2(i)).
5. Re-marking the `flow_add` patch to wave 5, and the stub-mode fix (a) or (b) of §5.
6. Whether `exp_apply_of_ker` (Mathlib-only, generic in any complete normed ℂ-space) is a ForMathlib candidate.

## 7. Not verified here

- Elaboration of any block proof at the pin: no rh-lean build was run for the block.
- The prose readings: there are none yet; Gate A's blind read-back checks them.
- That the generator's import closure gives drift 0 for the committed wave-1 KreinLanger files once waves 4 and 5 add
  bundles in the KreinLanger module. The wave cap of the wave-2 change should ensure it, but this is untested.
