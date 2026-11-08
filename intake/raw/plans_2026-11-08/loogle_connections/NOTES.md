# Loogle / connection search over the sealed RH DAG — 2026-11-08

Tom: "on the sealed RH please use the mcp to find loogle and stuff to find hidden connections and proof path",
"put the work intake folder with date use the mcp loogle find connections to close RH". Intake record only: nothing here
is in `Theorems/`, `dag/nodes.yaml` or the lock. Read against `dag/ROUTES.md` and `dag/routes.jsonl` as of `0a711dd1`
(4039 frozen statements, 99 doors, 45 equivalences, 8 open). Checks ran at the pin (Lean v4.33.1, Mathlib 0df444a) with
lean-lsp `lean_run_code` from the repository root.

## 1. Two open doors close from their own source (`DoorsFromSource.lean`)

| open statement | source proof | what it needs at the pin |
|---|---|---|
| `RH.PhotonRenorm.riemannHypothesis_of_renormalized` | `intake/raw/brandt_bridge/BrandtBridge/PhotonRenorm.lean`, `RenormalizedTower.toPhotonTower` + `toPhotonTower_locallyZeroFree` | frozen `RH.PhotonSector.riemannHypothesis_of_photonTower`, `RH.PhotonRenorm.E_ne_zero`, `RH.PhotonRenorm.E_differentiable` |
| `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels` | `intake/raw/brandt_bridge/BrandtBridge/SymmetricLevels.lean`, `SymmetricLevelTower.locallyZeroFree` + `toPhotonTower` + `toPhotonTower_locallyZeroFree` | the same three, and the structure's fields |

Both compile verbatim under scratch names; `#print axioms`: `[propext, Classical.choice, Quot.sound]`. Why they are open:
unit 8 generated statement stubs only (wave ≤ 1); the source proofs go through a `def … : PhotonTower` whose `converges`
field carries a proof, and no solution was generated. Closing them takes the pipeline's Vendor path for those two source
modules (`scripts/pipeline/vendor.py`), not a hand-written solution. Both stay doors with RH-strength inputs (a locally
zero-free renormalized tower; a symmetric level tower with `visible_on_line`), so the live path is unchanged: it still
reaches `RH.Stitch.TransferStep.widen_core` only.

## 2. Ledger matching (sealed conclusions against door and open-node hypotheses)

Method: every statement's closed form from `dag/routes.jsonl` (explicit binders; a binder not used later read as a
premise), `↑` dropped, short variable names replaced by `_`; for each premise of each door or open node, the sealed
statements with the same conclusion, split into discharges (their premises among the hypothesis's own) and reductions.

- **New discharge, checked in Lean:** `RH.FreeItems.archIntegrable_conv` gives the `harch` hypothesis
  `∀ g, IsTest g → ArchIntegrable (conv g g)` of `RH.WeilParity.riemannHypothesis_of_sectors` and of
  `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors`; neither door's route records it. `sectors_no_harch`
  (`WeilCriterion → EvenSectorPositive → OddSectorPositive → RiemannHypothesis`) elaborates, axioms
  `[propext, Classical.choice, Quot.sound]`. It shortens two hypothesis lists; it is not a new route, since the sealed
  `RH.ConnectLeeYang.riemannHypothesis_of_evenSector'` already needs only `EvenSectorPositive`.
- **No door has all its premises discharged** by sealed statements other than through `RH.riemann_hypothesis`
  (which rests on the open `widen_core`).
- **Open nodes, sealed reductions found** (all already in the plans; residual input in brackets):
  `widen_core` ← `widen_core_of_step` [the transfer step], `ZQSwitch.Rung.widen_core_of_rungMagic` [`RungMagic n`],
  `ZQSwitch.OneWindow.widen_core_of_bddBelow` [a lower bound of `weilForm n` at `poleMoment = 1`],
  `Thesis.BanachWiden.widen_core_of_banach_approx`, `ConnectLeeYang.widenCore_of_leeYang_stages`;
  `rungMap_all` ← `rungMap_of_zeroFree` [`∀ ρ ∈ XiZeros, ρ.re ≤ D/4`], `rungMap_of_isometry`, `rungMap_of_contraction`;
  `goldenRH` ← `Shot.goldenRH_of_eulerProduct_converges` [Euler product convergence on `Re s > ½`];
  `eps_form_bound` ← `Fill.N2_of_U` [`SonTrUpper`], `Fill.eps_form_bound_of_upper`;
  `sonin_trace_identity` ← `Fill.N1_of_M3_M5` [`SonTrFinite`, `SonTrIdentity`], `Fill.sonin_trace_identity_of_parts`.
  Each residual is the node's own content: RH-strength for `widen_core`, `rungMap_all`, `goldenRH`,
  `windowRealisation_tower`; Connes–Consani Theorems 7 and 11 for the two `CC.Skel` nodes.

## 2b. Connections proved (`Connections.lean`, 14 theorems, frozen statements composed, standard axioms)

| theorem | what it ties |
|---|---|
| `rungMap_all_iff_rh` | the rung route's open input `RH.RungRoute.rungMap_all` ↔ RH (`rungMap_of_zeroFree` + `rh_iff_strip`) |
| `rungMap_iff_zeroFree`, `rungMap_mono` | a map at rung `D` ↔ every zero of `ξ` at `Re ≤ D/4`; maps go up the ladder |
| `rungDefinite_all_iff_rh`, `curveTowerLimit_iff_rh` | the fold-rung and curve-tower door inputs ↔ RH (each door paired with its sealed converse) |
| `lambdaT_le_zero_iff_rh` | de Bruijn–Newman `Λ ≤ 0` ↔ RH; the door's `∃ s, RealRooted s` discharged by `realRooted_of_eighth` at `t = 1/8` |
| `li_nonneg_iff_rh` | Li's criterion: `∀ n, 0 ≤ liCoeff n` ↔ RH (`thesisRH_of_li_poly_lower` at `C = K = 0`) |
| `windowPositivity_iff_rh`, `allLevels_iff_rh` | Weil positivity on every window ↔ RH; photon-free positivity at every integer level ↔ RH |
| `widen_core_iff_rungMap_all`, `widen_core_iff_lambdaT_le_zero`, `widen_core_iff_li_nonneg` | the live open input `widen_core` is the rung input, `Λ ≤ 0`, and Li's criterion |
| `photonTower_iff_zeroFree`, `photonTower_of_zeroFree`, `zeroFree_of_photonTower` | the photon route's input (a locally zero-free `PhotonTower`) ↔ `(s − 1)ζ(s)L(s, χ₋₃) ≠ 0` on `Re s > ½`, i.e. RH with GRH for `χ₋₃` (constant tower one way, sealed Hurwitz the other) |
| `renormalizedTower_of_zeroFree` | the same zero-freeness gives a locally zero-free `RenormalizedTower` (constant `R̃_k = regularizedL · E`) |

So the open inputs of the live, rung, fold, curve-tower, de Bruijn–Newman, Li and window routes are one statement, and the
three photon routes ask for RH plus GRH for `χ₋₃`.

## 3. Mathlib at the pin (Loogle, LeanSearch, Lean Finder; names checked with `#check`)

- Loogle `RiemannHypothesis`: only the definition (`Mathlib.NumberTheory.LSeries.RiemannZeta`).
- Loogle `riemannZeta, Complex.re, Ne`: `riemannZeta_ne_zero_of_one_lt_re`, `riemannZeta_ne_zero_of_one_le_re`. No
  zero-free region left of `Re s = 1`, no explicit formula (closest: `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`,
  `Re s > 1`), no Hurwitz theorem (closest: `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`), no Hadamard product
  for infinite divisors (closest: `MeromorphicOn.extract_zeros_poles`, finite divisors).
- So no Mathlib lemma discharges an RH-strength input; the DAG's own `RH.Hurwitz`, `RH.ArgumentPrinciple`, `RH.Thesis.Xi`
  nodes already cover what Mathlib lacks. `TendstoLocallyUniformlyOn.div₀` exists at the pin and would shorten the
  `converges` proofs in §1 (the source bodies are kept verbatim instead).

## 4. Where that leaves the proof path

`RH.ConnectLeeYang.widen_core_iff_riemannHypothesis` makes the live input RH itself, and every other open door's residual
above is RH-strength or a published-but-unformalized Connes–Consani theorem. The concrete finite case on the live path is
`n = 2`: `RH.Hammer.WidenTwo.widenCore_two_iff` reduces `WidenCore 2` to `0 ≤ ∫₀^∞ ĝ² K₂` for every level-3 window with
`poleMoment g = 0`. Two sealed negatives bound the obvious attack on the step: `RH.Hammer.WidenKernelNoGo.widen_step_kernel_fails`
(for every `n ≥ 2` and `x`, the dilation-step kernel inequality `(archKernel τ − archKernel (τ/λ))/2 ≤ primeCos 1 x τ −
primeCos λ (n+1) τ`, `λ = log(n+1)/log n`, holds on no ray `τ ≥ τ₁`) and `RH.Hammer.WidenEps.kernel_ineq_fails_at_zero`
(its `(1 − ε)`-slack form fails at `τ = 0` whenever `Λ(n+1) > 0`). So the step is not a pointwise kernel comparison.
