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

## 2c. The window tower's `weil_eq`, as formalised, cannot hold (`WindowTowerRefuted.lean`, 13 theorems, standard axioms)

Tom: "what else I mean something not obvious". `RH.NaturalHodgeWiring.windowRealisation_tower` (open, frozen) asserts
`Nonempty WindowRealisationTower`. A tower carries `v x : (ℝ → ℝ) →ₗ[ℝ] (Fin (B x).H → ℂ)` and
`weil_eq : weilForm x g = ((B x).ip (v x g) (v x g)).re` on every photon-free window of level `x`: the Weil form on an
infinite-dimensional space of windows factors through a real-linear map into a space of real dimension `2H`.

- `weilForm_pos_le_two`: for `1 < x ≤ 2`, every photon-free window `g` of level `x` that is not identically 0 has
  `0 < weilForm x g`. Source: the sealed base proof `RH.Stitch.B2.photonFree_le_two` (vendored in `Vendor.Nov01.Stitch`)
  bounds `∫₀^∞ ((τ² + ¼) ĥ)² k` below by `cert · π ∫ h²` (`g = h/4 − h''`, `RH.Thesis.CC.exists_Qpre`) and then uses only
  `cert ≥ 0` (`numeric_cert64`). The certificate is `cert = 2617545074263/256000000000 ≈ 10.22` (`cert_pos_rat`,
  `decide +kernel`), so `weilForm x g ≥ cert · ∫ h² > 0`. Integrability of `ĝ² k` from the sealed
  `RH.Bet.integrableOn_sq_arch`; `∫ h² > 0` from `Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`.
- `not_windowRealisation_tower : ¬ windowRealisation_tower_statement`: at `x = 2`, take `N = 2H + 2` windows (a bump at
  `3r(k + 1)` plus its mirror, `r = 1/(10(N + 1))`, all inside `|w| ≤ 3/10 < (log 2)/2`; `fam k` is 1 at the `k`-th centre
  and 0 at the others). The map `c ↦ (v 2 (Σ cₖ famₖ), Σ cₖ poleMoment famₖ)` goes from dimension `2H + 2` to `2H + 1`, so
  it has a nonzero `c` in its kernel (`LinearMap.ker_ne_bot_of_finrank_lt`). Then `g = Σ cₖ famₖ` is a nonzero photon-free
  window of level 2 with `v 2 g = 0`, so `weil_eq` gives `weilForm 2 g = Re ip(0, 0) = 0`, against `weilForm_pos_le_two`.
  `#print axioms`: `[propext, Classical.choice, Quot.sound]`.

So the frozen input `RH.NaturalHodgeWiring.windowRealisation_tower` cannot be closed as stated. What fails is one parameter
of the formalisation: `v x` is defined on every window with a target fixed by `x`. Only `weil_eq` at the single level `2` is
used (not the Hecke, Fricke or `ι` fields), so a tower realising the form on finite-dimensional visible subspaces that exhaust
each level (the shape of `CascadeBridge.vis`) is not touched; the natural-Hodge idea stays open (Tom: "WHY ARE YOU SOO quick
to put a negative in", "how do you know there isn't another parameter that is changed").

The same scan over the other Weil-form realisations (`weil_eq`/`U_weil`/`split` fields in `Definitions/`) finds none
with this defect: `HodgeRealisation` and `NaturalHodge.HodgeCore` allow any vector space `N x`; `CascadeBridge` and
`Tower.WLevel` realise the form only on submodules `vis i x` and do not require `CascadeLevel.V` finite-dimensional;
`BornHeight.Construction` has non-linear `bornVec`, `heightVec`; `Lattice.GoldenFoldVacuous` is already marked vacuous.
Reading (not proved in Lean): by `weilForm_pos_le_two`, `U i 2` is injective on `vis i 2` in `CascadeBridge` and `WLevel`,
so the fixed levels (`Fin 15 → ℝ` at 167, E8, D16) see at most 15, 8, 16 dimensions of photon-free level-2 windows.
`RH.Thesis.CC.Skel.cc_theorem1_translated` and `photonFree_le_two_of_dominates` conclude what the sealed
`photonFree_le_two` already gives without their extra hypotheses (`∫ g = 0`, `SoninDominatesEval`).

## 3. Mathlib at the pin (Loogle, LeanSearch, Lean Finder; names checked with `#check`)

- Loogle `RiemannHypothesis`: only the definition (`Mathlib.NumberTheory.LSeries.RiemannZeta`).
- Loogle `riemannZeta, Complex.re, Ne`: `riemannZeta_ne_zero_of_one_lt_re`, `riemannZeta_ne_zero_of_one_le_re`. No
  zero-free region left of `Re s = 1`, no explicit formula (closest: `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`,
  `Re s > 1`), no Hurwitz theorem (closest: `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`), no Hadamard product
  for infinite divisors (closest: `MeromorphicOn.extract_zeros_poles`, finite divisors).
- The calculations of §2c (Tom: "using the lean mcp loogle on the calculations"): Loogle `LinearMap.ker, Module.finrank, ⊥`
  gives `LinearMap.ker_ne_bot_of_finrank_lt` (the rank count); Loogle `MeasureTheory.integral, HasCompactSupport,
  Continuous, 0 < _` gives `Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero` (`∫ h² > 0`; renamed
  `…_nonneg_ne_zero` after the pin). The base certificate's own calculation has no Mathlib counterpart: Loogle
  `Complex.digamma, Complex.re` returns nothing, and `lean_local_search digamma` finds only the definition in Mathlib, so the
  lower bounds `kaptab j ≤ k(j/4)` (`RH.Stitch.B2.kappa_le`, a 120-term series) and the band bounds `∫_{(0,T]} ĥ² ≤ θ_j π∫h²`
  (`band_node_op`, Taylor + LDL) are the DAG's own; LeanSearch finds only `Fourier.norm_fourierIntegral_le_integral_norm`,
  Riemann–Lebesgue and Schwartz Plancherel for the Fourier side. Pushing the strict bound to level 3 (`WidenCore 2`) means
  rerunning that machinery with the prime-2 term, not a Mathlib lemma.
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
