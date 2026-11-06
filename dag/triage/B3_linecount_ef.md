# B3_linecount_ef — triage of the line count / explicit formula / Lagarias intake

Batch of 12 files, 411 theorems/lemmas (dupscan rows). Verdict totals: CANONICAL 101, COPY 222, IN_DAG 29, SPECIAL_CASE_OF 30, NEW 29 (all 29 NEW are ZetaPoleDoor helpers), IN_MATHLIB 0.
Per-theorem rows: `dag/triage/B3_linecount_ef.tsv`. Lean evidence scratch: `work_scan/agent_B3/` (axiom scans, `example` checks of IN_DAG claims, the density-from-measure proofs).

## Summary

1. **Nothing here is a sorry or an axiom.** All 12 modules, scanned module-wide in the kernel (every theorem of each compiled module through `collectAxioms`): 0 theorems depend on anything beyond propext / Classical.choice / Quot.sound. The only occurrences of the word "sorry" in the 12 files are in comments ("All pure trio, no sorry"). So no route is blocked by an open step in this batch; the open inputs of the routes below are *hypotheses* of the theorems, not holes.
2. **The files are nested copies, not 12 bodies of work.** Statement text of every declaration was compared across files (normalised, by script): XiReflect ⊂ PoissonCount ⊂ Tie ⊂ Wire (zero differing declarations); LineCount ⊂ Tie ⊂ Wire; NaturalOfMeasure ⊂ Wire; XiLine ⊂ XiReflect (plus 2 sealed duplicates); EFBridge ⊂ CollapseBridge.
3. **Canonical choice.** `line_count/Wire.lean` for the whole xi-count/Lagarias/Poisson/tie/NaturalOfMeasure/RH.Wire stack (81 canonical rows, 94 in total). `dimension_collapse/CollapseBridge.lean` for the explicit-formula bridge (`RH.EFBridge.*`, 14 canonical rows) and its 3 `RH.CollapseBridge.*` compositions. `hammer/HodgeOfDensity.lean` for the 2 Hodge-from-density statements. `hammer/DLadderMap.lean` for 4 routeless bookkeeping identities. Everything else is a COPY of those or IN_DAG.
4. **CollapseBridge/EFBridge: 9,113 of their lines are a verbatim copy of the sealed `Solutions/S_RH_Thesis_TheSwing_stability_of_rh.lean`** (checked: the first 9,113 non-blank, non-comment, non-import lines are identical; EFBridge adds a pasted NaturalOfMeasure and the new bridge; CollapseBridge adds a pasted `DimensionCollapse` and three compositions). That bundle's helpers are all `private` there. Consequence: the new EFBridge theorems are stated on **bundle-private** constants (`_private...XiZeros`, `xiDivisor`, `zeroTransform`, `mellinWindow`), and their key input `RH.Thesis.Assembly.explicit_formula_windows_weighted` is a *private theorem* of the sealed solution, not a frozen statement. Checked in Lean: the private `XiZeros`/`xiDivisor` are defeq to the public `RH.Thesis.Xi.XiZeros`/`xiDivisor` (`isDefEq` true, bodies identical), but `zeroTransform` and `mellinWindow` exist only privately (the only public `mellinWindow` is an unrelated one in Vendor/Nov01/Polya.lean). **The EF bridge can be filed only after (a) `explicit_formula_windows_weighted` is promoted to a node (its statement is at EFBridge.lean:9680 / CollapseBridge.lean:9687) and (b) `zeroTransform`/`mellinWindow` are filed as Definitions;** the pasted 9,113-line bundle must not be filed again.
5. **New routes not in the DAG** (full list with exact hypotheses below): Lagarias's criterion (`rh_iff_re_logDeriv_xi_nonneg`), `riemannHypothesis_iff_count`, `riemannHypothesis_iff_poisson`, the fold-rung / collapse-rung implications, `riemannHypothesis_of_measure` / `_of_density` (into the sealed door `rh_of_natural`), `Wire.riemannHypothesis_of_weil_eq_onLine`, `EFBridge.riemannHypothesis_{of,iff}_offLine_zero`, `DimensionCollapse.rh_iff_{e8,d4}Lines` / `d2Lines_iff`. None of the equivalences appears in ROUTES.md section 3, and none changes the live open input `widen_core`: each is a *reformulation* of RH or an RH-strength hypothesis.
6. **Relation to the live path.** Only `EFBridge.weilForm_eq_onLine_add_offLine` and its four satellites touch `RH.Stitch.TransferStep.widen_core` (target `0 <= weilForm n g`): they show `weilForm = (on-line part, manifestly >= 0) + offLineSum`, and `abs_sinhPart_le` / `offLine_term_ge` bound what an off-line zero at distance delta can draw from a window of half-width a (at least `-m sinh^2(delta a)(int|g|)^2`). That makes widen_core equivalent to "the off-line deficit is dominated by the on-line surplus on level n+1 windows" but does not close it. LIVE_PROOF.md already records the correction that termwise positivity at small support is false.
7. **Overlap with other batches.** (a) `counting/Counting.lean` (B8) has `RH.Counting.D.rh_iff_count` and `N₀_le_N` with ncard-based (distinct-zero) counts; `LineCount` is the multiplicity-correct version tied to the sealed argument principle and Hardy; the owner of B8 should drop D in favour of LineCount. (b) `DimensionCollapse.lean` (B1) is canonical for the six `RH.DimensionCollapse.*` theorems that CollapseBridge pastes (JensenHardyCollapse (B2) also carries them). (c) `hammer/WeilCohnElkies.lean` (B5) carries `hodgeRealisation_of_density` and `integrableOn_pair` too; HodgeOfDensity is the 149-line self-contained home. (d) `cosTransform_smul` is also in `fill/FillM3M7.lean` (B1) and `companion/Companion.lean` (B6).
8. **Namespacing warning for Wire/Tie/PoissonCount.** Their first ~1,030 lines (the XiReflect copy and the Poisson section) are at the **root namespace** (`xi_reflect`, `re_logDeriv_xi_poisson`, `tendsto_poisson_count`, ...), whereas `hammer/XiReflect.lean` has them under `RH.Plans.Hammer.XiReflect`. If Wire is filed, that prefix needs a namespace (the same lemma names would otherwise collide at root). `hammer/XiReflect.lean` is the properly namespaced 646-line copy of exactly that prefix and could serve as the source for the 46 base statements if the owner prefers one file per theme; all statements are identical.
9. **Definitions that need Def_ files before the statements can be frozen:** `boxLo, boxHi, boxZeros, N, N₀, hardySeq` (LineCount); `arcW, arcLim` (Poisson); `rungM, RungDefinite, OAIZeroFree, CollapseRung, XiLine` (rungs/on-line); `reflZ` (equiv on XiZeros); `L2ρ, L2μ, windowSub` (NaturalOfMeasure); `boundaryMeasure, wt` (Wire); `coshPart, sinhPart, offLineSum` (EFBridge, on private constants); `E8Lines, D4Lines, D2Lines, GRHchi4` (DimensionCollapse); `copy1, copy2` (DLadderMap). `OAIZeroFree` (zeta != 0 for Re s > 41999/48000) is a named hypothesis taken from OpenAI's strip; it is not a known theorem and must stay a hypothesis.

## New routes (RH-concluding theorems and RH equivalences not in the DAG)

No theorem in the batch concludes `RH.Hub.Leaf`, and none concludes `riemannZeta s != 0` on Re s > 1/2 except the two ZetaPoleDoor rows, which are the sealed `RH.DeepRH.zeta_pole_corrected_door` (hypothesis: `TendstoLocallyUniformlyOn` of the Euler-product-times-exp(correction) to some `g` on Re s > 1/2). All other RH-concluding statements (canonical location in brackets):

| theorem [file] | conclusion | exact hypotheses |
|---|---|---|
| `riemannHypothesis_of_re_logDeriv_xi_nonneg` [Wire] | RH | `h : forall s, 1/2 < s.re -> xi s != 0 -> 0 <= (logDeriv xi s).re` |
| `rh_iff_re_logDeriv_xi_nonneg` [Wire] (Lagarias) | RH <-> (the same positivity) | none; proof = `re_logDeriv_xi_nonneg_of_rh` + the one above, via the Poisson formula `re_logDeriv_xi_poisson` |
| `riemannHypothesis_of_all_rungs` [Wire] | RH | `hD : forall D', 2 < D' -> D' <= 4 -> RungDefinite D'` where `RungDefinite D := forall t, zeta(D/4 + it) * zeta(D/4 + it - D/2 + 1) != 0` (top rung D=4 is `rungDefinite_four`, unconditional) |
| `riemannHypothesis_of_collapseRung_two` [Wire] | RH | `h : CollapseRung 2`, i.e. every xi-zero has Re <= 1/2 (RH restated) |
| `RH.LineCount.riemannHypothesis_iff_count` [Wire] | RH <-> forall T, N₀ T = N T | none (N, N₀ with analytic-order multiplicities in the box [-1,2] x [-T,T]); <= through the sealed `RH.riemann_hypothesis_of_zeta_ne_zero` |
| `RH.LineCount.riemannHypothesis_iff_poisson` [Wire] | RH <-> forall T > 0 avoiding on-line zero heights, `lim_{sigma->1/2+} int_{-T}^{T} Re xi'/xi(sigma+i tau) = pi * N T` | none |
| `NaturalOfMeasure.riemannHypothesis_of_measure` [Wire] | RH (through the sealed door `RH.NaturalHodge.rh_of_natural`) | measure `mu`; `hint : forall x > 1, forall window g of level x, Integrable (cosTransform g ^ 2) mu`; `hW : forall x > 1, forall g, IsWindow x g -> poleMoment g = 0 -> weilForm x g = (1/pi) * int (cosTransform g)^2 dmu` |
| `NaturalOfMeasure.riemannHypothesis_of_density` [Wire] | RH | same with `mu = rho dtau` on (0,inf), `rho >= 0` (special case; proved from the measure version in Lean) |
| `RH.Wire.riemannHypothesis_of_weil_eq_onLine` [Wire] | RH | `hW : forall x > 1, forall g, IsWindow x g -> poleMoment g = 0 -> weilForm x g = sum' u : XiZeros, (if u.re = 1/2 then m_u else 0) * cosTransform g (u.im)^2` (public constants). By the explicit formula this hypothesis is equivalent to RH |
| `RH.EFBridge.riemannHypothesis_of_offLine_zero` / `_iff_offLine_zero` [CollapseBridge] | RH / RH <-> `offLineSum g = 0` | `hoff : forall x > 1, forall g, IsWindow x g -> poleMoment g = 0 -> offLineSum g = 0` (private-constant statement; needs the explicit formula promoted, see summary 4) |
| `RH.DimensionCollapse.rh_of_strip` [DimensionCollapse.lean, B1] | RH | `h : forall rho, zeta rho = 0 -> 0 < rho.re -> rho.re < 1 -> rho.re = 1/2` |
| `rh_iff_e8Lines`, `rh_iff_d4Lines`, `e8Lines_iff_d4Lines`, `d2Lines_iff` [DimensionCollapse.lean, B1] | RH <-> E8Lines; RH <-> D4Lines; E8Lines <-> D4Lines; D2Lines <-> RH and GRH(chi_{-4}) | none; use the sealed `RH.DLadder.*` line theorems, which ROUTES.md section 4 lists as used by no route |
| `RH.CollapseBridge.e8Lines_iff_offLine_zero`, `d4Lines_iff_offLine_zero`, `offLine_zero_of_d2Lines` [CollapseBridge] | E8Lines/D4Lines <-> offLineSum = 0; D2Lines -> offLineSum = 0 | compositions of the above two blocks |
| `HodgeOfDensity.hodgeRealisation_of_density` [HodgeOfDensity] | `Nonempty HodgeRealisation` (feeds sealed door `RH.HodgeRealisation.rh_of_hodgeRealisation`, and the sealed iff `rh_iff_nonempty_hodgeRealisation`) | `rho : R -> R -> R`, `hpos : forall x > 1, forall tau > 0, 0 <= rho x tau`, `hint` (integrability of `cosTransform g ^ 2 * rho x` on (0,inf) for windows), `hW : weilForm x g = (1/pi) * int cosTransform g ^ 2 * rho x` on photon-free windows |
| `naturalHodge_of_measure` / `naturalHodge_of_density` [Wire] | `Nonempty NaturalHodgeRealisation` | as `riemannHypothesis_of_measure` |

Sealed doors served: `RH.riemann_hypothesis_of_zeta_ne_zero` (reverse directions of Lagarias, count, Poisson, rungs, strip), `RH.NaturalHodge.rh_of_natural` (measure/density/Wire/EFBridge), `RH.HodgeRealisation.rh_of_hodgeRealisation` (HodgeOfDensity). The hypotheses in every row are RH-strength (they are equivalent to RH or imply it); they close no open input.

## Open sorries / axioms

None, in any of the 12 files (code-level grep and kernel scan agree; see summary 1).

## Per file

### `ZetaPoleDoor.lean`

- Recommendation: **SKIP: superseded by the sealed `RH.DeepRH.zeta_pole_corrected_door` (Solutions/S_RH_DeepRH_zeta_pole_corrected_door.lean, generated from deeprh/DeepRHPrime.lean)**
- Verdicts: IN_DAG 2, NEW 29
- Open sorries: none (code-level grep and kernel scan)
- Routes served: `RH.DeepRH.zeta_pole_corrected_door` (already sealed; hypothesis TLUO on Re s > 1/2). No new route.
- Notes: Earlier version (2026-10-30) of a door that is already sealed. Both theorems (`zeta_pole_corrected_door`, `door`) are IN_DAG: the statement matches and `door` is closed by the sealed theorem up to unfolding `CC` (checked in Lean, work_scan/agent_B3/dag3.lean). The other 29 are helpers of this alternative proof (FF is constant on Re s > 1 by derivative zero, then the identity theorem); the sealed solution has its own 15 private helpers, so nothing here is missing from the DAG.

### `CollapseBridge.lean`

- Recommendation: **FILE only the `RH.EFBridge` bridge (CollapseBridge.lean lines 10,369-10,659) and `RH.CollapseBridge` (10,722-10,743), and only after the prerequisites in summary 4; everything else is a copy: lines 1-9,850 (the sealed stability_of_rh solution body), 9,857-10,364 (`RH.Plans.Hammer.NaturalOfMeasure.*`, = Wire / NaturalOfMeasure.lean), 10,661-10,717 (`RH.DimensionCollapse.*`, = dimension_collapse/DimensionCollapse.lean)**
- Verdicts: CANONICAL 14, COPY 15, IN_DAG 4, SPECIAL_CASE_OF 2
- Open sorries: none (code-level grep and kernel scan)
- Routes served: RH.Stitch.TransferStep.widen_core (open; decomposition of its target `weilForm`), RH.NaturalHodge.rh_of_natural (via boundary measure). New routes: `riemannHypothesis_iff_offLine_zero`; DimensionCollapse equivalences (copies).
- Notes: 14 canonical rows: the EF split `weilForm_eq_onLine_add_offLine`, `zeroTransform_re_onLine`, `mellinWindow_re/im`, `zeroTransform_re_eq`, `offLineSum_eq`, `abs_sinhPart_le`, `offLine_term_ge`, `offLine_zero_of_rh`, `riemannHypothesis_of_offLine_zero`, `riemannHypothesis_iff_offLine_zero`, and the three `RH.CollapseBridge` compositions. Superset of EFBridge.lean. `EFBridge.integrable_boundaryMeasure/integral_boundaryMeasure/wt_nonneg` are copies of `RH.Wire.*` (Wire is stated on public constants; filing Wire's makes the EFBridge ones redundant). `window_integrable_mul`, `integral_odd_zero`, `stability_of_rh_copy` are IN_DAG.

### `DLadderMap.lean`

- Recommendation: **FILE whole (low priority: four identities proved by `unfold; ring`, no route)**
- Verdicts: CANONICAL 4
- Open sorries: none (code-level grep and kernel scan)
- Routes served: none (RH.DLadder.* sealed statements are unrouted per ROUTES.md section 4)
- Notes: Bookkeeping for the D-ladder: copies `2rho` and `2rho + (D-2)`, the mirror `s -> D - s`, centered iff Re rho = 1/2, merging at D = 2, offset invariance. All four NEW by dupscan (no fingerprint match); no search found a sealed counterpart (the sealed `RH.DLadder.*` are about Mellin spectra of E8/Z4/Z2, not this relabelling).

### `HodgeOfDensity.lean`

- Recommendation: **FILE except `cosTransform_add_win`, `cosTransform_smul` (copies of Wire's NaturalOfMeasure) and `integrable_window_cos` (IN_DAG `RH.ConnectWeil.int_cos`)**
- Verdicts: CANONICAL 2, COPY 2, IN_DAG 1
- Open sorries: none (code-level grep and kernel scan)
- Routes served: RH.HodgeRealisation.rh_of_hodgeRealisation (sealed door; hypothesis = a HodgeRealisation).
- Notes: Canonical home of `hodgeRealisation_of_density` and the polarisation helper `integrableOn_pair` (both also in hammer/WeilCohnElkies.lean, B5; this 149-line file is the self-contained copy). Builds `Nonempty HodgeRealisation` from a level-dependent positive density.

### `NaturalOfMeasure.lean`

- Recommendation: **SKIP: superseded by line_count/Wire.lean (its 9 theorems are a verbatim prefix of Wire's NaturalOfMeasure section); file from Wire, or from this standalone file if Wire is not filed**
- Verdicts: COPY 6, IN_DAG 1, SPECIAL_CASE_OF 2
- Open sorries: none (code-level grep and kernel scan)
- Routes served: RH.NaturalHodge.rh_of_natural (sealed door).
- Notes: `integrable_window_cos` IN_DAG (`RH.ConnectWeil.int_cos`, example checked). `naturalHodge_of_density` and `riemannHypothesis_of_density` are special cases of the measure versions (proved in Lean: mu := (volume.restrict (Ioi 0)).withDensity (ofReal rho), after replacing rho by a measurable representative). Canonical: `naturalHodge_of_measure`, `riemannHypothesis_of_measure`, `cosTransform_heckeW`, `isWindow_mono`, `cosTransform_add_win`, `cosTransform_smul` (the last also in FillM3M7/Companion).

### `XiLine.lean`

- Recommendation: **SKIP: superseded by line_count/Wire.lean (and hammer/XiReflect.lean)**
- Verdicts: COPY 6, IN_DAG 2
- Open sorries: none (code-level grep and kernel scan)
- Routes served: Lagarias route (copy).
- Notes: 8 theorems: 2 IN_DAG (`xi_one_sub`, `xi_zero_val` = `RH.Thesis.Xi.xi_zero`, examples checked), 6 copies of the XiReflect family.

### `XiReflect.lean`

- Recommendation: **SKIP: superseded by line_count/Wire.lean (identical statements; this file is the properly namespaced copy of Wire's first 1,030 lines)**
- Verdicts: COPY 39, IN_DAG 3, SPECIAL_CASE_OF 4
- Open sorries: none (code-level grep and kernel scan)
- Routes served: RH.riemann_hypothesis_of_zeta_ne_zero (reverse direction of every iff). New routes: Lagarias, rungs, collapse ladder.
- Notes: 46 theorems: Lagarias's criterion both ways, the Poisson formula for Re xi'/xi, zero-free consequences, the fold rungs and the collapse ladder, `rungDefinite_four` (unconditional), `zero_on_line_of_sign_change`. 3 IN_DAG (`xi_one_sub'`, `zero_ne_zero'`, `xiZeros_summable_inv_sq'`), 4 trivial special cases of sealed facts (`xi_reflect`, `xi_analyticAt`, `xi_meromorphicOn`, `zero_re_bounds`, each re-proved in Lean against the sealed names), the rest copies. If the owner wants the 46 base statements from a namespaced source, this file is the one to use instead of Wire's root-level prefix.

### `EFBridge.lean`

- Recommendation: **SKIP: superseded by dimension_collapse/CollapseBridge.lean (all 233 declarations of EFBridge appear there with identical statements)**
- Verdicts: COPY 20, IN_DAG 4, SPECIAL_CASE_OF 2
- Open sorries: none (code-level grep and kernel scan)
- Routes served: see CollapseBridge
- Notes: 26 theorems: 20 copies of CollapseBridge/Wire rows, 4 IN_DAG, 2 special cases (the density versions pasted from NaturalOfMeasure). Same private-constant caveat as CollapseBridge.

### `LineCount.lean`

- Recommendation: **SKIP: superseded by line_count/Wire.lean (and Tie.lean); LineCount is the 148-line first stage**
- Verdicts: COPY 11
- Open sorries: none (code-level grep and kernel scan)
- Routes served: RH.riemann_hypothesis_of_zeta_ne_zero (for `riemannHypothesis_iff_count`, <=). New route: count equivalence.
- Notes: 11 theorems, all copies. Canonical forms in Wire: `riemannHypothesis_iff_count` (RH <-> N₀ = N for every T), `N_eq_rectIntegral` (N(T) as (2 pi i)^-1 contour integral, via the sealed argument principle), `hardySeq` / `N₀_unbounded` (from sealed `hardy_xiLine`). Overlaps B8's counting/Counting.lean section D (distinct zeros via ncard).

### `PoissonCount.lean`

- Recommendation: **SKIP: superseded by line_count/Wire.lean (Tie.lean also contains it)**
- Verdicts: COPY 53, IN_DAG 3, SPECIAL_CASE_OF 6
- Open sorries: none (code-level grep and kernel scan)
- Routes served: Lagarias / Poisson-count routes (copy).
- Notes: 62 theorems: the XiReflect family plus the Poisson section (`tendsto_poisson_count`, `integral_re_logDeriv_xi`, `tendsto_integral_re_logDeriv_xi`). 3 IN_DAG, 6 special cases of sealed/Mathlib facts, rest copies. `abs_arctan_le'` is `Real.abs_arctan_le_abs` in current Mathlib but not at the pinned Mathlib 0df444a (checked).

### `Tie.lean`

- Recommendation: **SKIP: superseded by line_count/Wire.lean (Wire = Tie + NaturalOfMeasure + RH.Wire, nothing in Tie is missing there)**
- Verdicts: COPY 70, IN_DAG 4, SPECIAL_CASE_OF 6
- Open sorries: none (code-level grep and kernel scan)
- Routes served: RH.riemann_hypothesis_of_zeta_ne_zero; new routes: count, Poisson.
- Notes: 80 theorems: PoissonCount + LineCount + the tie (`N₀_eq_tsum`, `tendsto_integral_N₀`, `riemannHypothesis_iff_poisson`, `exists_good_height`, `N₀_lt_N_of_offline`, `xiDivisor_eq_order`). If the owner does not want the NaturalOfMeasure/Wire layer from Wire, Tie.lean is the right stopping point for the count/Lagarias stack.

### `Wire.lean`

- Recommendation: **FILE whole (canonical for the count / Lagarias / Poisson / tie / NaturalOfMeasure / RH.Wire stack), after namespacing the root-level prefix and with the IN_DAG / SPECIAL_CASE rows dropped (xi_one_sub', zero_ne_zero', xiZeros_summable_inv_sq', xi_order_ne_top, integrable_window_cos; xi_reflect, xi_analyticAt, xi_meromorphicOn, zero_re_bounds; tendsto_arctan_top'/bot'; the two density theorems)**
- Verdicts: CANONICAL 81, IN_DAG 5, SPECIAL_CASE_OF 8
- Open sorries: none (code-level grep and kernel scan)
- Routes served: RH.riemann_hypothesis_of_zeta_ne_zero (Lagarias, count, Poisson, rungs); RH.NaturalHodge.rh_of_natural (measure/density/Wire). New routes: all in the table above except the DimensionCollapse and EFBridge blocks.
- Notes: 81 canonical rows, 5 IN_DAG, 8 special cases (6 against sealed/Mathlib facts, 2 density theorems). The most complete compiled module of the stack; defs listed in summary 9 need Def_ files. `RH.Wire.riemannHypothesis_of_weil_eq_onLine` is the only RH-from-explicit-formula statement on public constants (its private-constant twin is in CollapseBridge). `abs_arctan_le'` is canonical here only because Mathlib at the pin lacks `Real.abs_arctan_le_abs`.

## Evidence index

- Kernel axiom scan: `work_scan/agent_B3/axall.sh <Module>` (theorems per module: ZetaPoleDoor 61, DLadderMap 5, HodgeOfDensity 11, NaturalOfMeasure 20, XiLine 23, XiReflect 78, LineCount 24, PoissonCount 101, Tie 137, Wire 172, EFBridge 450, CollapseBridge 464; non-standard-axiom count 0 in every module).
- IN_DAG examples: `work_scan/agent_B3/dag2.lean` (xi_one_sub, xiZero_ne_zero, xiZeros_summable_inv_sq, xi_analyticOrderAt_ne_top, xi_zero, int_cos, integrable_mul_cont, integral_odd), `dag3.lean` (ZetaPoleDoor.door and the door statement via the sealed theorem), `dag4.lean` (xi_reflect, xi_analyticAt, xi_meromorphicOn, zero_re_bounds, deriv_xi_one_sub re-proved from sealed names).
- Special cases: `nat1.lean`, `nat2.lean` (density from measure), `ml.lean` (arctan limits from Mathlib; `Real.abs_arctan_le_abs` absent at the pin).
- Private-vs-public constants and the EF bridge: `ef1.lean`, `ef2.lean`.
- Searches run: `lean_local_search` (riemannHypothesis_iff, logDeriv_xi, arctan_le), `lean_leansearch` (Lagarias / log-derivative of xi, zeta on the imaginary axis), `lean_loogle` (|arctan x| <= |x|); none finds a Mathlib version of the Lagarias criterion, the Poisson formula for xi'/xi, the line count, or zeta(it) != 0.
- Not verified: that `OAIZeroFree`'s strip is not already a known theorem (treated as a named hypothesis, as the file does); that the Wire boundary measure and the EFBridge one are propositionally equal beyond the dupscan statement fingerprint (their definitions differ trivially).
