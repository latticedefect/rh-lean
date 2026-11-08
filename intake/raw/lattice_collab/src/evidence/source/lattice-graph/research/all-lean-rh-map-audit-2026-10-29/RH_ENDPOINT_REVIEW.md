# RH endpoint audit: all sources scanned, today's files prioritized

Read-only review, 2026-10-29 PDT. No Lean source was changed and no existing proof was rebuilt. The owner's later request to prioritize files **created today** superseded a deeper traversal of every historical dependency. This report distinguishes complete source enumeration and query coverage from the smaller set of declarations whose mathematical scope and dependencies were inspected.

## Result relevant to the proof map

**The inspected sources do not supply the map's exact `D_G → RiemannHypothesis` implication.** In particular, the complete created-today set contains only two distinct explicit RH interfaces: the existing compensated fixed-height Mellin implication, copied unchanged into V116, and the HalfPair mirror/conjugate equivalence. Neither has the displayed growing-height, one-sided, tapered Mangoldt desert bound as its premise.

This supports retaining Gap 3 for the current route. It does **not** establish that the proposed implication is false. Nor does it certify that every conceivable reformulation in the historical corpus has been semantically exhausted: all files were scanned, but not every historical theorem's complete transitive dependency graph was audited in this pass. Existing alternative RH interfaces are substantial proved work and must remain visible in the map.

## Coverage and reproducibility

The authoritative inventory is [COVERAGE.json](/Volumes/data/Projects/motu/lattice-graph/data/rh-map-audit-2026-10-29/COVERAGE.json):

- 7,184 Lean paths, 96,393,906 source bytes and 3,090 distinct SHA-256 contents.
- Roots: `branch` 4,407 paths, `lattice-graph` 2,775 and `motu-compute` 2.
- Enumeration used `rg --files --hidden --no-ignore -g '*.lean' -0`, independently reconciled with `os.walk`. No enumeration errors or excluded symlink directories were reported.
- All 46,239 declaration headers were indexed, with source locations and byte offsets. Comments and strings were removed for the code-query stage; matching a name is not treated as proving its apparent English meaning.
- The broad RH query matches 1,225 content groups, including many import or namespace references. The refined endpoint catalogue records 226 matching declaration/name headers in 132 content groups. A supplementary search records 103 zeta-zero/nonvanishing formula headers without an explicit RH-name match. These are candidate lists, not counts of valid RH proofs.
- A raw all-root `rg --hidden --no-ignore -n -g '*.lean' 'RiemannHypothesis|riemannHypothesis|riemann_hypothesis' --stats` independently searched all 7,184 files. Height/desert/polylog/gate searches were also run; their keyword negatives are not used as a semantic absence proof.

Per-content records, including every alias, source header, disposition and explicit limit of review, are saved in [rh-group-dispositions.jsonl](/Volumes/data/Projects/motu/lattice-graph/data/rh-map-audit-2026-10-29/rh-group-dispositions.jsonl). Today's complete subset is [rh-today-dispositions.json](/Volumes/data/Projects/motu/lattice-graph/data/rh-map-audit-2026-10-29/rh-today-dispositions.json). They deliberately label unreviewed historical candidates as header-catalogued, **not** transitive-audited.

The all-content dispositions are: 1,766 no-RH-query groups; 440 import/namespace/audit-only groups; 651 support/namespaced-reference groups; 128 other historical explicit-header candidate groups; and the 105 today groups described below. This is an exhaustive syntactic partition, not blanket mathematical validation.

## Created today: exact endpoint coverage

[TODAY_COVERAGE.json](/Volumes/data/Projects/motu/lattice-graph/data/rh-map-audit-2026-10-29/TODAY_COVERAGE.json) uses filesystem `st_birthtime` in America/Los_Angeles on October 29, not Git dates or dates embedded in directory names. There are 110 created paths / 105 distinct contents, all under `lattice-graph`. The modified-today set is slightly larger, 112 paths / 107 contents; creation and modification must not be conflated. A newly created copy need not contain a newly discovered theorem.

All 2,055 indexed declaration headers in today's distinct contents were included in the endpoint filter. Only six content groups have RH code references. Four contain RH declaration occurrences; two are audit-only references. The precise content groups are:

| Today source | Actual scope | Evidence and conclusion |
| --- | --- | --- |
| V116 `OriginalMellinRH.lean:329` | For one fixed real `t`, assumes **for every ε>0** the compensated twisted partial sums are `O(x^ε)` as **all cutoffs x tend to infinity**; concludes Mathlib RH. | Byte-identical to the older `Generations/MellinRH.lean`. A genuine conditional RH implication, not a new growing-height gate theorem. |
| `Generations/HalfPair.lean:145` | RH iff `2^(1-s) = conj(2^s)` for every nontrivial zeta zero. | Theorem applies the exact pointwise equivalence `dual_eq_conj_iff` at lines 126–142. It does not prove the required equality at all zeros. |
| `scratch/hp_check.lean:395` | Contains the same HalfPair equivalence and preceding definitions. | Its complete HalfPair component body, after removing import lines, matches the current component. This is a merged test copy, not a second RH argument. |
| `scratch/hd_check.lean:395` | Contains that same HalfPair equivalence, plus further half-dimension work. | Same component-body identity check. No new premise-closing RH theorem. |
| V116 `MellinRHAudit.lean` | `#check` and `#print axioms` for the copied Mellin endpoint and its uncompensated-bound obstruction. | Audit driver, no new implication. |
| V116 `Audit.lean` | Imports/audits existing modules including the Mellin endpoint. | Audit driver, no new implication. |

The supplementary zero-formula filter on today's contents finds only MellinRH's `exists_zero_re_gt` at line 301 beyond those explicit RH headers. It assumes an off-line nontrivial zero and reflects it to the right half-strip; it does not eliminate such a zero.

The 105 created-today content dispositions are: one fixed-height conditional RH endpoint; three copies/variants containing the mirror equivalence; six audit drivers in total; nineteen other scratch/merged-test contents; and seventy-six support/certificate contents. The JSON above lists **every** content group and all 110 created path aliases, including files whose folder date predates today.

### Saved validation, without a redundant rebuild

The copied Mellin implication is audited in [rh_target_final.log:4](/Volumes/data/Projects/motu/lattice-graph/research/novel-V116-uniform-clock-2026-10-29/rh_target_final.log:4), with the exact hypothesis printed, and standard axioms at line 9. The same endpoint appears in the saved V116 [lean-full-check.log:417](/Volumes/data/Projects/motu/lattice-graph/research/novel-V116-uniform-clock-2026-10-29/lean-full-check.log:417). These support the conditional theorem exactly as stated. The accompanying `false_of_twisted_bound_vonMangoldt` confirms that removing the compensation is not a harmless rewrite.

HalfPair's entire body occurs unchanged in the saved merged `Generations.lean`, and in both named scratch sources. [scratch/full_build.log:508](/Volumes/data/Projects/motu/lattice-graph/research/lean-generations-2026-10-26/scratch/full_build.log:508) reports `Generations.rh_iff_mirror_eq_conj` with only `propext`, `Classical.choice`, `Quot.sound`. The component is used in the project's merged context; `import Mathlib` in the component does not make its references to prior Generations definitions standalone. This is reused saved build evidence, not a freshly hashed historical build manifest.

## Why today's genuine gate results do not already close this endpoint

The distinction is in the formulas and quantifiers, not the names of the files.

1. [Gate.lean:52](/Volumes/data/Projects/motu/lattice-graph/research/lean-generations-2026-10-26/Generations/Gate.lean:52) proves the exact equivalence between the untapered **prime** magnetization bound and a sine-mass floor. `qal_trivial_range` at line 154 proves an upper bound under its explicit full-alignment size premise. Neither statement concludes RH or an all-polylogarithmic-exponent desert bound.
2. HalfFamily, PartialFamily, HalfDimension and the octet/junction files contain genuine subdimensional sign and height/cut proofs. Their exact content and saved provenance are already reconciled in [SIGN_PROOF_MAP.md](/Volumes/data/Projects/motu/lattice-graph/research/rh-coordination/SIGN_PROOF_MAP.md). This audit does not replace those proofs with a claim that sign structure is missing.
3. [ActualGate.lean:50](/Volumes/data/Projects/motu/lattice-graph/research/novel-V115-lean-foundations-2026-10-29/ActualGate.lean:50) identifies the literal original-weight return, including all prime powers; line 65 proves its finite discrepancy from `originalMangoldtGate`. The amplitude error remains on the right-hand side. No RH proposition appears in the module's endpoint.
4. [PairIntegration.lean:144](/Volumes/data/Projects/motu/lattice-graph/research/novel-V119-phase-decay-2026-10-29/PairIntegration.lean:144) proves an actual pair-overlap bound with a uniform localization constant and the actual finite escape cost. The further uniform `K ε^(-2)` cost bound is not supplied by that theorem. Even a completed transfer estimate would still need signed arithmetic control and an RH implication.
5. [FixedHeightDefect.lean:88](/Volumes/data/Projects/motu/lattice-graph/research/novel-V116-uniform-clock-2026-10-29/FixedHeightDefect.lean:88) proves that the explicitly defined fixed-zero kernel tends uniformly to zero in the polylogarithmic region; the later finite-sum lemmas preserve that scope. It is not an explicit formula for zeta and is not a theorem disproving `D_G → RH`.
6. V109–V114 finite certificates, V118 companion-mixture algebra and V119 signed-compression examples contain no hidden RH endpoint in their full declaration-header scan. For example, [SignedCompressionGate.lean:122](/Volumes/data/Projects/motu/lattice-graph/research/novel-V119-phase-decay-2026-10-29/discovery/SignedCompressionGate.lean:122) identifies the actual gate at cutoff 3; its sign-changing-height examples do not assert or refute the proposed eventual logarithmic upper bound.

The existing Mellin premise is compensated, untapered, two-sided in complex norm, and controls all late cutoffs at a **fixed** height. The map's `D_G` is a one-sided bound for a tapered Mangoldt sum, at growing heights, restricted to `X ≤ (log t)^a`. No source identity inspected supplies that change of quantifiers or removal of compensation. HalfPair's zero-wise algebraic equivalence supplies a different exact RH target, but no link from `D_G` to its right-hand side was found.

## Historical candidates recovered before the priority change

These findings are retained so that older files with names like “closed” or saved terminal counts are not mistaken for a missing current proof. They are **not** presented as new research or as an exhaustive transitive audit of the entire branch.

### Apparent unconditional closures

| Source under `branch/lattice-files/thesis_final/` | Inspected dependency | Disposition |
| --- | --- | --- |
| `16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Closed.lean:85` | `stability_theorem_2026` is an axiom at line 71. Tower variants at lines 125 and 155 use `tower_limit_identity_2026`, an axiom at line 107. | Actual RH conclusion, but not an unconditional standard-axiom proof. |
| Same tree, `RHClose/WaveClose.lean:98` | Uses `waveAvg_realRooted_all`, whose proof is `sorry` at line 65. `stripApprox_lt_half` also has a `sorry` at line 87. | Admitted critical input, not a recovered closure. |
| Same tree, `RiemannHypothesis/Retirement.lean:476` | Calls `transport`, with a live `sorry` at line 469. The source already labels this honestly. | Not unconditional. |
| Same tree, `ClassicalRH/CertificateClose.lean:53` | At line 38 the proof invokes `WeilFromPhysics.sigma_localization_from_resolvent`, a named axiom in the imported source. | A finite kernel resolvent certificate does not discharge this analytic RH bridge. |
| `14_number_theory/rh_proof/lean/RHProof/Main.lean:170` | Uses `weil_is_lee_yang_partition_holds`, an axiom at line 158, through Schur/Weil citation axioms. | Typed actual RH, but custom assumptions remain. |
| Same `Main.lean:226`, the Gram route | `ccmMu_nonneg_at_gram` invokes `QuartetForcing.quartet_forcing_yields_rh` at line 207; that chain contains the named forcing/receipt axioms, plus CCM bridge axioms. | Calling the derived Gram positivity a theorem does not remove its axiom dependencies. |
| `lean/Framework/NumberTheory/ComposedProof.lean`, `Framework/Riemann/RHviaGlobalTemperedness.lean` | The apparent RH conclusions are literally `True`. | Placeholder propositions, not actual RH. |
| Vendored `RHCurves` | Finite-field curve point-count bounds. | Genuine different mathematics, not the Riemann zeta claim. |

`Retirement.lean:489,763,770` also exposes geometric-prime-sieve, resolvent-localization and explicit-formula/Li routes with named assumptions. Other old `lean_clean`, `lean_2`, `lean_rh_v428` and YMClay variants follow these same kinds of explicit transfer axioms; byte-distinct variants remain separately inventoried rather than presumed identical.

### Real conditional interfaces that should not be lost

- `RiemannHypothesis/Target.lean:37` derives RH from a norm identity for **every** admissible window; `StabilityHypothesis` is positivity of the full Weil window form. These are different premises from the present finite cosine gate.
- `RHClose/SSCarrierSign.lean:21` derives RH from eventual nonnegativity of the **actual supersingular-tower finite residual**, for every window and eventually every cutoff and level. Its proof uses the fixed-pair residual limit and the cutoff-to-Weil limit. The source does not supply the `hsign` premise. This is a concrete existing signed RH interface, not mere abstract positivity.
- `RHClose/SSCarrierClose.lean:25` assumes two all-window trace/energy convergence statements. `ClippedGlobalClose`, `GoldenHorizonTraceClose`, `ThreeColorHalfClose` and `AnthropicFLTTraceAdapter` package comparable assumptions in structures supplied as theorem arguments. A structure-valued argument is substantive even if a tool counts zero Prop-valued hypotheses.
- `RHClose/BanachResidualClosure.lean:69,104` assumes contraction of an actual Gram-minus-Pólya-residual discrepancy, uniformly at each level for every window. The fixed-point and Ricci-scaling variants at lines 122/162 and 180/223 still require their exact matching data. None instantiates these data from today's octavian return or `D_G`.
- `RHClose/DeBruijnNewman.lean:860`, `LambdaClass.lean:106,165`, `LambdaWeld.lean:54`, `TransformGrowth.lean:238` and `NewmanGeneral.lean:880` provide conditional RH implications or equivalences involving a nonpositive Newman parameter/real-rootedness. They do not prove the parameter nonpositive from the current desert sum.
- `RHClose/BudgetLeastStrip.lean:576,605` proves its budget-transform real-rootedness **assuming** `InitialStripClass` (defined at line 570). The older `DeBruijnBudget.lean:485,508` endpoints still contain `sorry` at lines 504 and 520. The various Budget algebra/limit helpers must not be confused with a completed unconditional RH endpoint.
- `RHClose/WaveDoor.lean:136` proves RH from real-rootedness of every positive-parameter wave average; `WaveClose`'s attempt to discharge precisely that input remains admitted, as above.
- Legacy Generations alternatives include compensated `SpeedTarget`, `SlackTarget`, `SwingTarget` and `CompTarget`, a right-half-plane ξ logarithmic-derivative wall, local uniform nonvanishing approximants, and the height-defect/energy-time-crystal conditions. Their hypotheses are explicit and distinct from `D_G`.

The saved [September27Engine/rh_terminals_2026-09-27.txt](/Volumes/data/Projects/motu/branch/lattice-files/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September27Engine/rh_terminals_2026-09-27.txt) is useful historical endpoint inventory. It is **not** an axiom audit: `HYPS 0` entries include both custom-axiom closures and theorem arguments carrying structures with analytic limit fields. This source inspection found that limitation directly. No fresh historical build is claimed here.

## Recommended map reconciliation

Retain the proved signs, original-height return, geometric estimates, and actual conditional Mellin endpoint. Add HalfPair's already-proved zero-wise mirror equivalence to the available exact RH interfaces, and retain the historical supersingular residual/sign interface as an alternative if that carrier is used. Do not equate those premises with `D_G` without a proved transformation.

The concrete endpoint obligation remains: either prove the displayed `D_G → Mathlib.RiemannHypothesis` with its exact moving-height quantifiers, or derive the precise premise of an existing verified RH interface from the intended objects. Today's source and saved-log review supplies no completed instance of either step. The map should state this bounded conclusion, while leaving unreviewed historical transitive dependency candidates explicitly classified rather than declaring the entire corpus semantically exhausted.
