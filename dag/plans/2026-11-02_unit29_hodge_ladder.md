> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 29 — Hodge realisations, E8 and the lattice ladder, Tom's cascade bridge, the 167 hum (2026-11-02; Tom, relayed: "okay but there is so much more stuff")

**One pass, statements and solutions together, by the vendored path of units 18–28.** No blind read-back, no Gate A stop for proved
work. Branch `node/unit29-hodge-ladder` from main bd7a14c3. Ten modules, each vendored whole (seven with their pasted duplicates left out,
§1); 92 nodes; 9 new bundles (397 frozen declarations); 3 small script changes (§5).

## 0. What it says

The ten files are the 2026-11-02 Hodge / lattice work.
* **Weil's bound from the Hodge hypothesis alone** (`CastelnuovoSeveri`, `RH.WeilCS`). For any symmetric bilinear form with the Hodge hypothesis (no class orthogonal to `H` has positive square): `castelnuovo_severi` (`D² ≤ 2(D·f₁)(D·f₂)`) and `weil_bound` (`(N − q − 1)² ≤ 4g²q`).
* **The E8 Hodge model** (`E8Hodge`, `RH.E8Hodge`). The rank-10 lattice `U ⊕ E8(−1)`: `e8_posDef`, `e8_unimodular`, `e8_even`, the abstract Hodge index, `lattice_hodgeHyp`, `lattice_signature_1_9`, `lattice_photonFree` (the Weil-side shape: one negative direction, photon-free positive), Shioda's shape (`hodge_perp_negDef`, `shioda_e8`) and the 240 roots (`e8_roots_card`, kernel-checked search).
* **The Hodge realisation** (`HodgeRealisation`, `RH.HodgeRealisation`). The type Tom's E8-Hodge hypothesis must inhabit: `rh_of_hodgeRealisation`, `rh_iff_nonempty_hodgeRealisation`, the rank obstruction (`rank_obstruction`, `_gram`, `_lattice`: a rank-10 `N x` sees at most 9 Weil-positive windows at one level).
* **The natural Hodge realisation** (`NaturalHodge`, `RH.NaturalHodge`). Fricke and Hecke on windows (`poleMoment_heckeW`: the photon eigenvalue is `p + 1`), `NatData`, `rh_of_natural_even` (the even half suffices), `hodgeHyp_iff_split`, `weilForm_level`, the odd half (`oddLinear_iff`, `oddDiag_iff`) and the level-167 finite model (`finite167_even_hodge`, `finite167_odd_neg`, `finite167_photon_eigenvalue`).
* **The D-ladder.** One weight-generic theta/Mellin machinery (`ThetaData`, `thetaFE`; owner `E8Absorption`, `RH.E8Absorption`: `hasMellin_P8_epstein`, `hasMellin_P8reg`, `Λ8_functional`, the residues) and the rungs: `D = 8` (`DLadder`, `RH.DLadder`: `Θ_E8 = E₄`, `r(n) = 240σ₃(n)`, `Z_E8(s) = 240·2^{-s}ζ(s)ζ(s−3)`, the continuation, the lines `Re(s/8) = 1/8, 7/8`), `D = 2` (`DLadderLow`, `RH.DLadder.Low`: the two-square theorem from scratch, `Z_{ℤ²} = 4ζL(χ₋₄)`, merged lines), `D = 4` (`DLadderFour`, `RH.DLadder.Four`: Jacobi's four-square theorem via the Hurwitz order built from scratch, `Z_{ℤ⁴} = 8(1 − 4^{1−s})ζ(s)ζ(s−1)`, the lines with the extra family `4^{1−s/2} = 1`) and `D = 16` (inside `CascadeBridge`: `Θ_{E8⊕E8} = E₈`, `r = 480σ₇`, `Z = 480·2^{-s}ζ(s)ζ(s−7)`).
* **Tom's cascade bridge** (`CascadeBridge`, `RH.CascadeBridge`). The photon carries `ζ` (`photon_carries_zeta`, `LSeries_sigmaAway`, `brandtTower_photon_all` for the sealed tower at every `n`), the bridge as a structure with `rh_of_cascadeBridge`, the rank caveat (`window_rank_bound`, `level167_window_rank_le_14`, `CascadeBridge.dimension_unbounded`, `level167_not_whole_bridge`) and the `D = 16` rung.
* **167** (`Hum167`, `RH.Hum167`). `cube_bijective_167`, `no_order_three_167`, `inert_omega_167`, `inert_i_167`, `inert_sqrt5_167`, `mod_classes_167`, `rational_cubic_residue_at_inert` and its 167 instance.

## 1. Sources

All ten are committed intake files on main, sorry-free. Each is vendored **whole**, minus the pasted duplicates described below.

| module | intake file | plan_commit | laid out | nodes |
|---|---|---|---|---|
| `Plans.Nov02.CastelnuovoSeveri` | `intake/raw/plans_2026-11-02/weil_cs/CastelnuovoSeveri.lean` | f01645e2 | whole | 2 |
| `Plans.Nov02.E8Hodge` | `.../e8_hodge/E8Hodge.lean` | c26d2a88 | minus `HodgeHyp` (3 lines) | 15 |
| `Plans.Nov02.HodgeRealisation` | `.../e8_hodge/HodgeRealisation.lean` | 640650dc | minus `HodgeHyp` (3 lines) | 6 |
| `Plans.Nov02.NaturalHodge` | `.../e8_hodge/NaturalHodge.lean` | 8931fbe1 | minus `HodgeHyp` (3 lines) | 15 |
| `Plans.Nov02.E8Absorption` | `.../e8_hodge/E8Absorption.lean` | 8931fbe1 | whole | 3 |
| `Plans.Nov02.DLadder` | `.../e8_hodge/DLadder.lean` | eb441684 | minus 99 declarations of E8Absorption (752 lines) | 11 |
| `Plans.Nov02.DLadderLow` | `.../e8_hodge/DLadderLow.lean` | c1198115 | minus 15 declarations of E8Absorption (135 lines) | 7 |
| `Plans.Nov02.DLadderFour` | `.../e8_hodge/DLadderFour.lean` | bd7a14c3 | minus 15 declarations of E8Absorption (139 lines) | 10 |
| `Plans.Nov02.CascadeBridge` | `.../e8_hodge/CascadeBridge.lean` | ba066e64 | minus 135 declarations (752 lines): `HodgeHyp` (1), NaturalHodge's `L167` block (55), E8Absorption (61), DLadder's theta block (18) | 15 |
| `Plans.Nov02.Hum167` | `.../hum167/Hum167.lean` | 33a9031b | whole | 8 |

**Config `scripts/pipeline/units/unit29.json`.** `scoped_context: true`, `namespace_renames` below, no `open_statements`, no `reuse`.

**Deduplication (unit 28's device).** The intake files copied definitions and lemmas from each other. A declaration of a later file is left out (config `spans`) only if
(i) the owner file has a declaration of the same name whose text, comments stripped and whitespace normalised, is identical and whose section `variable`s are equal,
(ii) every declaration of the later file it mentions is itself left out (so the shared copy depends on the shared copy only). For example `CascadeBridge`'s `D16Rung` shares 18 declarations with `DLadder` (`Qi`, `ThetaE8c`, `ThetaH`, `rE8`, `Qh`, `hasSum_fibre`, …), but its `thetaE8MF_eq_E4`, `hasSum_theta_q`, `ThetaE8c_S`, `thetaP_*` are verbatim text over its own, different `thetaP` and stay. One exception, `HodgeHyp` in `CascadeBridge`, differs from the owner's by the binders `{V : Type*} [AddCommGroup V] [Module ℝ V]` written in the signature instead of a `variable` line; they elaborate to the same constant, and the laid-out module compiles with the owner's.
The laid-out module then imports the owner (config `preamble`) and one source patch opens the owner namespaces after its top `namespace` line (`open_owners`). Names the later file declares itself resolve first (a declaration of the current namespace beats an `open`); every omitted name resolves to the owner's.
* Owners: `HodgeHyp` — `CastelnuovoSeveri`; the weight-generic theta/Mellin block, the `E8` Gram equivalence, `Φ`/`Ψ`, `e8Z_thetaData`, `hasMellin_P8reg`, … — `E8Absorption`; `ThetaE8c`, `ThetaH`, `rE8`, `hasSum_fibre`, … — `DLadder`; the `L167` block — `NaturalHodge`. The owner modules therefore compile first (config order).
* **Kept separate (copies differ).** `ThetaData`, `thetaFE`, `integrableOn_G`, `summable_rpow`, `hasSum_mellin_thetaFE`, `Λ_eq_epstein`, `periodized(Reg)`, `hasMellin_periodized(Reg)`, `Λ_functional`, `Λ_differentiableAt` differ between `E8Absorption`, `DLadderLow`, `DLadderFour` and `CascadeBridge`'s `D16Rung` (the structure carries different fields/weights), so each lives in its own namespace; so do the `D16Rung` copies of `thetaE8MF`, `thetaE8MF_eq_E4`, `rE8_eq`, `thetaP_*` that depend on them. `NaturalHodge.HodgeRealisation` extends `HodgeCore` and is not `HodgeRealisation.HodgeRealisation`; the two are different structures with the same short name. `DLadder.Z4_inversion` and `DLadder.Four.Z4_inversion` (likewise `Z2_inversion` in `DLadderLow`) are equal statements, kept as two declarations; only `DLadder`'s is a node.
* `heckeW` in `NaturalHodge` (a map on windows) and `heckeW` in `CascadeBridge` (the Hecke operator on a module) are different definitions.

**Renames.** `RH.Plans.{WeilCS, E8Hodge, HodgeRealisation, NaturalHodge, E8Absorption, DLadder, CascadeBridge, Hum167}` become `RH.{…}` (`RH.Plans.DLadder.Low` / `.Four` follow as `RH.DLadder.Low` / `.Four`). A grep over `Definitions/`, `Theorems/`, `Vendor/`, `Solutions/`, `ForMathlib/`, `Certificates/`, `Refutations/` and `dag/nodes.yaml` found none of the new names on main.

**Imports.** `E8Hodge`, `E8Absorption`, `DLadder*`, `CascadeBridge`, `CastelnuovoSeveri`, `Hum167` use `import Mathlib` as the files have it (as the earlier vendored modules). `HodgeRealisation` imports the sealed `leaf_iff_photonFree`, `leaf_iff_mathlibRH`, `weilForm_combo_all`; `NaturalHodge` additionally `Def_RH_WeilParity_Sectors` and three sealed Ramanujan167/RicciBrandt167 nodes; `CascadeBridge` additionally the sealed `T_level_pow_mul`. All on main and sealed or frozen.

## 2. Frozen objects reused, not refrozen

`RH.Thesis.weilForm`, `IsWindow`, `poleMoment` (`Def_RH_Thesis_WeilForm`), `RH.ConnectWeil.combo`, the sealed hub, `RH.BrandtTower` and the sealed level-167 Brandt/Ricci data, `CartanMatrix.E₈` (Mathlib). Nothing in the ten files restates them.

## 3. Nodes (92) and bundles (9 new)

| namespace | nodes |
|---|---|
| `RH.WeilCS` (2) | `castelnuovo_severi`, `weil_bound` |
| `RH.E8Hodge` (15) | `e8_posDef`, `e8_unimodular`, `e8_even`, `e8_roots_card`, `e8_height_two_card`, `hodge_index_abstract`, `photonFree_iff_hodgeHyp`, `hodge_perp_negSemidef`, `hodge_perp_negDef`, `lattice_hodgeHyp`, `lattice_hodge_index`, `lattice_signature_1_9`, `lattice_photonFree`, `shioda_e8`, `height_int` |
| `RH.HodgeRealisation` (6) | `rh_of_hodgeRealisation`, `rh_iff_nonempty_hodgeRealisation`, `rank_obstruction`, `rank_obstruction_gram`, `rank_obstruction_lattice`, `weilForm_combo_eq_weilGram` |
| `RH.NaturalHodge` (15) | `frickeW_eq_of_isWindow`, `isWindow_heckeW`, `poleMoment_heckeW`, `rh_of_natural`, `rh_of_natural_even`, `natural_iff_even_odd`, `NatData.{hodgeHyp_iff_split, weilForm_level, hodge_descends, B_U_heckeW}`, `oddLinear_iff`, `oddDiag_iff`, `finite167_{photon_eigenvalue, even_hodge, odd_neg}` |
| `RH.E8Absorption` (3) | `hasMellin_P8_epstein`, `hasMellin_P8reg`, `mellin_P8reg_eq_zero_iff` |
| `RH.DLadder` (11) | `thetaE8MF_eq_E4`, `rE8_eq`, `hasSum_theta_q`, `LSeriesHasSum_sigma3`, `ZE8_eq_zeta`, `ZE8cont_eq_Zfun`, `mellin_P8reg_eq_zero_iff_zeta`, `Z4_inversion`, `Z2_inversion`, `e8_lines_of_rh`, `rh_strip_of_e8_lines` |
| `RH.DLadder.Low` (7) | `two_squares_count`, `ZZ2_eq_zeta`, `hasMellin_P2reg`, `mellin_P2reg_eq_zero_iff_zeta`, `d2_lines_of_grh`, `d2_lines_of_rh`, `grh_strip_of_d2_lines` |
| `RH.DLadder.Four` (10) | `jacobi_four_squares`, `card_S_prime`, `card_S_eq`, `ZZ4_eq_zeta`, `hasMellin_P4reg`, `mellin_P4reg_eq_zero_iff_zeta`, `d4_lines_of_rh`, `re_eq_two_of_four_cpow`, `d4_zeros_of_rh`, `rh_strip_of_d4_lines` |
| `RH.CascadeBridge` (15) | `LSeries_sigmaAway`, `photon_carries_zeta`, `brandtTower_photon_all`, `level167_photon_carries_sigma`, `rank_bound`, `window_rank_bound`, `level167_window_rank_le_14`, `rh_of_cascadeBridge`, `CascadeBridge.{level_rank_bound, dimension_unbounded}`, `level167_not_whole_bridge`, `D16Rung.{thetaPairMF_eq, rPair_eq, ZPair_eq_zeta, mellin_P16reg_eq_zero_iff_zeta}` |
| `RH.Hum167` (8) | `cube_bijective_167`, `no_order_three_167`, `inert_omega_167`, `inert_i_167`, `inert_sqrt5_167`, `mod_classes_167`, `rational_cubic_residue_at_inert`, `rational_cubic_residue_167` |

Every headline theorem of the brief is a node except those below, left out for stated reasons:
* `hodgeRealisation_of_specZCohomology` and `hodgeRealisation_of_rh` are `noncomputable def`s (they build a structure); a node is a theorem.
* `theta_E8_inversion` / `thetaE8_inversion` / `theta_E8_eq_jacobi` (`E8Absorption`), `ThetaE8c_S` (`DLadder`) and `L167.BH_pos`, `L167.BH_hodge` (`NaturalHodge`) are proof terms of frozen definitions (`e8Z_thetaData`, `thetaE8MF`, `level167`, `finite167`). A theorem a bundled definition's proof needs must itself be in the bundle (rule J2: a bundle may not cite a node), so they are proved in the `Definitions/` bundles, checked by the kernel there, and are not nodes. The inversion `Θ(1/t) = t⁴Θ(t)` is therefore stated in the vendored `E8Absorption` only through `thetaE8MF_eq_E4`, `hasMellin_P8reg` and `Λ8_functional`, which use it.
* **Five theorems with a non-ASCII name** (`Λ8_functional`, `Λ_E8_residue_four`, `Λ_E8_residue_zero`, `Λ_E8_eq_zero_iff`, `Λ4_functional`) are proved in the vendored modules but are not nodes: the repository's rule is an ASCII identifier for `Theorems/Thm_<id>.lean` (`docs/ARCHITECTURE.md`) and none of the 1000+ statements on main has a non-ASCII file name. They can be added as nodes if Tom wants the rule relaxed or the source renamed (`Lambda8_functional` …).
* `hecke_photon_eigen` (the abstract Hecke lemma behind `photon_carries_zeta`) and the arithmetic of `sigmaAway` are helpers.

**Bundles** (the closure of the nodes' statement dependencies under Stage 1 type and value dependencies **and** Stage 2 syntactic references, so that rfl-simp lemmas named in a proof come along; `closure3.py`):

| bundle | declarations | content |
|---|---|---|
| `Def_RH_WeilCS` | 1 | `HodgeHyp` (used by `E8Hodge`, `HodgeRealisation`, `NaturalHodge`, `CascadeBridge`) |
| `Def_RH_E8Hodge` | 10 | `C8`, `negForm`, `perp`, `Idx`, `U2`, `A0`, `latB`, `Hcls`, `ι8`, `Tu` |
| `Def_RH_HodgeRealisation` | 13 | the structure with its fields and the two field instances, `weilGram` |
| `Def_RH_NaturalHodge` | 120 | log-chart Fricke/Hecke, `HodgeCore`, `NatData`, `NaturalHodgeRealisation`, `EvenNaturalRealisation`, the odd half, the `L167` matrices and certificates, `FiniteNaturalModel`, `finite167` |
| `Def_RH_E8Absorption` | 76 | `ThetaData`, `thetaFE`, Epstein and periodised series, `Z_E8`, `P8`, `P8reg`, `Λ8`, with the helper theorems the definitions use |
| `Def_RH_DLadder` | 26 | `Qi`, `ThetaE8c`, `ThetaH`, `thetaE8MF` (the `ModularForm` with its modularity proofs), `rE8`, `Qh`, `ZE8cont`, `Zfun` |
| `Def_RH_DLadderLow` | 23 | the `D = 2` rung's `ThetaData`, `thetaFE`, `ZZ2`, `P2reg`, `Λ2`, `chiC` |
| `Def_RH_DLadderFour` | 54 | the Hurwitz order, `S`, `ℌ`, `ThetaData`, `thetaFE`, `ZZ4`, `P4reg`, `Λ4` |
| `Def_RH_CascadeBridge` | 74 | `sigmaAway`, `CascadeLevel`, `level167`, `CascadeBridge`, the `D16Rung` objects (`Pair`, `rPair`, `thetaPairMF`, `ZPair`, `P16reg`, …) |

The bundles hold the proofs of the helper theorems their definitions need (about 150 of the 397 rows are theorems or lemmas; the rest are definitions, structure projections and constructors); `E8Absorption`'s bundle is 1443 lines. The proofs are checked once, in `Definitions/`, and cut from the vendored modules.

## 4. Receipts

None. The ten files carry no scripts and no external numbers: the root count 240 is a list checked by `decide +kernel` inside `E8Hodge`, and the lattice statements are Lean statements.

## 5. Pipeline

The stage was run in the untracked `work_unit29/` (unit 28's stage scripts with the paths edited). Laid out and compiled at the pin with `-DautoImplicit=false`: 0 errors for the ten modules (warnings only: unused variables and section variables, `<;>` style, in `DLadder*`). **Three small changes to `scripts/pipeline/`** were necessary for these sources. They are additive (a bundle gains a trailing `attribute [instance]` line, a scoped context gains an `include` line, a cut gains a leading `open … in`); the generated files of units 17–28 exist and are never overwritten, and regenerating them was not run, so whether any of them would differ is unchecked:
1. `stubs_plan.py`, bundles: the `attribute [instance] S.f …` line(s) that directly follow a structure `S` (fields declared `[f : C]`) are carried into the bundle with it. Without them a statement over `HodgeRealisation`, `HodgeCore`, `CascadeLevel`, `CascadeBridge` cannot synthesize `AddCommGroup (R.N x)` and the like. The vendored module keeps its own copy of the line (a repeated `attribute [instance]` is harmless).
2. `stubs_plan.py`, `scoped_context`: a scope-level `include n` / `omit …` line (not `… in`) is part of the scoped context, like a `variable` line. Without it `NatData.weilForm_level`, `hodge_descends`, `B_U_heckeW` were stated without `(n : NatData C)` and failed the closing line.
3. `vendor.py`: the cut of a frozen declaration starts at the earlier of its docstring and its declaration start, so a leading `open X in` / `set_option … in` is cut with it. Before, a dangling `open ModularForm UpperHalfPlane in` attached itself to the next declaration of `CascadeBridge` and made `I` ambiguous.
The stage's used-modules template also attributes the internal auxiliary constants of a definition (`foo.proof_1`, …) to the definition (an inline proof of a `where` structure otherwise contributed no Mathlib import to its bundle); it lives in `work_unit29/`, not in the repository.

Then: `stubs_plan.py <stage>/run . --units unit29` wrote 92 stubs and 9 bundles; `vendor.py unit29 <stage>` wrote `Vendor/Nov02/{CastelnuovoSeveri, E8Hodge, HodgeRealisation, NaturalHodge, E8Absorption, DLadder, DLadderLow, DLadderFour, CascadeBridge, Hum167}.lean`, the 92 solutions and the closing lines; `lock-update.sh` (1017 statements) and `mk_roots.sh` ran. Ledger: 92 node rows, 397 bundle-declaration rows (stage verified) and 10 rows for the left-out duplicates. `nodes.yaml`: 92 entries. A blueprint chapter, "Unit 29: Hodge realisations, E8 and the lattice ladder, Tom's cascade bridge, the 167 hum (2026-11-02)", `c30_unit29_hodge_ladder.tex`, with 92 `\inputleannode`, added to `content.tex` after `c29_unit28_band_enclosure`.

## 6. What this does not give

* **The bridge maps `U_N` are the open input.** `rh_of_cascadeBridge` takes a `CascadeBridge` as its hypothesis, and so do `rh_of_hodgeRealisation` and `rh_of_natural(_even)`. Nothing here constructs a realisation or a bridge. The finite place (level 167) has no windows and no `U`; the link from archimedean windows into it is exactly what no sealed node supplies. The rank caveat is a theorem about this: a finite level of dimension `n` sees at most `n − 1` Weil-positive photon-free windows (level 167: at most 14), so a bridge needs an unbounded tower (`dimension_unbounded`, `level167_not_whole_bridge`) and the finite model cannot be the whole bridge.
* **`HodgeRealisation`'s converse is RH restated.** `rh_iff_nonempty_hodgeRealisation` says a realisation exists iff RH holds; the realisation built under RH is `PF x ⊕ ℝ` with the polarised Weil form, which carries no information beyond RH. Likewise `NaturalHodgeRealisation` is a strengthening whose inhabitation is not claimed equivalent to RH; the Fricke field is free on windows (windows are even), so the wall is the even sector alone (`rh_of_natural_even`).
* **Each ladder rung is RH or GRH in lattice coordinates.** `e8_lines_of_rh` / `rh_strip_of_e8_lines` (and the `D = 2`, `D = 4`, `D = 16` analogues) say that the spectrum of the absorption state vanishes on the lines `Re(s/D)` iff the zeros of `ζ(s/2)ζ(s/2 − k)` (resp. `L(χ₋₄)`) lie on `Re = ½`. The converse directions are restatements of RH (GRH for `D = 2`) in a different variable, not progress towards it. `Θ_E8 = E₄` and `Z_E8 = 240·2^{-s}ζ(s)ζ(s−3)` are proved, but `Λ_{E8}(1) ≠ 0` needs `ζ'(−2) ≠ 0` and is not proved: the point `s = 2` is excluded, as is `4^{1−s/2} = 1` for `D = 4`.
* **`D = 4` is included here** (`DLadderFour`, committed after the first plan of this unit as bd7a14c3): Jacobi's four-square theorem and the `D = 4` rung are nodes. `D = 16` is only the `E8 ⊕ E8` (`D₁₆⁺`) lattice, with `Θ = E₈`.
* **The E8 Hodge model is a consistency check, not a derivation.** `lattice_hodgeHyp` is verified from the explicit positive definiteness of `E8`; `shioda_e8`'s positivity clause is the abstract Hodge ⟹ positive-height implication instantiated. Nothing is about `Spec ℤ`: the Weil form has no a-priori lattice there.
* **`OddSectorPositive` is RH-strength** and not supplied by a sealed theorem (`oddLinear_iff`); `oddDiag_iff` shows the diagonal odd realisation is vacuous.
* **The 167 facts are small decidable statements** (`Hum167`); they do not by themselves connect to the bridge.
* None of the 92 closes the root.

## 7. Checks

* Axioms of all 92 sealed statements (`#print axioms` through `Theorems.Thm_*`, `work_unit29/Ax.lean`): `[propext, Classical.choice, Quot.sound]` for 91, none at all for `mod_classes_167` (`decide`).
* `lake build`: "Build completed successfully (11613 jobs)"; `lake build Theorems` (the 92 closing lines): "Build completed successfully (12196 jobs)".
* forbidden-scan clean; lock-check ok (1017 statements); receipts-index 53 runs; roots regenerated; blueprint built and declarations checked: "blueprint: web built at blueprint/web, declarations checked".
* `lake build FinalCheck` fails as expected:
  `'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`.
