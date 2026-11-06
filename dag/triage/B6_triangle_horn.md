# B6_triangle_horn: triangle groups / horn / scattering / sheet swap

Batch of 19 intake files (`dag/triage/batches.json` key `B6_triangle_horn`). Rows: `dag/triage/B6_triangle_horn.tsv` (883 theorems; 59 Lean-generated structure projections, `injEq`, `sizeOf_spec`, `congr_simp` entries skipped). Evidence files: `work_scan/agent_B6/` (type dumps `v2/out_*.tsv`, `exact?` run `ex*.json` and `exres.json`, Lean checks `chk/*.lean`).

## Summary

- Verdicts: CANONICAL 138, COPY 168, IN_DAG 22, IN_MATHLIB 2, NEW 538, SPECIAL_CASE_OF 15.
- No theorem in this batch proves RH, and none is a genuinely new door: every RH-concluding theorem takes a named open Prop as hypothesis, and each such Prop was shown (Lean examples in `chk/`) to feed the live leaf `RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree` or an existing door.
- Only 2 real code-level `sorry`, both in `plans_2026-11-01/scattering/Scattering.lean`, neither on any route. No `axiom`, no `native_decide`; every other declaration has axioms exactly `propext, Classical.choice, Quot.sound` (`collectAxioms` over all 883).
- Duplication: the triangle files form one tower: `EllipticLimit` (original of Part 0) -> `TriangleGeometric` (Parts 0-5) -> `TriangleFamily` (Parts 0-5 verbatim + Parts 6-8). `TriangleGeometric` is fully superseded (54 of 55 rows COPY, 1 IN_DAG). `Horn` and `HornWick` are NOT versions of each other: Horn = Selberg-trace / spectral-triple route from (2,3,n) to PSL2(Z) (`rh_of_hornLimit`); HornWick = jitterbug / photon-shedding / Brandt-level route (`rh_of_shedIsWeil`); they share only the hub imports. HornWick Part A is a verbatim copy of `attack_thermal/ArchSplit.lean` (diff: header only).
- Files to file: `EllipticLimit`, `TriangleFamily` (minus Part 0 and Part S), `triangle_geometric/Scattering` (canonical Part S), `Horn` (minus Part S), `HornWick` (minus Part A), `Companion`, `FoldOrbits`, `SheetSwap` (minus GD copies), `LadderRing`, `Rankin`, `Rung`, `Screw`, `StepanovChase` (4 theorems), `PointCounts` and `TriangleGroups` (low priority, no route), `11-01 Scattering` (minus the 2 sorry declarations and 9 copy/IN_DAG rows). Skip: `TriangleGeometric` (superseded), `check_exact` (no theorems), `check_feeds` (scan harness; keep only `rh_of_eichlerGram_even` + `hpf_of_hGe` as one small unit).
- Surprises: (1) `check_feeds.rh_of_eichlerGram_even` is a weaker-hypotheses door (the even half of the Eichler Gram hypothesis alone gives RH; it drops `hW`, the odd sector and the second Brandt level of the sealed `PencilGaps` door) and follows in one line from two sealed theorems (Lean-checked). (2) Horn's named Prop `GeomLimit` is already PROVED for every (p,q) as `TriangleFamily.nh_geometric_limit`; the two real gaps are `PositivityDescends` and `HornBridge`, and `Horn.pileup_vacuous` shows the first cannot come from positivity of the compact triples. (3) `exact?` closes any RH-conclusion in this batch with `P2MW.S_RH_riemann_hypothesis.solution` (the root, resting on open `widen_core`); I did not use that as evidence. (4) `Rankin.rankin_closure` is already in the DAG (Solutions theorem `P2mRHRoots.norm_le_of_norm_sum_pow_le`). (5) The repo's post-bash hook prints ~800 `LOCK ... not in statements.lock` lines on every command (pre-existing, unrelated to this task); I did not touch `Theorems/` or `statements.lock`.

## Canonical map for duplicated material

| material | canonical | copies |
|---|---|---|
| EllipticLimit Parts A-C (28 thms, `ellipticKernel_limit` and lemmas) | `triangle_trace/EllipticLimit.lean` | `TriangleFamily` Part 0, `TriangleGeometric` Part 0 |
| triKernel/pslKernel Parts 1-5 (26 thms, `triangle_geometric_limit`, `remainder_vs_cusp_unconditional`) | `triangle_family/TriangleFamily.lean` | `TriangleGeometric` |
| Part S, `cont_density_split` and its 22 lemmas | `triangle_geometric/Scattering.lean` | `Horn` (Part S), `TriangleFamily` (Part S) |
| `cont_scattering_integrated` | `triangle_family/TriangleFamily.lean` | `Horn` |
| HornWick Part A (12 thms, ArchSplit lines 32-297) | `attack_thermal/ArchSplit.lean` (other batch) | `HornWick` Part A (only `archKernel_eq_thesis` is new) |
| Companion algebra (34 thms) | `companion/Companion.lean` | `fill/FillM3M7`, `widen_prime/WidenPrime` (headers say verbatim copy) |
| FoldDoor material (25 thms) | `fold_orbits/FoldOrbits.lean` (superset) | `fold_door/FoldDoor.lean` (other batch; FoldOrbits states it copies FoldDoor verbatim) |
| SheetSwap `GD` namespace (22 thms) | `golden_digamma/GoldenDigamma.lean` (other batch, original) | `SheetSwap` Part 9 |
| 11-01 Scattering Casimir lemmas (4) | `paths/Casimir.lean` (other batch; `doors/door4/Door4.lean` also holds copies) | `scattering/Scattering` |
| `photonFree_of_leeYang_stages` | `connect_leeyang/Composites.lean` (other batch) | `scan/check_feeds` |

Cross-batch caveat: `Companion.sqrt_pow_eq`, `Companion.cosTransform_smul`, `FoldOrbits.rungDefinite_four`, `FoldOrbits.rh_of_rungDefinite` are also copied in 11-05 files (WeilCohnElkies, CollapseBridge, XiReflect, PoissonCount). I kept the 11-03 file canonical; the owner of the 11-05 files should reconcile.

## Per file

### `plans_2026-11-01/scattering/Scattering.lean`
- Counts: COPY 4, IN_DAG 5, NEW 68.
- Recommendation: **FILE except 4 IN_DAG (`Λ_ne_zero_of_one_le_re`, `Λ_ne_zero_of_re_nonpos`, `hasDerivAt_ofReal_cpow'`, `casimir_im'`), `zeta_eq_zero_iff_Λ` (also IN_DAG), and the 4 Casimir copies (`casimir_re'`, `graph_floor_167`, `re_half_of_normSq`, `casimir_floor_iff'`; copies of paths/Casimir and doors/door4). The 2 sorry declarations can only be filed as open statements.**
- Open sorries: `hypLap_eisensteinE` (E(.,s) is a Laplace eigenfunction, Re s>1) and `laxPhillips_modular_exists` (a Lax-Phillips system with modular spectrum exists). No theorem depends on either (`collectAxioms` of every other row is the standard trio); the Lax-Phillips theorems take `L.ModularSpectrum` as a hypothesis. They block no route.
- Routes served: none (equivalences with RH, not doors). The file proves the Eisenstein constant term `eisensteinE_constantTerm` (y^s + phi(s) y^(1-s)), which no sealed theorem has.
- New routes: equivalences only (see list below): `rh_iff_zeta_two_mul`, `rh_iff_resonances_quarter`, `rh_iff_resonances_re_le_quarter`, `rh_iff_casimir_parabola`, `LaxPhillips.rh_iff_LP_vertical`, `LaxPhillips.rh_iff_LP_decay` (the last two under hypothesis `L.ModularSpectrum`).

### `plans_2026-11-02/rh_curves/PointCounts.lean`
- Counts: NEW 43.
- Recommendation: **FILE whole (low priority; `decide +kernel` data)**
- Open sorries: none
- Routes served: none (finite-field RH analogue for the Klein quartic and Bolza curve; sealed neighbour `RH.Thesis.RHCurves.riemann_hypothesis_hec`)
- New routes: none

### `plans_2026-11-02/rh_curves/TriangleGroups.lean`
- Counts: NEW 26.
- Recommendation: **FILE whole (low priority; kernel data)**
- Open sorries: none
- Routes served: none (finite-group calibration of the (2,3,n) ladder). lean_leansearch 'cardinality of SL(2, ZMod n)' found no card formula in Mathlib, so the orders are NEW.
- New routes: none

### `plans_2026-11-02/triangle_trace/EllipticLimit.lean`
- Counts: CANONICAL 28, NEW 17.
- Recommendation: **FILE whole (canonical for the 28 Part A-C theorems; Parts D-E are unique to this file)**
- Open sorries: none
- Routes served: Horn route input `GeomLimit` (order-n elliptic term limit); no sealed door
- New routes: none

### `plans_2026-11-03/attack_curves/Rankin.lean`
- Counts: IN_DAG 1, NEW 7.
- Recommendation: **FILE except `rankin_closure` (IN_DAG: `P2mRHRoots.norm_le_of_norm_sum_pow_le`)**
- Open sorries: none
- Routes served: RH for curves (sealed siblings `RH.WeilCS.weil_bound`, `castelnuovo_severi`, `RHCurves.riemann_hypothesis_hec`); not on the zeta path
- New routes: `weil_rh_of_hodge` concludes `forall i, ||alpha i|| = sqrt q` (RH for curves, all powers) from `RH.WeilCS.HodgeHyp B (f1+f2)` plus the Lefschetz traces; not a zeta route.

### `plans_2026-11-03/attack_curves/Rung.lean`
- Counts: NEW 3.
- Recommendation: **FILE whole**
- Open sorries: none
- Routes served: none (E8 rung D=8m multiplier sign)
- New routes: none

### `plans_2026-11-03/companion/Companion.lean`
- Counts: CANONICAL 34, IN_DAG 4, NEW 20, SPECIAL_CASE_OF 3.
- Recommendation: **FILE except 4 IN_DAG (`poleMoment_smul`, `isWindow_zero`, `weilForm_zero`, `isWindow_hasCompactSupport`); canonical for 34 theorems also in FillM3M7/WidenPrime**
- Open sorries: none
- Routes served: companion algebra (sections 1-3) is the planned `widen_core` companion step (WidenPrime), with no sealed hypothesis; section 5 `CompanionUnitary` is circular with the leaf
- New routes: `CompanionUnitary => RiemannHypothesis / RH.Thesis.RiemannHypothesis / RH.Hub.Leaf / PFP`, hypothesis `CompanionUnitary := forall p prime, y>1, u v windows (heckeW p v a window), poleMoment u = 0, poleMoment v = 0 -> 0 <= CompanionQ y p u v`. Taking v=0 gives PFP, so it is at least leaf-strength; `companionUnitary_of` gives the converse from PFP + `RamanujanBound` + `WeilTriangle`. No new content (B1_tower reaches the same verdict).

### `plans_2026-11-03/fold_orbits/FoldOrbits.lean`
- Counts: CANONICAL 26, NEW 50, SPECIAL_CASE_OF 1.
- Recommendation: **FILE whole (canonical, superset of FoldDoor)**
- Open sorries: none (named Prop `LambdaGRH`, never assumed)
- Routes served: none: equivalences with RH on the lines Re = D/4, D in (2,4]
- New routes: `rh_of_foldStep` (FoldStep => RH), `rh_of_rungDefinite` ((forall D, 2<D<=4 -> RungDefinite D) => RH, `RungDefinite D := forall t, rungM D (D/4+it) ≠ 0`), plus `foldStep_iff_rh`, `noSplit_iff_rh`, `rh_iff_no_badRung`, `rh_iff_strip`. All are iff with RH; `rh_iff_strip` is `Hub.leaf_iff_thesisRH` up to rfl.

### `plans_2026-11-03/horn/Horn.lean`
- Counts: COPY 24, IN_DAG 1, NEW 26, SPECIAL_CASE_OF 1.
- Recommendation: **FILE except Part S (23 copies of triangle_geometric/Scattering), `cont_scattering_integrated` (copy of TriangleFamily) and `differentiableAt_Gammaℝ` (IN_DAG). The 26 NEW theorems are Parts 1-7 (spectral triple, trace data, pile-up, `rh_of_hornLimit`).**
- Open sorries: none
- Routes served: Horn route (not in DAG): HornLimit -> PositivityDescends -> HornBridge -> PFP. `GeomLimit` is proved elsewhere (`TriangleFamily.nh_geometric_limit`). `pileup_vacuous` shows positivity of the compact triples gives no sign to the regularised limit.
- New routes: `rh_of_hornLimit`, hypotheses `{adm : (R->R)->Prop} {Dn : N -> TraceData} {Dc : TraceData} (hL : HornLimit adm Dn Dc) (hd : PositivityDescends adm Dn Dc) (hb : HornBridge adm Dc)`. Closes via `zeta_ne_zero_of_photonFree (hb (hd hL))`: a special case of the live leaf door.

### `plans_2026-11-03/horn_v2/HornWick.lean`
- Counts: COPY 11, IN_DAG 3, NEW 62, SPECIAL_CASE_OF 2.
- Recommendation: **FILE except Part A (12 copies of ArchSplit; keep `archKernel_eq_thesis`) and 3 IN_DAG (`digamma_conj`, `sealed_shed_no_odd`, `sealed_photon_odd`)**
- Open sorries: none
- Routes served: CascadeBridge-style Brandt levels (`Shed.Level`) and the sealed Weil form (Wick part)
- New routes: `photonFree_of_shedIsWeil`, `rh_of_shedIsWeil`, `rh_of_door`, hypothesis `ShedIsWeil L := forall x>1, forall g window at x with poleMoment g = 0, exists k, exists D : (L k).iota -> R, sum D = 0 and weilForm x g = -(L k).hodgeQ D`, for `L : kappa -> Shed.Level`. `rh_of_door (D : Door)`: fields `jitterbug`, `cuspWick` are proved (`ladderStatement_holds`, `cuspStatement_holds`); `shed : forall k, PhotonShedLadder` and `openStep : ShedIsWeil levels` are the hypotheses. The file claims ShedIsWeil is the existential form of CascadeBridge fields U, U_weil, vis_exhaust (no linearity, Hecke, Fricke or directedness), hence weaker than the hypothesis of `rh_of_cascadeBridge`; I did not re-derive that. The file records it as blocked by negatives (Eichler: zeta is the photon part; `u167_wick`, `cand_theta`).

### `plans_2026-11-03/ladder_ring/LadderRing.lean`
- Counts: NEW 35.
- Recommendation: **FILE whole (lean_leansearch for 'every level one modular form is a polynomial in E4 and E6' found only `levelOne_neg_weight_eq_zero`, `levelOne_weight_zero_const`, `levelOne_weight_zero_rank_one`)**
- Open sorries: none
- Routes served: none (E8 footing: Delta=(Theta_E8^3-E6^2)/1728; sealed neighbour `RH.DLadder`)
- New routes: none

### `plans_2026-11-03/scan/check_exact.lean`
- Counts: no theorems.
- Recommendation: **SKIP: no theorems; three `exact?` attempts (PFP leaf, WidenCore 2, RH) that fail by design (`compile error` in work_scan/status.json)**
- Open sorries: none
- Routes served: none
- New routes: none

### `plans_2026-11-03/scan/check_feeds.lean`
- Counts: COPY 1, IN_DAG 3, NEW 11, SPECIAL_CASE_OF 3.
- Recommendation: **SKIP as a file (scan harness over built modules; verdicts in its PHASE2.md). Keep as one small unit: `rh_of_eichlerGram_even` + `hpf_of_hGe`. The rest are re-derivations: `photonFree_of_leeYang_stages` (copy of connect_leeyang/Composites), `pfp_of_specZ`, `weil_stepanov_of_hec`, and 3 IN_DAG (`ip_re_nonneg`, `orbitGram_of_kernel`, `heckeW_photonFree`).**
- Open sorries: none
- Routes served: `rh_of_eichlerGram_even` serves `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors` / `RH.ConnectLeeYang.riemannHypothesis_of_evenSector'`; `hmat_of_widenCore` serves `RH.ConnectWeil.riemannHypothesis_of_matrices`; `bridge_B_U_heckeW` serves `RH.CascadeBridge`
- New routes: `rh_of_eichlerGram_even (B : BrandtTower p) (harch) (ve) (hGe : forall even test g, weil (conv g g) = (B.ip (ve g) (ve g)).re) : RiemannHypothesis`. Lean: equals `riemannHypothesis_of_evenSector' (evenSectorPositive_of_eichlerGram B ve hGe)`; `harch` unused. Strictly fewer hypotheses than the sealed `PencilGaps` door (no `hW`, no odd sector `B' vo hGo`).

### `plans_2026-11-03/screw/Screw.lean`
- Counts: NEW 3.
- Recommendation: **FILE whole**
- Open sorries: none
- Routes served: none (Suzuki: RH <=> Psi>=0; `Psi = W(box)` is not yet a Lean theorem)
- New routes: none

### `plans_2026-11-03/sheet_swap/SheetSwap.lean`
- Counts: COPY 23, IN_DAG 1, NEW 105, SPECIAL_CASE_OF 5.
- Recommendation: **FILE except the 22 GD copies (canonical: golden_digamma/GoldenDigamma), `W_comm_B` (IN_DAG) and the 5 defeq rows (`brandt167_gold1`, `brandt167_gold2`, `W_gold1`, `W_gold2`, `brandt167_eq`)**
- Open sorries: none
- Routes served: none (no sealed door consumes the golden sheet swap; siblings `GoldenFive`, `Connect167`, `RH.Golden.zeta_ne_zero_of_goldenRH`)
- New routes: none

### `plans_2026-11-03/stepanov_chase/StepanovChase.lean`
- Counts: IN_MATHLIB 2, NEW 4.
- Recommendation: **FILE except `product_formula_step` (IN_MATHLIB `Int.eq_zero_of_abs_lt_dvd`) and `adams_comp` (IN_MATHLIB `Polynomial.expand_expand`); 4 NEW remain**
- Open sorries: none
- Routes served: none (curves-vs-zeta obstruction; sealed neighbour `WeilStepanov.weil_stepanov`)
- New routes: none

### `plans_2026-11-03/triangle_family/TriangleFamily.lean`
- Counts: CANONICAL 27, COPY 51, IN_DAG 2, NEW 58.
- Recommendation: **FILE except Part 0 (28 copies of EllipticLimit), Part S (23 copies of triangle_geometric/Scattering), and IN_DAG `sinh_le_mul_cosh'`, `differentiableAt_Gammaℝ`. Keeps Parts 1-5 (26, canonical vs TriangleGeometric), Parts 6-8, `cont_scattering_integrated`.**
- Open sorries: none
- Routes served: Horn route: Parts 1-6 prove GeomLimit for every (p,q); Part 8 = HornLimit <=> hyperbolic difference converges (named structures, nothing claimed)
- New routes: none (Part 8 `hypDifference_carries_primes` states what the hyperbolic difference would have to carry; no RH conclusion)

### `plans_2026-11-03/triangle_geometric/Scattering.lean`
- Counts: CANONICAL 23, IN_DAG 1.
- Recommendation: **FILE whole except IN_DAG `differentiableAt_Gammaℝ` (canonical for Part S, 23 theorems)**
- Open sorries: none
- Routes served: Horn route support (`cont_density_split`)
- New routes: none

### `plans_2026-11-03/triangle_geometric/TriangleGeometric.lean`
- Counts: COPY 54, IN_DAG 1.
- Recommendation: **SKIP: superseded by EllipticLimit (Part 0) + TriangleFamily (Parts 0-5): 54 of 55 theorems are statement-identical copies (dupscan), the remaining one is IN_DAG**
- Open sorries: none
- Routes served: Horn route input only
- New routes: none

## New routes (RH-concluding or iff-RH theorems) with exact hypotheses

None is a hypothesis-free proof; each needs an open named Prop. Types are `ppExpr` output from the compiled modules.

- `scattering/Scattering.lean` `rh_iff_resonances_re_le_quarter` [NEW]: `RiemannHypothesis ↔ ∀ (s : ℂ), 0 < s.re → s.re < 1 / 2 → Scattering.IsPole Scattering.phi s → s.re ≤ 1 / 4`
- `scattering/Scattering.lean` `rh_iff_resonances_quarter` [NEW]: `RiemannHypothesis ↔ ∀ (s : ℂ), 0 < s.re → s.re < 1 / 2 → Scattering.IsPole Scattering.phi s → s.re = 1 / 4`
- `scattering/Scattering.lean` `rh_iff_casimir_parabola` [NEW]: `RiemannHypothesis ↔ ∀ (s : ℂ), 0 < s.re → s.re < 1 / 2 → Scattering.IsPole Scattering.phi s → (T.GraphCasimir.casimir s).re = 3 / 16 + 4 * (T.GraphCasimir.casimir s).im ^ 2`
- `scattering/Scattering.lean` `rh_iff_zeta_two_mul` [NEW]: `RiemannHypothesis ↔ ∀ (s : ℂ), 0 < s.re → s.re < 1 / 2 → riemannZeta (2 * s) = 0 → s.re = 1 / 4`
- `scattering/Scattering.lean` `rh_iff_LP_vertical` [NEW]: `∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (L : Scattering.LaxPhillips H), L.ModularSpectrum → (RiemannHypothesis ↔ ∀ (μ : ℂ), L.IsEigen μ → μ.re = -1 / 4)`
- `scattering/Scattering.lean` `rh_iff_LP_decay` [NEW]: `∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] (L : Scattering.LaxPhillips H), L.ModularSpectrum → (RiemannHypothesis ↔ ∀ (μ : ℂ), ∀ x ∈ L.K, x ≠ 0 → (∀ (t : ℝ), 0 ≤ t → L.Z t x = Complex.exp (μ * ↑t) • x) → ∀ (t : ℝ), 0 ≤ t → ‖L.Z t x‖ ≤ Real.exp (-t / 4) * ‖x‖)`
- `attack_curves/Rankin.lean` `weil_rh_of_hodge` [NEW]: `∀ {V : Type u_1} [inst : AddCommGroup V] [inst_1 : _root_.Module ℝ V] {B : LinearMap.BilinForm ℝ V}, (∀ (x y : V), (B x) y = (B y) x) → ∀ {f₁ f₂ Δ : V} (Γ : ℕ → V) {g : ℝ}, 0 < g → ∀ {q : ℝ}, 0 < q → ∀ {ι : Type u_2} [inst_2 : Fintype ι] (α : ι → ℂ) (σ : ι → ι), (∀ (i : ι), α (σ i) * α i = ↑q) → (B f₁) f₁ = 0 → (B f₂) f₂ = 0 → (B f₁) f₂ = 1 → (B Δ) f₁ = 1 → (B Δ) f₂ = 1 → (B Δ) Δ = 2 - 2 * g → (∀ (n : ℕ), (B (Γ n)) f₁ = 1) → (∀ (n : ℕ), (B (Γ n)) f₂ = q ^ n) → (∀ (n : ℕ), (B (Γ n)) (Γ n) = q ^ n * (2 - 2 * g)) → (∀ (n : ℕ), 1 ≤ n → ↑((B (Γ n)) Δ) = ↑q ^ n + 1 - ∑ i : ι, α i ^ n) → RH.WeilCS.HodgeHyp B (f₁ + f₂) → ∀ (i : ι), ‖α i‖ = √q`
- `companion/Companion.lean` `companionUnitary_imp_leaf` [SPECIAL_CASE_OF]: `Companion.CompanionUnitary → RH.Hub.Leaf`
- `companion/Companion.lean` `companionUnitary_imp_photonFree` [CANONICAL]: `Companion.CompanionUnitary → T.PhotonFree.PhotonFreePositivity`
- `companion/Companion.lean` `companionUnitary_imp_mathlibRH` [SPECIAL_CASE_OF]: `Companion.CompanionUnitary → RiemannHypothesis`
- `companion/Companion.lean` `companionUnitary_imp_thesisRH` [SPECIAL_CASE_OF]: `Companion.CompanionUnitary → T.RiemannHypothesis`
- `fold_orbits/FoldOrbits.lean` `rh_of_foldStep` [CANONICAL]: `RH.FoldOrbits.FoldStep → RiemannHypothesis`
- `fold_orbits/FoldOrbits.lean` `rh_of_rungDefinite` [CANONICAL]: `(∀ (D : ℝ), 2 < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D) → RiemannHypothesis`
- `fold_orbits/FoldOrbits.lean` `foldStep_iff_rh` [CANONICAL]: `RH.FoldOrbits.FoldStep ↔ RiemannHypothesis`
- `fold_orbits/FoldOrbits.lean` `rh_iff_no_badRung` [NEW]: `RiemannHypothesis ↔ ∀ (D : ℝ), 2 < D → D ≤ 4 → D ∉ RH.FoldOrbits.badRungs`
- `fold_orbits/FoldOrbits.lean` `rh_iff_strip` [SPECIAL_CASE_OF]: `RiemannHypothesis ↔ ∀ (ρ : ℂ), RH.FoldOrbits.StripZero ρ → ρ.re = 1 / 2`
- `fold_orbits/FoldOrbits.lean` `noSplit_iff_rh` [NEW]: `∀ (D : ℝ), RH.FoldOrbits.NoSplit D ↔ RiemannHypothesis`
- `horn/Horn.lean` `rh_of_hornLimit` [SPECIAL_CASE_OF]: `∀ {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → Horn.TraceData} {Dc : Horn.TraceData}, Horn.HornLimit adm Dn Dc → Horn.PositivityDescends adm Dn Dc → Horn.HornBridge adm Dc → RiemannHypothesis`
- `horn_v2/HornWick.lean` `rh_of_door` [SPECIAL_CASE_OF]: `∀ (D : HornWick.Door), RiemannHypothesis`
- `horn_v2/HornWick.lean` `photonFree_of_shedIsWeil` [NEW]: `∀ {κ : Type} {L : κ → HornWick.Shed.Level}, HornWick.ShedIsWeil L → T.PhotonFree.PhotonFreePositivity`
- `horn_v2/HornWick.lean` `rh_of_shedIsWeil` [SPECIAL_CASE_OF]: `∀ {κ : Type} {L : κ → HornWick.Shed.Level}, HornWick.ShedIsWeil L → RiemannHypothesis`
- `scan/check_feeds.lean` `photonFree_of_leeYang_stages` [COPY]: `∀ (a : ℕ → ℝ), (∀ (p : ℕ), Nat.Prime p → a p ^ 2 ≤ 4 * ↑p) → ∀ (L : ℂ → ℂ), AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re} → L 2 ≠ 0 → (∀ (s : ℂ), 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0) → TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) L Filter.atTop {s : ℂ | 1 / 2 < s.re} → T.PhotonFree.PhotonFreePositivity`
- `scan/check_feeds.lean` `rh_of_eichlerGram_even` [SPECIAL_CASE_OF]: `∀ {p : ℕ} (B : RH.BrandtTower p), (∀ (g : ℝ → ℝ), RH.WeilParity.IsTest g → RH.WeilParity.ArchIntegrable (RH.WeilParity.conv g g)) → ∀ (ve : (ℝ → ℝ) → Fin B.H → ℂ), (∀ (g : ℝ → ℝ), RH.WeilParity.IsTest g → (∀ (u : ℝ), g (-u) = g u) → RH.WeilParity.weil (RH.WeilParity.conv g g) = (B.ip (ve g) (ve g)).re) → RiemannHypothesis`
- `scan/check_feeds.lean` `pfp_of_specZ` [SPECIAL_CASE_OF]: `∀ (C : RH.HodgeRealisation.SpecZCohomology), T.PhotonFree.PhotonFreePositivity`
- `scan/check_feeds.lean` `weilHodgeIndex_iff_photonFree` [NEW]: `TestE.WeilHodgeIndex ↔ T.PhotonFree.PhotonFreePositivity`

## Real code-level sorry / axiom

- `plans_2026-11-01/scattering/Scattering.lean::hypLap_eisensteinE`: `hypLap (eisensteinE s) z = casimir s * eisensteinE s z` for `1 < s.re`, `0 < z.im` (routine but long). Blocks nothing.
- `plans_2026-11-01/scattering/Scattering.lean::laxPhillips_modular_exists`: `exists H ... (L : LaxPhillips H), L.ModularSpectrum` (not faithfully statable in Mathlib). Blocks nothing (the `rh_iff_LP_*` theorems assume `L.ModularSpectrum`).
- No `axiom` or other `sorryAx` anywhere else in the batch. The third `sorry` that `grep` finds in that file is in its header comment.

## Method and limits

- Theorem list = dupscan rows of the batch (`dag/dupscan.tsv`) minus Lean-generated structure/field entries. Types and axioms come from a Lean meta pass (`work_scan/agent_B6/dump.lean`) over the compiled `Scan.*` modules.
- NEW for statements built only from Mathlib/Theorems/Vendor/Definitions constants (238): re-elaborated without the Scan modules and `exact?` run (`ex*.json`): 29 closed (recorded above as IN_DAG/IN_MATHLIB/SPECIAL_CASE, except the one closed by the root), 181 not closed, 28 elaboration errors (typeclass or heartbeat; the evidence column says undecided by `exact?`). Statements mentioning intake-local definitions (about 640) cannot be Mathlib or sealed duplicates syntactically; for those I relied on dupscan.
- SPECIAL_CASE_OF verdicts were checked by Lean examples in `work_scan/agent_B6/chk/` (a.lean, a2.lean, a3.lean, a4.lean, b1.lean). The claim that `ShedIsWeil` is weaker than the CascadeBridge hypothesis is the file's, not mine.
- Not checked: whether the readings (jitterbug, Ricci flow, E8 fold) are mathematically meaningful; roles describe what the Lean statement says.
