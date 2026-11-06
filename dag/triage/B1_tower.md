# B1_tower triage (tower / cascade route)

Evidence: Lean, not docstrings. All ten intake modules compile at `work_scan/build`; every constant they declare was run through
`collectAxioms` (scratch files `work_scan/agent_B1/ax_*.lean`, outputs `ax_*.out`): **no `sorryAx`, no `Lean.ofReduceBool`
(native_decide), no non-standard axiom in any of the 10 files**; grep finds no code-level `sorry`/`axiom`. Checked-in-Lean
claims are in `work_scan/agent_B1/t1..t7.lean` (all compile). Per-theorem rows: `dag/triage/B1_tower.tsv` (641 rows;
Lean-generated `eq_n`, `mk.inj`, `mk.injEq`, `sizeOf_spec`, `congr_simp` skipped).

## Summary

Verdicts: NEW 414, COPY 110, CANONICAL 71, SPECIAL_CASE_OF 28, IN_DAG 17, IN_MATHLIB 1.

* The real tower content is **FillM8** (2762 lines), whose header is stale: besides the 58 per-prime Brandt certificates it
  holds a verbatim copy of EsTower (Part 0), the cascade-level builder lemmas, the `23 -> 67` transition map, and the
  pullback machinery with the transition maps `167 -> 167*3` and `167 -> 167*5`. This is exactly the INTAKE rows of
  `dag/plans/2026-11-06_tower_route.md` (A). It serves `RH.CascadeBridge.rh_of_cascadeBridge` hypothesis (A): fields `L`, `e`, `e_B`,
  `e_H`, `e_F`, `e_T`. Nothing in this batch touches (B) (the window map `U`: fields `vis`, `U`, `U_weil`, ... ), which stays OPEN.
* `DimCascade.rh_of_dimCascade` is not a new route: `work_scan/agent_B1/t1.lean` builds `toBridge : DimCascade -> CascadeBridge`
  (tail rungs k >= 3) and closes `RiemannHypothesis` with the sealed `rh_of_cascadeBridge`.
* `WLevel`/`WCascade` is a genuinely different hypothesis structure (rungs are weight-k `WLevel`s), but its own theorems
  `weight_eq_of_hecke`, `e8_d16_not_hecke`, `e8_level167_not_hecke` show `e_T` cannot hold between the E8 / D16+ / level-167
  rungs at a shared prime (the file says this is undecided). All rh-concluding theorems here end in the sealed hub
  (`leaf_iff_photonFree`), so none adds mathematical content beyond photon-free positivity.
* `FillM13` is de Bruijn (route `rh_of_realRooted_near_zero`, batch B2), all 31 theorems are copies; `FillM3M7` is mostly the
  Hecke self-adjointness of the Weil form and the companion framing, 54 of 77 NEW.
* No theorem in the batch concludes `Leaf` or `zeta s != 0`; RH-concluding / RH-iff theorems are listed per file below.

## Per file

### BrandtCharpoly.lean : FILE whole (low priority)
5 NEW, 0 sorries. `(B-3)(B^2+B-1)Q_b(B)=0`, trace 4, `Q_b` values, all by `decide +kernel` on the 15x15 matrix, which I checked equals the
sealed `Ramanujan167.brandt167`. Header says the `Q_b'(0)=120` link is numerology. Route: none. New routes: none.

### Hodge.lean : FILE except 15 (9 IN_DAG, 6 SPECIAL_CASE_OF)
IN_DAG: `hodge_index_abstract` (sealed `E8Hodge.hodge_index_abstract`, checked), `photonFree_iff_hodgeHyp` (sealed, checked), and 7 more
present only in `Vendor.Nov02.E8Hodge`. SPECIAL_CASE_OF (checked in t2/t6): `pfMat_iff_hodgeHyp`, `pfSpan_iff_hodgeHyp`,
`hodgeHyp_iff_index_le_one`, `photonFree_of_index_le_one`, `weil_hodgeHyp_iff_index_le_one`, `photonFree_signature`.
To file (NEW): `hodge_two_vectors`, `hodgeHyp_of_two_vectors`, `hodgeHyp_of_inequality`, `index_le_one_of_photonFree` (no symmetry
hypothesis, unlike the vendored `pf_iff_index_le_one`), `photon_is_ample_class` (route: ConnectWeil / HodgeRealisation door, minor),
and Section 3 (surface Hodge index, ~18 theorems): its inputs are the Prop structures `SeshadriFacts`/`HasDuals`, never discharged; serves no route,
the owner may skip it. Open sorries: none. New routes: none.

### EsTower.lean : FILE whole (CANONICAL for all 65)
No sorries. Generic level builder: `LevelData`, `LevelData.toCascadeLevel` (dimension = number of classes, `hodge` proved by Perron-Frobenius),
`hodgeLap_hodge`, `lap_psd`, `lap_gap`, `pencil_bound`, `symm_bound`, the Eichler-Shimura datum and the chain
`ramanujan_of_eichler -> pencil_of_eichler -> lap_gap_of_eichler`. Routes: `rh_of_cascadeBridge` (A, the `L` field). The Eichler correspondence is
a Prop hypothesis (`EichlerCorrespondence`), not a sorry. `ihara_root_on_circle` (general l) makes the sealed `Ramanujan167.ihara_root_on_circle` its l=2 special case (checked, t3).
`FillM8` Part 0 is a verbatim copy (empty diff). New routes: none.

### DoorCascade.lean : FILE except 3 (QX_prime_side, QX_eq_zero_sum, QX_self_nonneg_of_line are the sealed `StripLevel.Qlevel_*` at a=2-X)
No sorries. Mostly negative / shape results (Fricke reflection is vacuous on windows, W anti-isometry, Weyl stability fails numerically, edge not W-symmetric).
New route: `rh_of_curveTowerLimit (h : CurveTowerLimit) : RiemannHypothesis`, `CurveTowerLimit := forall x>1, g window, poleMoment g = 0 -> exists a : N -> R, (forall n, IsHodgeNeg (a n)) /\ Tendsto a atTop (nhds (weilForm x g))`.
It is circular: `isHodgeNeg_of_nonneg` (every nonnegative real is a Hodge negative) and `curveTowerLimit_of_rh` give `CurveTowerLimit <-> RH`; the proof ends in `Hub.leaf_iff_photonFree`.

### FillM13.lean : SKIP: superseded by plans_2026-11-05/hammer/DeBruijnWired.lean (batch B2)
No sorries, all 31 are COPY (24+ verbatim in DeBruijnWired under the prefix `RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.`; the others in FillDeBruijn/Connect).
Hypotheses `DeBruijnStrip` / `DeBruijnContraction` are named Props (de Bruijn 1950, not proved). Route `rh_of_realRooted_near_zero`.
RH-concluding / iff: `realRooted_zero_iff_rh : RealRooted 0 <-> RiemannHypothesis` (mp is the sealed door at t=0; mpr new);
`rh_of_lambdaT_le_zero (hne : exists s, RealRooted s) (h : LambdaT <= 0) : RH`;
`chain_ends_at_rh (hDB : DeBruijnStrip) (hth : 1/2 <= theta) (hzf : forall s, theta < s.re -> zeta s != 0)` whose last conjunct is `LambdaT <= 0 -> RH`.
All three are consequences of the sealed door; B2 owner to confirm.

### FillM3M7.lean : FILE except 23 (8 IN_DAG, 14 COPY of Companion.lean/Stitches.lean/..., 1 IN_MATHLIB `shift_int`)
No sorries. The 54 NEW: window-side Hecke self-adjointness of the Weil form (`weilBilin_heckeW_symm`, `heckeSelfAdjointW_of_windows`; the unconditional form of
what the sealed `NatData.B_U_heckeW` states under a realisation: serves `U_T` of (B)), the Connes-RZ real-form glue, `Phi_conv_nonneg_of_RH`,
`weilForm_heckeW_le_of_RH`, and the companion route. FillM3M7 holds the proofs (M3/M7) that the Companion copies lack, so it is the more complete file for those.
New routes: `companionUnitary_iff_mathlibRH : CompanionUnitary <-> RiemannHypothesis`, `companionUnitary_iff_pf`
(hypothesis `CompanionUnitary := forall p prime, y>1, u v windows, ... -> 0 <= CompanionQ y p u v`): equivalent to the leaf, no new content (file says so).

### FillM8.lean : FILE except Part 0 (65 COPY of EsTower.lean; replace by `import`)
No sorries. 275 NEW: `BrandtCert`/`RamCert` (kernel-decided Brandt data, exact LDL^T Ramanujan at l=2), 58 x (`goodq`, `ramq`, `bq`) for q = 11..293,
`tower_levels : forall q in levelPrimes, LevelBundle q`, `LevelData.toCascadeLevelC`/`KC_*`, `CascadeLevel.rescale`/`scaleForm`/`normLevel`,
`Map23` (`map23_67`: transition 23 -> 67 over Q(sqrt 5)), `Deg501` (`pull`, `formC_pull`, `pull_hecke`, `pull_fricke`, `towerLevel_transition`,
`map167_501`, `map167_501T`, `map167_835`). Route: `rh_of_cascadeBridge` (A: levels + transition maps).
Caveats found in Lean: (1) `c167` is in a different class order from the sealed `brandt167`/`mass167` (t4: mass lists differ position-wise), so `b167`/`C167` are not the sealed `level167`
(the Laplacian also differs) and `first_eq` is not settled; (2) the level-167*N `CascadeLevel` has `level := 167` (the field must be prime), the 167*N identity lives only in the data;
(3) composition of transition maps (`pull_comp`, mentioned in the tower-route plan) is not in this file; (4) every row is a certificate (Sage data checked by the kernel), not a proof that these are quaternionic Brandt matrices.
New routes: none.

### DimCascade.lean : SKIP (special case of the sealed CascadeBridge)
No sorries. 18 SPECIAL_CASE_OF + `dim_rung167` (rfl). Checked (t1): `toBridge C : CascadeBridge` and `rh_of_cascadeBridge (toBridge C)` give `rh_of_dimCascade`.
New route (not in ROUTES.md, reducible): `rh_of_dimCascade (C : DimCascade) : RiemannHypothesis`; hypotheses: the structure `DimCascade` (rungs `L : N -> CascadeLevel`, level 167 at rung 3, `vis`, `U`, ...). If the owner wants level 167 not first, file only the conversion `toBridge` as a note.

### DimensionCollapse.lean : FILE whole (CANONICAL for 6; CollapseBridge.lean and JensenHardyCollapse.lean (2 sorries in that file) hold copies)
No sorries, imports only sealed DLadder doors. `rh_of_strip (h : forall rho, zeta rho = 0 -> 0 < rho.re -> rho.re < 1 -> rho.re = 1/2) : RH`;
`rh_iff_e8Lines : RH <-> E8Lines`; `rh_iff_d4Lines : RH <-> D4Lines`; `e8Lines_iff_d4Lines`; `d2Lines_iff : D2Lines <-> RH /\ GRHchi4`; `d2Lines_imp_higher`.
These are new RH equivalences (not among the 14 in ROUTES.md section 3), built from sealed `e8_lines_of_rh`, `rh_strip_of_e8_lines`, `d4_*`, `d2_*`.

### WLevel.lean : FILE whole except `wRung_rank_bound` (SPECIAL_CASE_OF `window_rank_bound`)
No sorries. New: `WLevel` (weight-k generalisation of `CascadeLevel`, `toW` embeds it), `e8Rung`, `d16Rung`, `B16_hodge` (Hodge hypothesis for the D16+ rung from sealed `lattice_hodgeHyp`
and `e8_posDef`), `e8_to_d16`, the Hecke-weight obstructions, structure `WCascade`, `rh_of_wCascade (C : WCascade) : RH` (new route, hypothesis the structure; not reducible to
CascadeBridge since rungs are `WLevel`s). Caveat: the file's own `e8_d16_not_hecke` / `e8_level167_not_hecke` show `e_T` is unsatisfiable between these rungs at p = 2, so a `WCascade` as stated needs disjoint Hecke primes or a renormalised `T`.

## Open sorries / axioms

None in code in any file (axiom scan above). The open inputs are Prop hypotheses, not sorries: `EichlerCorrespondence` (EsTower, blocks the generic Ramanujan via Eichler-Shimura for q != the 58 certified primes),
`DeBruijnStrip`/`DeBruijnContraction` (FillM13, blocks de Bruijn route), `SeshadriFacts`/`HasDuals` (Hodge), the structures `CascadeBridge`/`DimCascade`/`WCascade` (their field group (B), the window map `U`, is OPEN and RH-strength).

## Routes not yet in the DAG (RH-concluding or iff)

| theorem | exact hypotheses | note |
|---|---|---|
| `DimCascade.rh_of_dimCascade` | `(C : DimCascade)` | reduces to sealed `rh_of_cascadeBridge` (checked) |
| `WLevel.rh_of_wCascade` | `(C : WCascade)` | new structure; own theorems show `e_T` unsatisfiable on the intended rungs |
| `DoorCascade.rh_of_curveTowerLimit` | `(h : CurveTowerLimit)` | circular: `CurveTowerLimit <-> RH` in file |
| `DimensionCollapse.rh_of_strip` | `(h : forall rho, zeta rho = 0 -> 0 < rho.re -> rho.re < 1 -> rho.re = 1/2)` | restatement of RH |
| `DimensionCollapse.rh_iff_e8Lines`, `rh_iff_d4Lines` | none (iff) | RH <-> Mellin-spectrum lines |
| `DimensionCollapse.d2Lines_iff` | none (iff) | `D2Lines <-> RH /\ GRH(chi_-4)` |
| `FillM3M7.companionUnitary_iff_mathlibRH`, `companionUnitary_iff_pf` | none (iff) | `CompanionUnitary` equivalent to the leaf |
| `FillM13.realRooted_zero_iff_rh` | none (iff) | `RealRooted 0 <-> RH` |
| `FillM13.rh_of_lambdaT_le_zero` | `(hne : exists s, RealRooted s) (h : LambdaT <= 0)` | from sealed `rh_of_realRooted_near_zero` |
| `FillM13.chain_ends_at_rh` | `(hDB : DeBruijnStrip) (hth : 1/2 <= theta) (hzf : forall s, theta < s.re -> riemannZeta s != 0)` | conjunction ending `LambdaT <= 0 -> RH` |
