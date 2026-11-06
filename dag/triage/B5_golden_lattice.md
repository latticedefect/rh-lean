# B5_golden_lattice — triage (golden / E8 / lattice / packing)

## Summary

- 28 files, **619 rows** (theorems/lemmas; structure projections, `Q8.mk.*`, `eq_1` skipped). Verdicts: NEW 491, COPY 41, CANONICAL 40, IN_DAG 23, SPECIAL_CASE_OF 20, IN_MATHLIB 2, NO_THEOREMS 2 (the two `AxiomCheck.lean`).
- **No code-level `sorry` or `axiom` in any of the 28 files.** All 665 theorem constants of the 25 compiled modules depend only on `propext`, `Classical.choice`, `Quot.sound` (`collectAxioms`, one run per module against `work_scan/build`). The 3 uncompiled files (`CohnElkiesBesideWeil`, two `AxiomCheck`) import the unbuilt `SpherePacking.*`; the 6 non-SpherePacking theorems of `CohnElkiesBesideWeil` were compiled in scratch with those imports removed (std axioms), `cohnElkies_lp` was decided by reading.
- **Almost nothing in this batch is on a route.** Only two files carry routes to the root: `hammer/WeilCohnElkies.lean` (a new family of doors via Weil "magic" certificates, hypotheses open) and `golden_fold/GoldenFoldVacuous.lean` (shows a sealed door is vacuous, adds a linear-fold door). `FoldDoor` contains RH-equivalent doors that are circular (`FoldStep <-> RH`). Everything else (icosians, E8 roots/fold, octavians, thermo_47, packing counts, mass formulas) serves no door; it is context for sealed GoldenFive/Ramanujan167/DLadder rows.
- **Surprise (Lean-checked):** the sealed door `RH.Window.zeta_ne_zero_of_golden_fold` is *equivalent* to Weil positivity on windows: `golden_fold_hyps_of_nonneg` gives the hypotheses from `0 <= weilForm`, and I proved the converse (hypotheses => `0 <= weilForm`, since `phi^-1 <= 1`) in Lean. phi does no work in that door. The new `zeta_ne_zero_of_linearGoldenFold` needs linear `A`, `K`; existence is not established.
- **Duplicates / supersession.** `FoldDoor` (24/24) is a verbatim copy inside `FoldOrbits` (B6). `IcosianData` is the first 46 lines of `IcosianGroup`. `EulerPoisson` (5/5) and `Regroup` (2/2) are inside `WeilCohnElkies`; `WeilCohnElkies` also contains the whole `HodgeOfDensity.lean` slice (B3). `GoldenDigamma` is the superset of the `SheetSwap.GD` block (27 of 74). `E8Theta` is superseded by sealed `RH.DLadder.thetaE8MF_eq_E4`/`rE8_eq`. 23 rows are IN_DAG (checked as `example : type_of% intake := sealed` or `#check`), 2 IN_MATHLIB, 20 SPECIAL_CASE_OF.
- Mathlib findings: `poissonK_le`/`le_poissonK` (hammer) are corollaries of `re_herglotzRieszKernel_le`/`le_re_herglotzRieszKernel` (proved in Lean); `root_iff_sq5`, `golden_root_iff_isSquare_five` are corollaries of `exists_quadratic_eq_zero`; `isSquare_five_iff_mod_five` is quadratic reciprocity; E8Theta weight-4 lemmas are Mathlib one-liners.

Recommendation counts: FILE whole / near-whole: IcosianGroup, GoldenSplit, Octavians, E8Fold, GoldenDigamma, WeilCohnElkies, GoldenFoldVacuous, OrderLadder, BrandtGolden, E8Arithmetic, MassFormula, Tower, Core, Jitter, CohnElkiesBesideWeil (partial); optional/low value: Packing, Theta, CoxeterFrobenius, DualCertificate, GeomTail. SKIP: A4S4, IcosianData, FoldDoor, EulerPoisson, Regroup, E8Theta, both AxiomChecks.

Method: dupscan rows read; every file read; `lean_run_code` / scratch files under `work_scan/agent_B5/chk/` (c1..c11, ce.lean) for the IN_DAG claims and Mathlib corollaries; `work_scan/agent_B5/ax_*.out` for axioms. Generator: `work_scan/agent_B5/gen.py` (per-name rules; `NEW` = no statement-identical sealed/Mathlib row, searched with dupscan, `lean_local_search`, `lean_leanfinder`; the local index was still warming so absence searches are weak evidence).

## New routes in this batch (RH / leaf / zeta-nonvanishing concluding, not yet in the DAG)

### `hammer/WeilCohnElkies.lean` — Weil "magic" certificates (sphere-packing form of Weil positivity)
Structures (all sorry-free, std axioms): `WeilMagic2 x` (cosine certificate `d,s` inside the photon-free weight and `c,t` outside, all frequencies `> log x`, `lift : forall tau>0, 0 <= (tau^2+1/4)^2 (K_x tau + sum d_j cos(tau s_j)) + sum c_i cos(tau t_i)`), `WeilMagicE x` (same with the Euler-completed kernel `E_x`), `WeilMagicP x` (`lift : 0 <= E_x tau + sum d_j cos(tau s_j) + c * photonK(log x) tau`, no Q-map), `WeilMagicD x` (density form).
- `riemannHypothesis_of_magic2 (H : forall x : R, 2 < x -> Nonempty (WeilMagic2 x)) : RiemannHypothesis`
- `riemannHypothesis_of_magicE (H : forall x : R, 2 < x -> Nonempty (WeilMagicE x)) : RiemannHypothesis`
- `riemannHypothesis_of_magicP (H : forall x : R, 2 < x -> Nonempty (WeilMagicP x)) : RiemannHypothesis`
- `riemannHypothesis_of_magicP_hodge (H : forall x : R, 1 < x -> Nonempty (WeilMagicP x)) : RiemannHypothesis` (via `RH.HodgeRealisation.rh_of_hodgeRealisation`)
- `hodgeRealisation_of_magicP (H : forall x : R, 1 < x -> Nonempty (WeilMagicP x)) : Nonempty RH.HodgeRealisation.HodgeRealisation` and `hodgeRealisation_of_density (rho : R -> R -> R) (hpos : forall x, 1 < x -> forall tau, 0 < tau -> 0 <= rho x tau) (hint : ... IntegrableOn (cosTransform g tau ^ 2 * rho x tau) (Ioi 0)) (hW : forall x, 1 < x -> forall g, IsWindow x g -> poleMoment g = 0 -> weilForm x g = (1/pi) * int_{Ioi 0} cosTransform g tau ^ 2 * rho x tau) : Nonempty HodgeRealisation` (iff RH by sealed `rh_iff_nonempty_hodgeRealisation`).
- `pfLevel_of_magic{,D,2,E,P}` give `RH.Thesis.Transfer.PFLevel x` from one certificate; below `x <= 2` the proofs use sealed `Stitch.B2.photonFree_le_two`.
Route: these feed the PFLevel doors `RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree` / `RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer` directly, i.e. they bypass the open input `RH.Stitch.TransferStep.widen_core` and replace it by an existence statement of a certificate at every level. The open input is therefore `forall x > 2, Nonempty (WeilMagicX x)`, a genuinely new open hypothesis (not provable today; the file's own `Ex_zero_tendsto_atBot` shows the coherent mode `E_x(0) -> -infinity`, so `c * photonK` / the glue `d` must cancel it; non-vacuity unproved). The adjacent recursion `fullLevel_succ_of_domination` + `step_domination_eventually` (FullLevel n and a domination `(1-eps) M <= K + 2 photon + far frequencies` => FullLevel (n+1)) proves the domination only for `tau >= tau_1`; it is a different shape from `widen_core` and does not close it.

### `golden_fold/GoldenFoldVacuous.lean`
- `zeta_ne_zero_of_linearGoldenFold {Hp Hm} [NormedAddCommGroup Hp] [InnerProductSpace R Hp] [NormedAddCommGroup Hm] [InnerProductSpace R Hm] (F : LinearGoldenFold Hp Hm) : forall s : C, 1/2 < s.re -> riemannZeta s != 0`, where `LinearGoldenFold` = linear `A x : (R -> R) ->l[R] Hp`, linear `K x : Hp ->l[R] Hm`, `forall x > 1, forall v, ||K x v|| <= phi^-1 ||v||`, and `forall x > 1, forall g, IsWindow x g -> weilForm x g = ||A x g||^2 - ||K x (A x g)||^2`. A door through the sealed `RH.Window.zeta_ne_zero_of_golden_fold`; whether a linear fold exists is open (it would give a HodgeRealisation-like object).
- `golden_fold_hyps_of_nonneg` is the vacuity of the sealed door (see summary).

### `fold_door/FoldDoor.lean` (all COPY of `FoldOrbits`, B6) — circular
- `rh_of_rungDefinite (h : forall D : R, 2 < D -> D <= 4 -> RungDefinite D) : RiemannHypothesis`; `rh_of_foldStep (hF : FoldStep) : RiemannHypothesis`; `foldStep_iff_rh : FoldStep <-> RiemannHypothesis`. `FoldStep` is RH-strength by its own `foldStep_iff_rh`, so this is a reformulation, not an independent route. (`rungDefinite_of_rh`, `foldStep_of_rh` are the converses; `rungDefinite_gt_four_iff` shows the base fails at `D = 8n+12`.)

### Not new
`CohnElkiesBesideWeil::weilPositive_iff : WeilPositive <-> StabilityHypothesis` is `Iff.rfl` (sealed `Hub.leaf_iff_stability` already links it to RH). `E8Theta::e8_theta_eq_E4_of_modular` concludes `f = E4` under a modularity hypothesis (sealed `thetaE8MF_eq_E4` proves it unconditionally).


## Open `sorry` / `axiom`

None in code in any of the 28 files (grep with comments stripped, plus `collectAxioms` on 665 constants). The only open statements are *hypotheses*: `WeilMagicX` existence (WeilCohnElkies), `LinearGoldenFold` (GoldenFoldVacuous), `FoldStep` (FoldDoor, = RH), `CuspidalFrobAL` (BrandtGolden, quoted Atkin-Lehner link), `GaussDigamma q p` (GoldenDigamma, named Prop), and in `CohnElkiesBesideWeil` the unproved `WeilPositive` (= `StabilityHypothesis`).

## Per file

### `plans_2026-10-31/cfsg/A4S4.lean`

- Rows: IN_DAG 2
- Recommendation: **SKIP: superseded by sealed `RH.CFSG.Glauberman.Dickson.huppert_II_8_17_{b,c}_*` (Theorems + Vendor.Oct31.Dickson); both statements checked identical in Lean.**
- Open sorries: none.
- Routes served: none

### `plans_2026-10-31/golden_icosian/GoldenSplit.lean`

- Rows: SPECIAL_CASE_OF 1, NEW 16, IN_DAG 3
- Recommendation: **FILE except `two_ne_zero_zmod`, `fact_prime_five`, `chi5_two` (sealed) and re-base the local `chi5` onto `RH.Golden.chi5` (`rfl` checked). `root_iff_sq5` is a 4-line Mathlib corollary (optional).**
- Open sorries: none.
- Routes served: none; supports `RH.Golden.zeta_ne_zero_of_goldenRH` / `RH.Shot.zeta_ne_zero_of_goldenEulerProduct` only as arithmetic of chi5 (splitting of primes in Q(sqrt5))

### `plans_2026-10-31/golden_icosian/IcosianData.lean`

- Rows: COPY 4
- Recommendation: **SKIP: superseded by golden_icosian/IcosianGroup.lean (IcosianData.lean is its first 46 lines).**
- Open sorries: none.
- Routes served: none

### `plans_2026-10-31/golden_icosian/IcosianGroup.lean`

- Rows: CANONICAL 4, NEW 46
- Recommendation: **FILE whole (canonical; the 120 unit icosians as a finite subgroup of H, E8 twist trace formula). Serves no door; filing is a data/structure choice.**
- Open sorries: none.
- Routes served: none (icosian lane has no DAG rows; LIVE_PROOF section 11 context only)

### `plans_2026-10-31/thermo_47/Core.lean`

- Rows: NEW 33, SPECIAL_CASE_OF 1, CANONICAL 1, IN_MATHLIB 1
- Recommendation: **FILE except `lcm_general` (Mathlib `Nat.Coprime.lcm_eq_mul`) and `norm_q_cpow_neg` (1-line Mathlib). The numerology block (`forty_seven_*`, `phase_cycle`, `photon_closure`, `electron_short`, `alpha_backbone`, `fib_*`) has no route; the Ihara/photon-gap block (`ihara_*`, `photon_gap*`) generalises sealed `Ramanujan167.ihara_root_on_circle` (q=2) to all q.**
- Open sorries: none.
- Routes served: Ihara block: support for the BrandtTower Ramanujan input of `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors`, weak

### `plans_2026-10-31/thermo_47/Jitter.lean`

- Rows: SPECIAL_CASE_OF 3, NEW 16, COPY 1
- Recommendation: **FILE except `orbit_forms_in_Q_sqrt5` (copy of Core::cheb3_disc_values) and the three Mathlib corollaries (`two_cos_pi_div_five`, `two_cos_two_pi_div_five`, `goldenAngle_irrational`). Class-number-one block is a Gauss-count model; no route.**
- Open sorries: none.
- Routes served: none

### `plans_2026-10-31/thermo_47/Packing.lean`

- Rows: NEW 48, IN_MATHLIB 1
- Recommendation: **FILE except `ico_inner_irrational` (Mathlib `Real.goldenRatio_irrational`) -- or SKIP: finite shell counts (D3, A2, Z3, icosahedron) serve no route.**
- Open sorries: none.
- Routes served: none

### `plans_2026-10-31/thermo_47/Theta.lean`

- Rows: NEW 4
- Recommendation: **FILE (4 finite theta-shell checks) or SKIP: `E4_sq_eq_E8_upto` is only a finite check n<=14; sealed `RH.DLadder.thetaE8MF_eq_E4`/`rE8_eq` already prove Theta_E8=E4.**
- Open sorries: none.
- Routes served: none

### `plans_2026-10-31/thermo_47/Tower.lean`

- Rows: NEW 24, IN_DAG 1
- Recommendation: **FILE except `sigma_prime` (sealed `RH.CascadeBridge.sigma_one_prime`). Needs `Definitions.Def_RH_BrandtTower_Tower` (exists). Useful: `T_sq`, `Pop_photon`, `cusp_gap`, `T_pow_eq_aeval` on the sealed tower; the 47/Fermat/sigma_2 block is a negative numerology test.**
- Open sorries: none.
- Routes served: BrandtTower lemmas: input to `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors` (support only)

### `plans_2026-11-01/connect_groups/BrandtGolden.lean`

- Rows: NEW 10, IN_DAG 3
- Recommendation: **FILE except `frob167_comm`, `brandt_golden_poly_gold1`, `brandt_golden_poly_gold2` (sealed GoldenFive/Ramanujan167). The `CuspidalFrobAL` Atkin-Lehner link is a quoted hypothesis, not proved.**
- Open sorries: none.
- Routes served: none (extends sealed GoldenFive/Ramanujan167 rows)

### `plans_2026-11-01/connect_groups/CoxeterFrobenius.lean`

- Rows: NEW 7
- Recommendation: **FILE whole or SKIP: recomputed E197 traces; the file itself calls the readings numerology. No route.**
- Open sorries: none.
- Routes served: none

### `plans_2026-11-01/connect_groups/E8Arithmetic.lean`

- Rows: NEW 25, COPY 3, CANONICAL 1, IN_DAG 3
- Recommendation: **FILE except `coxE8_pow_thirty`, `goldE8_eq`, `goldE8_golden_conceptual` (sealed) and `cartanE8_symm`, `coxE8_isometry`, `coxE8_pow_six_order_five` (copies of E8Fold; canonical = E8Fold). Canonical here for `coxE8_phi30` (SheetSwap copy).**
- Open sorries: none.
- Routes served: none

### `plans_2026-11-01/connect_groups/Octavians.lean`

- Rows: NEW 21
- Recommendation: **FILE whole (octonion algebra, 240 octavians = E8 roots, Coxeter orbits of size 30). No route; independent construction of the E8 roots from E8Fold.**
- Open sorries: none.
- Routes served: none

### `plans_2026-11-01/connect_groups/OrderLadder.lean`

- Rows: NEW 50, SPECIAL_CASE_OF 2, IN_DAG 1
- Recommendation: **FILE except `golden_trace_of_order_five` (sealed) and the two Mathlib corollaries (`isSquare_five_iff_mod_five`, `golden_root_iff_isSquare_five`). Imports `Vendor.Oct31.GaloisDickson_wave2`, `Vendor.Oct31.CMOrders` (exist).**
- Open sorries: none.
- Routes served: none (A5 clause of sealed `RH.Wiring.galoisImage_cases`; no RH door)

### `plans_2026-11-01/e8fold/E8Fold.lean`

- Rows: NEW 75, IN_DAG 3, CANONICAL 5
- Recommendation: **FILE except `goldE8_eq`, `goldE8_golden`, `coxE8_pow_thirty` (sealed). Canonical for `gR_golden`, `goldE8_trace`, `coxE8_isometry`, `cartanE8_symm`, `c6_pow_five`.**
- Open sorries: none.
- Routes served: none

### `plans_2026-11-01/packing/E8Theta.lean`

- Rows: NEW 3, SPECIAL_CASE_OF 8
- Recommendation: **SKIP: superseded by sealed `RH.DLadder.thetaE8MF_eq_E4`, `rE8_eq`, `RH.E8Hodge.e8_roots_card` plus Mathlib; only the FLT-link lemmas `E4_coeff_FLT`, `eisenstein4_coeff_eq_sigma` and `weight4_coeff` are not in the DAG (low value).**
- Open sorries: none.
- Routes served: none

### `plans_2026-11-01/packing/MassFormula.lean`

- Rows: NEW 22, IN_DAG 3
- Recommendation: **FILE except `massSum167`, `rowSum167`, `selfAdjoint167` (sealed Ramanujan167/GoldenFive). Eichler mass formula at 41/83/167 with sealed Cert41/Cert83 defs.**
- Open sorries: none.
- Routes served: none (data for Brandt rows)

### `plans_2026-11-01/packing_mine/DualCertificate.lean`

- Rows: NEW 1
- Recommendation: **FILE (1 theorem, Delsarte abstract step) -- low value, file says analogy only.**
- Open sorries: none.
- Routes served: none

### `plans_2026-11-01/packing_mine/GeomTail.lean`

- Rows: NEW 9
- Recommendation: **FILE whole if certificate truncations (WeilCohnElkies numerics) will need ratio tail bounds; otherwise SKIP. Provenance: ported from Math Inc. Sphere-Packing-Lean (Apache-2.0 header to keep).**
- Open sorries: none.
- Routes served: none (utility)

### `plans_2026-11-03/fold_door/FoldDoor.lean`

- Rows: COPY 24
- Recommendation: **SKIP: superseded by plans_2026-11-03/fold_orbits/FoldOrbits.lean (B6), which copies FoldDoor verbatim then extends. All 24 theorems are COPY.**
- Open sorries: none.
- Routes served: none; contains RH-equivalent doors (see below)
- New routes: only RH-equivalent: `rh_of_rungDefinite`, `rh_of_foldStep`, `foldStep_iff_rh` (circular, above).

### `plans_2026-11-03/golden_digamma/GoldenDigamma.lean`

- Rows: NEW 37, CANONICAL 21, COPY 2, IN_DAG 1
- Recommendation: **FILE whole (canonical; SheetSwap.GD block in B6 is a verbatim partial copy of 27 of its 74 decls). `goldE8_golden` is sealed; `gR_sq`, `goldE8_trace` also in E8Fold (canonical there).**
- Open sorries: none.
- Routes served: none (order-5 harmonic pair of the triangle-ladder image sum; Gauss digamma at q=5 is a named Prop)

### `plans_2026-11-05/hammer/EulerPoisson.lean`

- Rows: COPY 5
- Recommendation: **SKIP: all 5 theorems are contained in hammer/WeilCohnElkies.lean. (If a Mathlib-only slice is wanted for ForMathlib, note `poissonK_le`/`le_poissonK` are Mathlib corollaries.)**
- Open sorries: none.
- Routes served: none

### `plans_2026-11-05/hammer/Regroup.lean`

- Rows: COPY 2
- Recommendation: **SKIP: both theorems are contained in hammer/WeilCohnElkies.lean.**
- Open sorries: none.
- Routes served: none

### `plans_2026-11-05/hammer/WeilCohnElkies.lean`

- Rows: CANONICAL 8, NEW 38, SPECIAL_CASE_OF 3, IN_DAG 2
- Recommendation: **FILE whole (canonical, superset of EulerPoisson, Regroup and the HodgeOfDensity slice -- B3 owns HodgeOfDensity.lean; reconcile: file once). Except `integrable_window_cos`, `cosTransform_add_win` (sealed in Vendor.Nov01.ConnectWeil) and the three Mathlib Poisson corollaries. Imports are all existing sealed/vendor modules.**
- Open sorries: none.
- Routes served: PFLevel-for-all-x doors (`PhotonFree.zeta_ne_zero_of_photonFree`, `Transfer.zeta_ne_zero_of_base_and_transfer`); recursion lemmas sit next to live `widen_core`
- New routes: yes, `riemannHypothesis_of_magic2/E/P`, `riemannHypothesis_of_magicP_hodge`, `hodgeRealisation_of_magicP/_of_density` (hypotheses above).

### `plans_2026-11-06/golden_fold/GoldenFoldVacuous.lean`

- Rows: NEW 2
- Recommendation: **FILE whole (4 declarations incl. the structure `LinearGoldenFold`). Key: shows the sealed door `RH.Window.zeta_ne_zero_of_golden_fold` is equivalent to Weil positivity; new door needs a LINEAR fold.**
- Open sorries: none.
- Routes served: `RH.Window.zeta_ne_zero_of_golden_fold`
- New routes: yes, `zeta_ne_zero_of_linearGoldenFold` (hypothesis `LinearGoldenFold Hp Hm`, above).

### `plans_2026-11-01/packing/CohnElkiesBesideWeil.lean`

- Rows: NEW 4, SPECIAL_CASE_OF 2, IN_DAG 1
- Recommendation: **FILE except `cohnElkies_lp` (needs the unbuilt SpherePacking port), `window_hasCompactSupport` (sealed), `window_continuous`, `weilPositive_iff` (trivial). Worth filing: `cosTransform_autocorr_of_even`, `cosTransform_autocorr_nonneg`, `weilForm_eq_autocorr`; they compile with the SpherePacking imports removed (checked in scratch).**
- Open sorries: none.
- Routes served: none (explicitly an analogy; no theorem links admissible f to Weil positivity)

### `plans_2026-11-02/sphere_packing/check/AxiomCheck.lean`

- Rows: NO_THEOREMS 1
- Recommendation: **SKIP: `#print axioms` script for the unbuilt SpherePacking port; no declarations.**
- Open sorries: none.
- Routes served: none

### `plans_2026-11-02/sphere_packing_mathinc/check/AxiomCheck.lean`

- Rows: NO_THEOREMS 1
- Recommendation: **SKIP: `#print axioms` script for the unbuilt Math Inc. port; no declarations.**
- Open sorries: none.
- Routes served: none
