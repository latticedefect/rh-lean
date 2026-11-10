> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 24 — ξ, its zeros, Hadamard, the reflection, the graph Casimir, the Casimir moments and the Möbius door (2026-11-01; Tom: "you're missing all my work with lee yang, xi and a ton of work", "we have a lot of original work and established work to connect", "copy and paste and see what needs fixing", "just jam it in there", "so not what was copied, what is in the thesis", "I don't want to bloat it all up without having proof path", "no lets bring in the unit 24 stuff then we'll take a look")

**One pass, statements and solutions together, by the vendored path of units 18–23, as unit 23 wave 2 and unit 25.** There is
no blind read-back and no Gate A stop for proved work. As in wave 2 and unit 25, only headline theorems are nodes; there are no
J1 promotions (Tom: "I don't want to bloat it all up without having proof path").
* The work was held after the port (the intake commit only), then brought in: "no lets bring in the unit 24 stuff then we'll
  take a look".
* Branch `node/unit24-xi-casimir`, rebased on main b5b53a69. Its intake commit, recut, is 01dd1d1.

## 1. Sources

`intake/raw/plans_2026-11-01/thesis_xi/` @ 01dd1d1. The files come from the thesis tree
`new-physics/thesis_final/16_riemann_hypothesis/lean_rh_final` @ new-physics d2df593fa, not from the earlier intake copies
("so not what was copied, what is in the thesis"). `NOTES.md` there records:
* the thesis path of every file;
* that the copies under `lean_flt_base/rhclose_port` are byte-identical, uncompiled duplicates;
* the 20 version-drift fixes (v4.28 → v4.33.1; statements verbatim).

Eleven modules, `Plans.Nov01.<Stem>`:
* `Zeros`, `Xi`, `RealZeros`, `XiConj`, `Hadamard`: namespace `RiemannHypothesis → RH.Thesis`, unit 11's rename.
* `Reflection`, `GraphCasimir`, `CasimirMomentPair`, `Andreief`, `CasimirMoments`, `MoebiusDoor`: `RHClose → RH.Thesis`, unit 10's
  rename.

Every statement is under `RH.`.
* **Reused frozen definitions.** The thesis `xi`, `IsNontrivialZero` and `RiemannHypothesis` are unit 11's
  `Def_RH_Thesis_Xi` / `Def_RH_Thesis_Zeros`. They were frozen from these same thesis files, under the same rename.
  * Both are listed with `reuse: true` (wave 2's mechanism), so vendor.py cuts them and imports the frozen bundles. A
    unit-24 change to vendor.py for this was dropped, because wave 2's covers it.
  * `Zeros` has nothing else, so its namespace block is a `vendor_drop` (lines 26–40, importing `Def_RH_Thesis_Zeros`). That
    drops the `set_option … in` line, which would otherwise be orphaned.
* **Layout patches, recorded in the config.** `Reflection`, `GraphCasimir` and `MoebiusDoor` open with a copyright comment
  before their imports. vendor.py reads imports only from the top of the file; the first try left `import Plans.Nov01.*` in the
  vendored body ("unknown module prefix 'Plans'"). One `source_patches` entry each moves the import block above the comment, which
  stays verbatim. No statement or proof text changes.
* `spans` leave out the trailing `#print axioms` lines of `CasimirMomentPair` (1–87), `Andreief` (1–201) and `CasimirMoments`
  (1–254).
* **Dropped: Throat.** It is sealed in unit 25 as `RH.Thesis.Throat` (`Vendor/Nov01/Throat.lean`,
  `Def_RH_Thesis_Throat_Dilate`). No unit-24 module imports it, and no `Def_RH_Throat` or second `Vendor/Nov01/Throat.lean` exists.
* **Not in this unit (List 1b):** `RHClose/NewmanGeneral.lean`, `RiemannHypothesis/PolyaTransform.lean`,
  `RiemannHypothesis/LeeYangBridge.lean`.
  * Their import closures (250, 215 and 62 thesis modules, two of them with SpherePacking) carry `axiom weil_criterion_windows`.
  * NewmanGeneral's and PolyaTransform's also carry three `scaffold_*` axioms (`NOTES.md`).

All eleven laid-out modules compile at the pin with 0 errors. Stage 1, the used-modules pass and Stage 2 all exited 0.

## 2. Nodes (48) and bundles (6 new, 2 reused)

* `RH.Thesis.Xi` (6): `xi_differentiable`, `xi_eq_completed`, `xi_zero_iff`, `xi_growth`, `xi_zeroCount_of_growth`, `xi_zeroCount`.
* `RH.Thesis` (3, RealZeros): `exists_tendsto_alternating_harmonic_pos`, `riemannZeta_ne_zero_of_mem_Ioo`, `xiZero_im_ne_zero`.
* `RH.Thesis.Xi` (4, XiConj): `completedRiemannZeta_conj`, `riemannZeta_conj`, `xi_conj`, `xi_zero_conj`.
* `RH.Thesis.Xi` (5, Hadamard): `xiZeros_summable_inv_sq`, `xiZeros_summable_divisor_inv_sq`,
  `xiFactor_multipliableLocallyUniformlyOn`, `xi_eq_exp_mul_xiProduct`, `logDeriv_xi_eq_add_tsum`.
* `RH.Thesis.Reflection` (5): `reflect_involutive`, `reflect_fixed_iff`, `xi_one_sub`, `isNontrivialZero_reflect`, `rh_iff_reflect_fixed`.
* `RH.Thesis.GraphCasimir` (7): `cosh_half_log`, `photon_eigenvalue`, `photon_casimir_zero`, `casimir_critical_line_ge_quarter`,
  `casimir_im_eq_zero_iff`, `rh_iff_casimir_real`, `rh_iff_casimir_ge_quarter`.
* `RH.Thesis.CasimirMomentPair` (3): `pairGram_det`, `off_line_zero_pair_det_neg`, `off_line_zero_pair_not_posSemidef`.
* `RH.Thesis.Andreief` (2): `andreief`, `andreief_finite`.
* `RH.Thesis.CasimirMoments` (5): `norm_casimir_sub_ge`, `summable_momentTerm`, `factorial_mul_det_finiteHankel`,
  `tendsto_det_finiteHankel`, `det_hankel_mem_cone_of_rh`.
* `RH.Thesis.MoebiusDoor` (8): `mertens_abs_le`, `abel_moebius`, `moebiusIntegral_eq_LSeries`, `moebiusIntegral_differentiableOn`,
  `zeta_mul_moebiusIntegral_eq_one`, `riemannZeta_ne_zero_of_half_lt_re`, `nontrivialZero_one_sub`, `rh_of_mertensSqrt`.
* Names with non-ASCII characters (`completedRiemannZeta₀_growth_on_strip`, `completedRiemannZeta₀_conj`, `Gammaℝ_conj`) are not
  nodes; node ids are `[A-Za-z0-9_]`. All helpers stay in the vendored modules.
* New bundles: they are exactly the closure of the 48 statements' non-theorem dependencies (checked on the Stage 1 graph).
  * `Def_RH_Thesis_Hadamard`: `xiDivisor`, `XiZeros`, `xiFactor`, `xiProduct`.
  * `Def_RH_Thesis_Reflection`: `reflect`.
  * `Def_RH_Thesis_GraphCasimir`: `iharaEig`, `casimir`.
  * `Def_RH_Thesis_CasimirMomentPair`: `pairMoment`, `pairGram`, `casimirPole`.
  * `Def_RH_Thesis_CasimirMoments`: `atom`, `momentTerm`, `moment`, `finiteMoment`, `hankel`, `cone`.
  * `Def_RH_Thesis_MoebiusDoor`: `mertens`, `MertensSqrt`, `moebiusIntegral`.
* Reused: `Def_RH_Thesis_Xi`, `Def_RH_Thesis_Zeros`. Their files are unchanged.

## 3. Pipeline

There are no script changes.
* `scripts/pipeline/units/unit24.json`: source kind plan, `scoped_context`, the two renames, the reused bundles, the three layout
  patches, `vendor_drop` on Zeros, and `spans`.
* `stubs_plan.py` wrote the 48 stubs and the 6 bundles. The 2 reused bundles were kept.
* `vendor.py unit24` wrote the 11 `Vendor/Nov01/<M>.lean` (frozen declarations removed: Zeros 1, plus its dropped block; Xi 1;
  Hadamard 4; Reflection 1; GraphCasimir 2; CasimirMomentPair 3; CasimirMoments 6; MoebiusDoor 3). It also wrote the 48 one-line
  solutions and the closing lines.
  * Comment words the forbidden scan reads (MoebiusDoor's "sorry-filler") are respelled by vendor.py.
* `lock-update.sh` (858 statements) and `mk_roots.sh` ran.
* Ledger: 48 node rows and 19 bundle-declaration rows, stage verified. nodes.yaml: 48 entries.
* A blueprint chapter, "$\xi$, its zeros, Hadamard, the reflection, the graph Casimir and the Möbius door (2026-11-01)", with 48
  `\inputleannode`.

## 4. Checks

* Axioms of all 48 sealed statements: `[propext, Classical.choice, Quot.sound]`.
* `lake build`: "Build completed successfully (11411 jobs)". `lake build Theorems`: "Build completed successfully (11844 jobs)".
* forbidden-scan clean; lock-check ok; receipts-index 51 runs; roots regenerated; blueprint built and declarations checked.
* `lake build FinalCheck` fails as expected: `'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`.

## 5. What this does not give

* None of the 48 closes the root.
* `rh_iff_reflect_fixed`, `rh_iff_casimir_real` and `rh_iff_casimir_ge_quarter` are reformulations of the thesis RH.
* `det_hankel_mem_cone_of_rh` is a consequence of RH. `off_line_zero_pair_det_neg` concerns one conjugate pair, not the full
  moment matrix.
* `rh_of_mertensSqrt` takes the Mertens square-root bound as its hypothesis. That bound is RH-strength.
* **The Λ audit, on the unported `NewmanGeneral.lambdaDN_Phi_le_eighth`.** The thesis kernel is `Φ_thesis(u) = Φ(u/2)`, so the
  thesis's `H t z = 2·H^{classical}_{4t}(2z)`.
  * Its Λ is the classical de Bruijn–Newman constant divided by 4, and `≤ 1/8` is de Bruijn's 1950 bound `Λ ≤ 1/2`. It is not new.
  * Printed axioms, from the thesis's own v4.28 build: the pure trio (`thesis_xi/NOTES.md`).
