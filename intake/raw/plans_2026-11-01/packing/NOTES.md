# Packing intake: sources, build, drift fixes (not built; nothing here is sealed)

Tom: "8 and 24... are the densest", "yeah go". Three pieces tying the densest packings (dimensions 8 and 24) to the
photon/cusp split and the Brandt data. See `CONNECTIONS.md` for what each piece proves.

## Files
| File | Piece | Lines |
|---|---|---|
| `E8Theta.lean` | Task 1: weight-4 level-1 forms are `a₀·E₄` (no cusp part), E₄ coefficients `240σ₃(n)` (Mathlib and FLT), E8 root count 240, conditional `θ_E8 = E₄` | 176 |
| `MassFormula.lean` | Task 2: `Σ 1/|Aut| = (p−1)/24` at 41, 83, 167; self-adjointness; row sums 3; Frobenius pair counts 0, 1, 2 | 140 |
| `CohnElkiesBesideWeil.lean` | Task 3: `CohnElkiesAdmissible`, `cohnElkies_lp`, `WeilPositive`, the shared Fourier-positivity lemma, `weilForm_eq_autocorr` | 174 |
| `SpherePacking/**` (25 files) | Task 3: port of the Cohn-Elkies LP bound and lattice Poisson summation | 6290 |

## Sources (read-only originals, per Tom's source rule; not the rh-lean intake copies)
* Cohn-Elkies and Poisson summation: `/Users/tomblackburn/Developer/new-physics/thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/`
  (Lean v4.28.0, Mathlib v4.28.0; it is the Math Inc. Sphere-Packing-Lean tree, 829 files). The 25-file import closure of
  `CohnElkies/PoissonSummationGeneral.lean` and `CohnElkies/LPBound.lean` was ported.
* E8 / modular-form facts read for Task 1: `.../SpherePacking/ModularForms/DimensionFormulas.lean`,
  `.../Lv1Lv2Identities.lean`, `.../Dim8/E8/Basic.lean`, `.../ClassicalRH/GeometricRH.lean`, `.../ClassicalRH/LeechThetaE4Cubed.lean`;
  the OpenAI repo `/Users/tomblackburn/Developer/new-physics/openai-math/lean` (v4.34.1) `OAI/Thesis/RHProof/{MagicFunction32,LPBridge}.lean`
  (it does not contain the sphere-packing library; it imports it and drops those imports in its port).
* Brandt data: sealed `Definitions/Def_RH_Thesis_{Ramanujan167,Cert41,Cert83}.lean` (imported, not copied).
* Modular forms: Mathlib at the pin (`ModularForm.E₄`, `CuspForm.rank_eq_zero_of_weight_lt_twelve`,
  `EisensteinSeries.E_qExpansion_coeff`, `ModularForm.sub_smul_isCuspForm`); FLT vendored
  `Vendor.FLT.Theorems.Thm_ModularCurve_qExpansion_E4_eq_map_eisenstein4`.
* Coordinator note: `e8fold/E8Fold.lean` (uncommitted) has an independent Nat-coded list of the 240 E8 roots in simple-root
  coordinates (`roots_length : roots.length = 240`, `roots_nodup`, `roots_norm_two`). Not imported (it only lists roots; completeness
  of the list is not proved there). `E8Theta.lean` instead proves completeness: it enumerates the whole candidate box in doubled
  coordinates and obtains 240 by the kernel, so the two counts agree.

## Build recipe (memory rules: one `lake env lean` at a time, never `lake build`)
```
ROOT=intake/raw/plans_2026-11-01/packing
LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/.lake/packing/build" lake env lean -R $ROOT \
  -o .lake/packing/build/SpherePacking/<Path>.olean $ROOT/SpherePacking/<Path>.lean     # leaves first, 25 files
LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/.lake/packing/build" lake env lean $ROOT/CohnElkiesBesideWeil.lean
lake env lean $ROOT/E8Theta.lean ; lake env lean $ROOT/MassFormula.lean
```
`.lake/packing/build` is gitignored. All 25 ported files and the three top-level files end with 0 errors (deprecation warnings
such as `Set.mem_setOf_eq` remain). Forbidden-word scan of the folder: none.

## Drift fixes (v4.28.0 to v4.33.1 / Mathlib 0df444a), statements verbatim
Byte-identical to the source (7): `ForMathlib/{FourierLinearEquiv,ENNReal,ZLattice}`, `Basic/PeriodicPacking/DensityFormula`,
`CohnElkies/{DualSubmoduleDiscrete,LPBoundSummability,LatticeSumBounds}`.

One file rename (not a statement change): Lean 4.33.1 rejects a module whose name contains the component `Aux` (reserved file name on
Windows), so `SpherePacking.Basic.PeriodicPacking.Aux` became `...PeriodicPacking.AuxLemmas`; the `public import` lines in
`Theorem22`, `Prereqs`, `LPBoundReindex` were changed to match (these two last files are otherwise identical to the source).

Main cause of the remaining edits: `simp`/`simpa ... using t` now checks `t` against the goal at stricter transparency and no longer sees
through `Set.inter` membership vs `∧`, `∃!` vs `∃`, `g +ᵥ x` for `g` in a submodule vs `↑g + x`, or `𝓕 f` for Schwartz `f` vs `𝓕 ⇑f`; most
fixes turn `simpa ... using t` into `exact t`. File:line = source line.
* `ForMathlib/VolumeOfBalls:23`, `Aux:56`: `[NoAtoms (volume ...)]` to `[NullSingletonClass (volume ...)]` (`NoAtoms` is a deprecated alias that is no longer accepted as a binder; same class).
* `ForMathlib/Encard:34`: `ENat.one_le_iff_ne_zero` to `Order.one_le_iff_ne_zero`; `:73`: `zero_le _` to `zero_le`.
* `PoissonSummationLattices/UnitAddTorus:28,83,92`: `simpa` to `exact`; `:69-70`: `simp [...]` to `rfl`; `:74`: `rw [hconj]; exact`.
* `PoissonSummationLattices/PoissonSummation:48`: `unfold standardLattice; infer_instance`; `:256,:261`: `simpa` to `exact`.
* `PoissonSummationSchwartz/Basic:59,61-62,88,165,333` and `.../PoissonSummation:46`: `simpa` to `exact`; `.../PoissonSummation:345-346`: `Summable.comp_injective` via `have` then `exact`, and `e` added to the next `simpa` set.
* `PoissonSummationGeneral:98,154,176,181,269`: `simpa` to `exact` (154 splits into `have`, `rw [h1, mul_one]`; 181 `simp` to `rfl`).
* `Basic/SpherePacking:58`: `simpa` to `have ... ; rwa [Subtype.dist_eq]`; `:183`: `AddSubgroupClass.coe_norm` to `Submodule.coe_norm`.
* `Aux` (largest): `:167` `Set.mem_of_mem_inter_left`; `:177` `refine Subtype.ext; change ...; rw [add_eq_right]`; `:195-196` `exact hv`; `:210,:221`
  pattern `⟨u, hu⟩` with `Set.mem_of_mem_inter_left`; `:212,:223` `constructor` to `refine Set.mem_inter ?_ ?_`; `:229-230,:235-236` `Subtype.ext` + `change`;
  `:307,:322` `Equiv.subtypeEquivRight` composition; `:339` `public noncomputable instance instFintypeNumReps'` to `@[expose] public noncomputable def` (4.33.1 rejects an
  instance whose arguments `hd`, `hD_isBounded` cannot be found by synthesis; every use passes it explicitly); `:392` `exact`; `:410,:449` `all_goals first | rfl | rw [...]`.
* `Theorem22:46,49,80,119`: `simpa` set or `exact`; `:69-70,:108-109`: `convert volume.mono` to `measure_mono ... trans_eq`.
* `PeriodicConstant:260,:351`; `BoundaryControl:263,268,297,417,422,456,497,547`: `Submodule.vadd_def, vadd_eq_add` added to simp sets, `dsimp [cubeLattice]` to `unfold cubeLattice`, `have ... ; rw ...; exact`.
* `LPBoundAux:94`, `LPBoundCalcLemmas:75`, `LPBoundSwapSums:176` (extra `have ha`), `LPBound:97,129`: `simpa` to `exact` or explicit `trans_eq`.

## Scratch axiom checks (as printed; not left in the files)
```
'RH.Thesis.PackingE8.cuspForm_weight4_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingE8.weight4_eq_smul_E4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingE8.E4_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingE8.weight4_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingE8.eisenstein4_coeff_eq_sigma' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingE8.e8RootsDbl_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingE8.e8Count_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingE8.e8_theta_eq_E4_of_modular' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingMass.eichler41' / eichler83 / eichler167 / selfAdjoint83 / rowSum41 / chain_and_pairs: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingCE.cohnElkies_lp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingCE.cosTransform_autocorr_of_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Thesis.PackingCE.weilForm_eq_autocorr' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchwartzMap.poissonSummation_lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinearProgrammingBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
## Process note
One `lake env lean` was started once while another agent's `lake build` was already running (I ran `pgrep` and the compile in the
same command instead of waiting); every later compile was gated on `pgrep -f "lake build"` being empty. An earlier run of the first
version of `E8Theta.lean` (a 390625-point `piFinset` enumeration) was the memory hog behind the out-of-memory stop; it was replaced by
the 6561 + 256 point enumeration.
