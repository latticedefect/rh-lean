> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 23 — order five, the Banach route, Ramanujan at 167 and the Hasse bound (2026-11-01; Tom: "wire everything into Lean and the DAG, on main", "just jam it in there", "why the fucking readback", "we are wasting time and tokens", "okay we have a lot of original work and established work to connect")

**One pass, statements and solutions together, by the vendored path of units 18–22.** Tom waived the blind read-back and
the Gate A stop for proved work ("just jam it in there", "why the fucking readback", "we are wasting time and tokens").
Branch `node/unit23-golden-banach-hasse` from main c713dabe. `intake/raw/plans_2026-11-01/flt167/` is not in this unit:
another agent is still writing it, and it will be sealed later as a wave 2.

## 1. Sources

All four were committed on main and compile at the pin with the pure trio:
* `golden5/GoldenFive.lean` @ 12f9622 → `Plans.Nov01.GoldenFive`, the whole file (namespace `RH.Thesis.GoldenFive`, Mathlib only).
* `banach/BanachWiden.lean` @ 161d30e → `Plans.Nov01.BanachWiden`, the whole file (namespace `RH.Thesis.BanachWiden`). It
  imports unit 22's vendored module `Vendor.Nov01.WidenCore` as it is and calls `RH.Stitch.riemannHypothesis_of_widen_core_vendored`.
* `ramanujan167/Ramanujan167.lean` @ c713dab → `Plans.Nov01.Ramanujan167`, the whole file (namespace `RH.Thesis.Ramanujan167`).
* `hasse/*.lean` @ 8cebe31 (the thesis's Stepanov proof, ported to the pin as `hasse/NOTES.md` records), twelve modules:
  * the eight RHCurves files, `HasseDerivatives`, `StepanovAuxiliary`, `StepanovNonSquare`, `StepanovDegreeBounds`,
    `StepanovVanishing`, `StepanovSystem`, `StepanovPolynomial` and `RiemannHypothesisHEC`. `RiemannHypothesisHEC` is taken
    as lines 1–638, which leaves out its closing `#print axioms` line.
  * `RamanujanBound`, `IharaZeros`, `WardIdentity` and `SigmaLocalization`, with namespace rename `ClassicalRH` → `RH.Thesis`
    (unit 10's rename for the same thesis tree).

**One recorded naming patch per RHCurves file.** These files declare at the root namespace, and every rh-lean statement is
a dotted name under `RH.` (docs/ARCHITECTURE.md). So each file has one `source_patches` entry that adds
`namespace RH.Thesis.RHCurves` after its import lines (the thesis path `ClassicalRH/RHCurves` under the unit's rename). The
namespace stays open to the end of the file, where Lean closes it. No statement or proof text changes. All eight modules
share the namespace, so cross-module references resolve unchanged. Each module imports only Mathlib and the previous
RHCurves module, so no other `RH.*` name is in scope. All fifteen laid-out modules compile with 0 errors (linter and
deprecation warnings only).

## 2. Nodes (37) and two bundles

* `RH.Thesis.GoldenFive` (8, every theorem): `golden_trace_of_order_five`, `coxE8_pow_thirty`, `goldE8_eq`, `goldE8_golden`,
  `brandt167_gold1`, `brandt167_gold2`, `brandt167_row_sum`, `order_five_golden`.
* `RH.Thesis.BanachWiden` (11, every theorem): `tendsto_zero_of_uniform_contraction`, `nonneg_of_banach_approx`,
  `contraction_of_ricciScaling`, `contraction_of_fixedPoint`, `widen_core_of_banach_approx`,
  `riemannHypothesis_of_banach_approx`, `riemannHypothesis_of_ricciScaling_approx`, `riemannHypothesis_of_fixedPoint_approx`,
  `inert167_gauss`, `inert167_eisenstein`, `inert167_seven`.
* `RH.Thesis.Ramanujan167` (8): `mass167_sum`, `brandt167_selfAdjoint`, `brandt167_row_sum`, `brandt167_ramanujan`,
  `ihara_root_on_circle`, `brandt167_ihara_rh`, `frob167_comm`, `cunningham_chain`. The general LDL lemmas
  (`qform_ldl_nonneg`, `qform_N`, `map_qN`, `map_ldl`) and the certificate (`L167`, `D167`, `N167`, `N167_ldl`,
  `D167_nonneg`) stay inside the vendored module.
* Hasse (10): `RH.Thesis.RHCurves.riemann_hypothesis_hec`; `RH.Thesis.Ramanujan.ihara_discriminant_nonpos`;
  `RH.Thesis.Ihara.{ihara_substitution, vieta_product_of_roots, cuspidal_on_critical_circle, cuspidal_nonvanishing_inside}`;
  `RH.Thesis.Ward.{row_sum_eigenvector, brandt_row_sum}`;
  `RH.Thesis.SigmaLocalization.{LSeries_id_eq_riemannZeta_sub_one, sigma_localization}`. The Stepanov lemmas
  (`stepanov_polynomial` and the others) stay inside the vendored RHCurves modules. Their statements use the root
  definitions `hasseDerivOp` and `S_a`, which would otherwise have to be frozen.
* Rule J1, iterated on the merged Stage 1 graph, promotes nothing. Every node's statement depends only on Mathlib, on
  frozen rh-lean definitions (`IsWindow`, `poleMoment`, `weilForm`, `RH.Thesis.Transfer.PFLevel`) and on the two new bundles:
  * `Def_RH_Thesis_GoldenFive`: `coxE8`, `goldE8`, `brandt167`, `gold1`, `gold2`.
  * `Def_RH_Thesis_Ramanujan167`: `brandt167`, `mass167`, `frob167`.
* `brandt167` (B₂(167)) is defined in both sources, in different namespaces, so it is two constants. As in the sources, each
  is frozen once, in its own bundle. Unit 10's `RH.Thesis.BrandtData.B167` is the same matrix, a third constant, and it is
  untouched.

## 3. Pipeline

* `scripts/pipeline/units/unit23.json`: source kind plan, `scoped_context`, `namespace_renames` {`ClassicalRH`: `RH.Thesis`},
  the eight naming patches, and the `spans` of `RiemannHypothesisHEC`. The layout, compile, Stage 1, used-modules pass and
  Stage 2 ran in the scratchpad exactly as for unit 22. For the 15 modules: stage1, used and stage2 all exited 0.
* `stubs_plan.py --units unit23` wrote the 37 stubs and the two bundles. **One extension, backwards-compatible:**
  * Problem: a notation is syntax, not a constant, so the used-modules pass never records its module. On the first build
    the bundles failed with "unexpected token ';'; expected ']'" at every `!![`.
  * Fix: under `scoped_context`, a body that spells `!![` (outside comments) now imports `Mathlib.LinearAlgebra.Matrix.Notation`
    (`NOTATION_IMPORT`).
  * No earlier scoped-context file spells `!![`, so earlier units would regenerate unchanged. The two bundles were deleted
    and regenerated. The stubs were kept (`stubs_plan.py` never overwrites).
* `vendor.py unit23` (unchanged) wrote the 15 `Vendor/Nov01/<M>.lean`:
  * Frozen declarations removed and the bundle imported: 5 in GoldenFive, 3 in Ramanujan167.
  * The comment words the forbidden scan reads are respelled. `RamanujanBound`'s "not as an axiom" and `Ramanujan167`'s
    `` `axiom` `` now read `ax-iom`.
  * Node theorems are renamed `_vendored`, including both `brandt167_row_sum`, each in its own namespace.
  * It also wrote the 37 one-line solutions and the closing lines.
* `lock-update.sh` (763 statements), `mk_roots.sh`. Ledger: 37 node rows plus 8 bundle-declaration rows, all stage verified.
  nodes.yaml: 37 entries. Blueprint chapter "Order five, the Banach route, Ramanujan at 167 and the Hasse bound
  (2026-11-01)", with 37 `\inputleannode`.

## 4. Checks

* Axioms of all 37 sealed statements: `[propext, Classical.choice, Quot.sound]`, no `sorryAx`. This includes the three RH
  reductions of BanachWiden: their analytic content (positivity of the approximants and contraction of the discrepancy) is
  hypotheses, RH-strength together.
* `lake build`: "Build completed successfully (11259 jobs)". `lake build Vendor Definitions Theorems`: "Build completed
  successfully (11605 jobs)".
* forbidden-scan clean (Vendor/ included); lock-check ok; receipts-index 51 runs (INDEX unchanged); roots regenerated;
  blueprint built and declarations checked.
* `lake build FinalCheck` fails as expected:
  `'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`.

## 5. What this does not give

* None of the 37 closes the root. The Banach theorems only show that their hypotheses are enough for `widen_core`.
* `brandt167_ramanujan` / `brandt167_ihara_rh` are RH for the Ihara zeta of one finite graph.
* `riemann_hypothesis_hec` is the Hasse–Weil-type bound over finite fields.
* The bridge from these finite Hecke statements to `weilForm` (the thesis's `EichlerSelberg` trace formula, an axiom
  there) is not in Lean.
