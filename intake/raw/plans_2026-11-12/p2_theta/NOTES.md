# P2, the theta chain: the thesis files compiled at the pin (intake, not built by `lake build`)

Plan `dag/plans/2026-11-10_wire_routes.md` item 3: "The P2 files: compiled at the pin, their gaps stated as open inputs, doors
onto the Lee–Yang route." `dag/STATE.md` §4 row "P2, the theta chain (thesis)". Each file was read end to end, copied from the
rh-lean intake copy of the thesis tree, and compiled at **our pin** (Lean v4.33.1 / Mathlib `0df444a3`). Statements are
verbatim. Only imports, namespaces and three proof sites broken by version drift were changed (listed below).

## Sources (read-only, not edited)
`intake/raw/thesis_rh/lean_rh_final/` at rh-lean commit `14f779d0` (2026-10-25, the commit that last touched every file below;
the thesis's Lean v4.28.0 tree). sha256 prefixes of the sources:

| file here | source (`intake/raw/thesis_rh/lean_rh_final/…`) | lines | sha256 (16) |
|---|---|---|---|
| `ZetaThetaBridge.lean` | `RiemannHypothesis/ZetaThetaBridge.lean` | 38 | `d84b74b4992d3c65` |
| `PrimonGasLeeYang.lean` | `RiemannHypothesis/PrimonGasLeeYang.lean` | 79 | `7feed468681ac8ec` |
| `ConnesChainAHurwitz.lean` | `RiemannHypothesis/ConnesChainA.lean`, lines 46, 61–71, 99 only (a cut) | 99 | `02903ea82dcabeb6` |
| `HurwitzZeros.lean` | `RiemannHypothesis/HurwitzZeros.lean` | 212 | `a6a3faebe82faf60` |
| `LeeYangBridge.lean` | `RiemannHypothesis/LeeYangBridge.lean` | 232 | `7d47e029ae6777f6` |
| `LaguerrePolya.lean` | `RHClose/LaguerrePolya.lean` | 106 | `61709ab1570c9592` |
| `ThetaLeeYang.lean` | `RiemannHypothesis/ThetaLeeYang.lean` | 313 | `cc62089741d92548` |
| `ThetaZerosLattice.lean` | `RHClose/ThetaZerosLattice.lean` | 1124 | `0b7b5d31bbb9c343` |
| `Oscillator.lean` | `RiemannHypothesis/Oscillator.lean` | 223 | `b66fa3476d4279a0` |
| `PolyaCasimir.lean` | `RHClose/PolyaCasimir.lean` | 148 | `5f2cda6b3505f1d9` |
| `ThetaKernelTransform.lean` | `RHClose/ThetaKernelTransform.lean` | 245 | `593df3227035c897` |
| `ThetaBridge.lean` | `RHClose/ThetaBridge.lean` | 162 | `5be5ed2040da7644` |

`HurwitzZeros`, `Oscillator` and the `ConnesChainA` cut are not on the plan's list; they are what `LeeYangBridge`/`LaguerrePolya`
and `PolyaCasimir` import. The plan's "the `Polya*` files" beyond `PolyaCasimir` are not ported (see "Not ported").

## Layout and compile
* Flat: module `X` = file `X.lean`, root this folder. `build.sh X` compiles one file into `.lake/intake_build_p2/` (olean, ilean)
  and writes `X.out`; `test.sh X` compiles without an olean (used for `Axioms.lean`, `P2Door.lean`). One Lean process at a time,
  in dependency order: `ConnesChainAHurwitz, ZetaThetaBridge, PrimonGasLeeYang, HurwitzZeros, LeeYangBridge, LaguerrePolya,
  Oscillator, PolyaCasimir, ThetaKernelTransform, ThetaLeeYang, ThetaZerosLattice, ThetaBridge`.
* The namespace map of the sealing pipeline (`scripts/pipeline/vendor.py`, units 24/35): `RiemannHypothesis` → `RH.Thesis`,
  `RHClose` → `RH.Thesis`, `ClassicalRH.LeeYang` → `RH.Ruelle`, applied to every identifier and `namespace`/`open` line (not to
  file paths in docstrings). The thesis's `RiemannHypothesis.PolyaKernel` content used here (`psi`, `psiD1`, `psiD2`,
  `hasDerivAt_psi`, `hasDerivAt_psiD1`, `phi_eq_psiD`, `jacobiTheta_I_mul_eq`, and `ExplicitFormulaWindows.mellinWindow`) is
  the vendored `RH.Thesis.Polya.HZero` of `Vendor/Nov01/Polya.lean` (same statements and bodies, checked side by side), and
  `PolyaKernel.Phi` is the sealed `RH.Thesis.Polya.Phi`; the `open` lines name those namespaces.
* Imports, thesis → here:
  - `RiemannHypothesis.Zeros` → `Definitions.Def_RH_Thesis_Zeros` (sealed `RH.Thesis.IsNontrivialZero`, `RH.Thesis.RiemannHypothesis`).
  - `RiemannHypothesis.Xi` → `Definitions.Def_RH_Thesis_Xi` (ThetaLeeYang), or `Vendor.Nov01.Xi` + `Theorems.Thm_RH_Thesis_Xi_xi_zero_iff`
    + `Theorems.Thm_RH_Thesis_Xi_xi_differentiable` (LeeYangBridge: `xi`, `xi_zero`, `xi_zero_iff`, `xi_differentiable`).
  - `ClassicalRH.LeeYang.Brandt167` → the sealed `Theorems.Thm_RH_Ruelle_{Brandt167_isingZ_diag_eq_sum, Brandt167_isingZ_diag_self_inversive,
    NSpinFull_ruelle_core, Proof_zeros_on_unit_circle}` (the thesis's `ruelle_core` carried a `sorry`; the sealed one is proved).
  - `RiemannHypothesis.ConnesChainA` → `ConnesChainAHurwitz` (the one definition `HurwitzOnLine`; the thesis module's closure has
    `axiom`s and `sorry`s, none used by HurwitzZeros).
  - `RiemannHypothesis.WeilForm` (Oscillator) → WeilForm's own Mathlib imports (`Gamma.Digamma`, `ArithmeticFunction.VonMangoldt`,
    `Measure.Lebesgue.Integral`) + `Definitions.Def_RH_Thesis_Zeros`; Oscillator uses nothing from WeilForm's declarations.
  - `RiemannHypothesis.PolyaKernelSchwartz`, `RiemannHypothesis.PolyaTransform` → `Vendor.Nov01.Polya`.
  - `RHClose.ArchDominance` (ThetaBridge) → `Vendor.Nov01.Polya` + `SpherePacking.ModularForms.DimensionFormulas`
    (`weight_eight_one_dimensional`, which the thesis reached through ArchDominance's closure).
  - thesis modules ported here → their module name here.
* SpherePacking: `ThetaLeeYang`, `ThetaZerosLattice` (through `theta_half_periods`, i.e. θ(0;τ) ≠ 0 from `H₃_ne_zero`) and
  `ThetaBridge` import the Math Inc Sphere-Packing corpus. Its 50 modules needed here are compiled by `build_sp.sh` from the pin
  port `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port` (commit `2a2ac184`, not edited, the same corpus the thesis
  vendors), in the order `sp_order.txt`, with that port's options; result `sp_build.log` (50/50 ok). **Finding:** 9 of the port's
  files do not compile as committed at the pin: the port changed every `open ModularForm` to `open ModularForm hiding E₄ E₆`, and
  in a module that does not import Mathlib's `ModularForm.E₄` that line fails (`Unknown constant ModularForm.E₄`) and leaves the
  namespace unopened. `build_sp.sh` compiles such a module from a copy under `.lake/intake_build_p2/src/` with that line put back
  to `open ModularForm` (nothing to hide there, so the same names are opened). Modules: `ForMathlib.SlashActions`,
  `ModularForms.SlashActionAuxil`, `QExpansionLemmas.LimitsAtInfinity`, `IsCuspForm`, `QExpansionLemmas.QExpansionAlgebra`,
  `DimGenCongLevels.{Basic, AuxLemmas, FiniteDimensional, NormTransfer}`.

## Fixes for the pin (old → new, one per site)
`convert` now leaves instance-path goals open (`Real.instAddCommGroup = Real.normedCommRing.toAddCommGroup`); `convert!` (the form
the Sphere-Packing port uses for the same drift) closes them by unification:
- `PolyaCasimir.lean:83`: `convert h using 1` → `convert! h using 1`
- `PolyaCasimir.lean:93`: `convert h using 1` → `convert! h using 1`
- `ThetaKernelTransform.lean:203`: `convert h1 using 2 with n` → `convert! h1 using 2 with n`

The other nine files compiled with no proof change.

## Compile results (each `.out` is Lean's output)
| module | result | output |
|---|---|---|
| ConnesChainAHurwitz, ZetaThetaBridge, PrimonGasLeeYang, HurwitzZeros, LeeYangBridge, LaguerrePolya, Oscillator, PolyaCasimir, ThetaKernelTransform, ThetaLeeYang, ThetaBridge | 0 errors | empty |
| ThetaZerosLattice | 0 errors | 12 linter and deprecation warnings (`finset_prod` → `finsetProd`, `Set.mem_setOf_eq`, `push_neg`, `simpa`, two unused names) |

`Axioms.lean` (`test.sh Axioms`, output `Axioms.out`) prints `[propext, Classical.choice, Quot.sound]` for all 28 theorems it
names, among them `ThetaZerosLattice.thetaZerosLattice_holds`, `theta_zeros_re_half_unconditional`, `two_polya_eq_casimir_theta`,
`xi_eq_casimir_symbol_mul_mellinWindow_thetaKernel`, `LeeYangBridge.rh_of_leeYangRepresentation`, `LaguerrePolya.rh_of_realRootedApprox`.
No file here contains `sorry`, `axiom`, `native_decide` or `#eval`.

**`LeeYangRepresentation` is unsatisfiable.** The thesis's own `RHClose/TypedDoorUnsatisfiable.lean` proves
`¬ LeeYangRepresentation` (the uncentered "typed" door: the phase `e^{iθ_k t}` forces `θ_k → 0`, then `Ξ` would be constant on
`ℝ`); the sealed `RH.ConnectRuelle.wZ` is the centered form for that reason (its docstring). So `rh_of_leeYangRepresentation`
compiles with standard axioms but its hypothesis is false; it is not an attack point. That file is not ported here.

## Not ported
The plan's "the `Polya*` files" other than `PolyaCasimir` (23 files in `RHClose/`: `PolyaMixedCutoff`, `PolyaPrimeEnergyLimit`,
`PolyaWeightedIdentity`, `PolyaProbability`, …) are the prime-side energy-limit program (P1, the gap list's G5 side), not the
theta chain; they import `MixedWeilBridge`, `TaperWindow`, `PNTCite`, `WindowL2`, `RealRootedClosed`, `GlobalPeterssonLift`,
`PhiPositivity`, whose closures carry the thesis's `axiom`s and `sorry`s. Three are Mathlib-only (`PolyaMovingIntegral`,
`PolyaMovingWeight`, `PolyaKernelComparisonObstruction`) and are not on the door's path either.
