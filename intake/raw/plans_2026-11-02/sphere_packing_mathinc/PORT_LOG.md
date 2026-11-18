# Math Inc Sphere-Packing port to Lean v4.33.1 / Mathlib 0df444a -- port log

Source: the Math Inc (Sphere-Packing-Lean, sorry-free) copy in the thesis project, see `SOURCE.md`
(Lean v4.28.0 / Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). Scope (Tom, "for now yes"): the dependency
closure of the dimension-8 main theorem and the magic function only: roots `SpherePacking.Dim8.MainTheorem`,
`Dim8.ScaledMagic`, `Dim8.UpperBound`, `CohnElkies.LPBound` and every `Dim8.MagicFunction.*` module, plus everything they
transitively import. Closure computed from the import graph (`work_spl_mi/graph.py`): **250 modules** (112 `Dim8`,
48 `ModularForms`, 36 `ForMathlib`, 16 `Contour`, 14 `CohnElkies`, 9 `Integration`, 8 `Basic`, 5 `MagicFunction`,
2 `Tactic`). Everything else (all of `Dim24/`, 572 modules, and the remainder) was deleted from the copy.
The regenerated root `port/SpherePacking.lean` imports exactly these 250 modules.

Run: 2026-11-02, plain `lean`, one module at a time, oleans in the untracked `work_spl_mi/build/` (never `lake build`).
Scripts are in `scripts/` here (copies of `work_spl_mi/{compile.sh,drive2.py,fixsimpa.py,graph.py,mklog.py,cyc.sh,sub.py}`).
Per module (repo root, `LEAN=$(lake env which lean)`, `BASE=$(lake env printenv LEAN_PATH)`):

    env LEAN_PATH="work_spl_mi/build:$BASE" $LEAN -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -Dpp.unicode.fun=true -R intake/raw/plans_2026-11-02/sphere_packing_mathinc/port \
      -o work_spl_mi/build/<M>.olean -i work_spl_mi/build/<M>.ilean <port>/<M>.lean

(the thesis lakefile's `leanOptions` for the library). The `module` / `public import` system is kept unchanged.

## Result at the end of this session

**All 252 modules compile (250 closure modules + 2 port-helper modules `ForMathlib.BackportLevelOne`, `ForMathlib.BackportCancelDenoms`), 0 errors, 0 `sorry`, 0 axioms beyond the standard three. `SpherePacking.Dim8.MainTheorem : SpherePackingConstant 8 = E8Packing.density` is proved.**

`SpherePacking.Dim8.MainTheorem` is axiom-clean (`check/AxiomCheck.out`).

## Changes relative to the Math Inc source (no mathematical statement changed, except the forced renames listed)

Forced renames / signature-level edits (every one is a name or an instance-binder replacement; statements are the same):

* Module rename (Lean 4.33 rejects reserved file names, `Aux` on Windows): `SpherePacking.Basic.PeriodicPacking.Aux` ->
  `...PeriodicPacking.AuxLemmas`, `SpherePacking.ModularForms.DimGenCongLevels.Aux` -> `...DimGenCongLevels.AuxLemmas`
  (importers updated).
* `ModularForms/{Eta,Derivative,Delta/Basic,Delta/ImagAxis}.lean`: Math Inc's root-level `def η` collides with the scoped
  notation `η` that Mathlib now exports from `namespace ModularForm` (`DedekindEta`); the identifier is renamed `ηMI`
  (definition and all uses; same definition `cexp (2πi z/24) * ∏' (1 - cexp (2πi (n+1) z))`).
* All files with `open ModularForm ...`: split to `open ModularForm hiding E₄ E₆` because Mathlib now defines
  `ModularForm.E₄ E₆` (level-one, on `(mapGL ℝ).range`), which made `E₄`/`E₆` ambiguous with Math Inc's `E₄ E₆`
  (on `Γ(1)`); Math Inc's definitions are used throughout, as before.
* `ForMathlib/VolumeOfBalls.lean`, `Basic/PeriodicPacking/AuxLemmas.lean`: hypothesis `NoAtoms volume` ->
  `NullSingletonClass volume` (Mathlib renamed the class; `NoAtoms` is a deprecated alias that is no longer a class).
* `Basic/PeriodicPacking/AuxLemmas.lean`: `instance PeriodicSpherePacking.instFintypeNumReps'` -> `@[reducible] def`
  (Lean now rejects an instance whose explicit arguments `hd`, `hD_isBounded` cannot be inferred; it was never usable as an
  instance; callers already pass it explicitly).
* `ModularForms/QExpansionLemmas/LimitsAtInfinity.lean`: `SlashInvariantFormClass.cuspFunction` became
  `UpperHalfPlane.cuspFunction h f` (for `f : ℍ → ℂ`); statement of `modform_tendto_ndhs_zero` now spells
  `UpperHalfPlane.cuspFunction (n:ℝ) ⇑f 0` (same object).
* `Tactic/NormNumI.lean`: see "Forbidden constructs".
* `Dim8/MagicFunction/g/Basic.lean`: added one port-helper theorem `fourier_g_eq` (`fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g = ((↑π*I)/8640)•a + (I/(240*↑π))•b`, the former `hF`/`hFg` of `CohnElkies/IntegralB`, proof unchanged). In `IntegralB` the expression `FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g` fails instance synthesis (`FourierPair`): there the elaborated `NormedSpace ℝ ℝ⁸` takes the path `PiLp.normedSpace … normedField …`, which TC cannot match to `SchwartzMap.instFourierPair`'s `InnerProductSpace.toNormedSpace`, although the types are defeq (an explicit-term `SchwartzMap.instFourierPair` works). The same expression elaborates in `g/Basic`, so the statement lives there and `IntegralB` uses `hFg : (𝓕 g : 𝓢(ℝ⁸,ℂ)) = … := fourier_g_eq`; the follow-up `rw [hLHS]` became `exact hLHS.trans hRHS.symm`. Dependents of `g/Basic` were not recompiled after this addition (it only appends a declaration).
* Mechanical: `simpa ... using e` -> `simpa ... using! e` (Lean >= 4.30 closes `simpa using` at reducible transparency;
  `using!` is the default-transparency form; 60+ sites, automated by `fixsimpa.py`); `convert` -> `convert!` in 16 files
  (instance-argument goals are now left open by `convert`); `Set.mem_setOf_eq` etc. deprecation warnings left as warnings.
* Proof repairs for Mathlib drift (renamed/removed lemmas, `Matrix.SpecialLinearGroup` elements no longer unfolding under
  `simp [S, T]`, the new `UpperHalfPlane.cuspFunction / qExpansion` API, `Set.mem_inter` vs `And`, field-simp output shape,
  `DFunLike.coe_injective'` -> `coe_injective`, etc.). Files touched: see the diff `port/` vs the source tree; a summary:
  `Basic/{Domains/RightHalfPlane,SpherePacking,PeriodicPacking/{AuxLemmas,Theorem22,PeriodicConstant,BoundaryControl}}`,
  `CohnElkies/{LPBoundAux,PoissonSummationLattices/{UnitAddTorus,PoissonSummation}}`, `Contour/{Segments,MobiusInv/Basic,PermJ12Contour}`,
  `Dim8/E8/{Basic,Packing}`, `Dim8/MagicFunction/b/{Psi,Schwartz/PsiExpBounds/PsiSDecay}`, `Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/ContinuationCommon`,
  `ForMathlib/{Encard,ScalarOneForm,UpperHalfPlane,RadialSchwartz/Multidimensional}`,
  `ModularForms/{Cauchylems,CuspFormIsoModforms,Derivative,E2/Transform,Eisenstein,EisensteinBase,Eisensteinqexpansions,Eta,IsCuspForm,JacobiTheta,Lv1Lv2Identities,ResToImagAxis,SlashActionAuxil,Delta/*,DimGenCongLevels/*,QExpansionLemmas/*,SummableLemmas/QExpansion}`.
* No new `Backport*.lean` module was needed (the Mathlib lemmas that the earlier upstream port had to backport already exist
  in a different shape here, or are not used by Math Inc's version, which carries its own Ramanujan/E2 development).

## Forbidden constructs (grep over the whole copied tree, 829 files, before pruning)

* `partial def` (+ `elab`): only `Tactic/NormNumI.lean` (`partial def parse`). **Handled:** rewritten as `parseAux` by structural
  recursion on a fuel argument (`parse z := parseAux 100000 z`, fuel exhaustion throws); same recursion, same `norm_num`
  extensions (`evalComplexEq`, `evalRe`, `evalIm`) and conv tactics `norm_numI`, `norm_numI_parse`. Kept, because Math Inc's
  proofs use these `norm_num` extensions implicitly.
* `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `#eval`, `run_cmd`, `initialize`, `debug.*`, `skipKernelTC`,
  `opaque`, `reduceBool`: **none** in the tree.
* `sorry`: none in code (one hit is a comment, `ModularForms/KleinJ.lean:17`, outside the closure).
* Not forbidden by CLAUDE.md but reported: `decide +kernel` (kernel evaluation, no extra axiom) in `Dim8/E8/Basic.lean:328,432`
  (inside the closure) and in `Dim24/` (pruned); `set_option maxRecDepth/maxHeartbeats` (30+4 sites, all in `Dim24/` except none in the closure
  that was checked); `macro "..." : tactic` aliases in `Dim24/` only.
* `Tactic/FunPropExt.lean` attaches `fun_prop` attributes only (no meta code).

## Axioms (`check/AxiomCheck.lean`, output `check/AxiomCheck.out`)

Every one of the following depends on exactly `[propext, Classical.choice, Quot.sound]`:
`SpherePacking.Dim8.MainTheorem`, `LinearProgrammingBound`, `LinearProgrammingBound'`, `E8Packing_density`,
`MagicFunction.a.Fourier.eig_a` (Fourier a = a), `MagicFunction.b.Fourier.eig_b` (Fourier b = -b),
`MagicFunction.a.SpecialValues.a_zero`, `MagicFunction.b.SpecialValues.b_zero`, `g_zero` (g 0 = 1), `fourier_g_zero` (ĝ 0 = 1),
`g_zero_eq_fourier_g_zero`, sign conditions `MagicFunction.g.CohnElkies.g_nonpos_of_norm_sq_ge_two`,
`...fourier_g_nonneg`, `...g_cohnElkies₁`, `...g_cohnElkies₂`, and the scaled magic function
`SpherePacking.scaledMagic_cohnElkies₁'`, `scaledMagic_cohnElkies₂'`, `scaledMagic_real'`, `scaledMagic_real_fourier'`,
`scaledMagic_zero`, `fourier_scaledMagic_zero`.

## Per-module status (dependency order)

| module | status | warnings | decls using `sorry` | seconds |
|---|---|---|---|---|
| `SpherePacking.Basic.Domains.RightHalfPlane` | ok | 0 | 0 | 1.05 |
| `SpherePacking.Basic.Domains.WedgeSet` | ok | 1 | 0 | 1.38 |
| `SpherePacking.ForMathlib.VolumeOfBalls` | ok | 0 | 0 | 1.36 |
| `SpherePacking.Basic.SpherePacking` | ok | 5 | 0 | 6.47 |
| `SpherePacking.ForMathlib.ENNReal` | ok | 0 | 0 | 0.76 |
| `SpherePacking.ForMathlib.Encard` | ok | 1 | 0 | 0.91 |
| `SpherePacking.ForMathlib.ZLattice` | ok | 0 | 0 | 1.42 |
| `SpherePacking.Basic.PeriodicPacking.AuxLemmas` | ok | 4 | 0 | 3.10 |
| `SpherePacking.Basic.PeriodicPacking.Theorem22` | ok | 2 | 0 | 2.12 |
| `SpherePacking.Basic.PeriodicPacking.DensityFormula` | ok | 3 | 0 | 1.74 |
| `SpherePacking.Basic.PeriodicPacking.PeriodicConstant` | ok | 2 | 0 | 1.80 |
| `SpherePacking.Basic.PeriodicPacking.BoundaryControl` | ok | 12 | 0 | 3.79 |
| `SpherePacking.CohnElkies.DualSubmoduleDiscrete` | ok | 0 | 0 | 1.50 |
| `SpherePacking.CohnElkies.LPBoundAux` | ok | 1 | 0 | 1.88 |
| `SpherePacking.CohnElkies.PoissonSummationLattices.UnitAddTorus` | ok | 0 | 0 | 1.43 |
| `SpherePacking.ForMathlib.FourierLinearEquiv` | ok | 0 | 0 | 1.52 |
| `SpherePacking.CohnElkies.PoissonSummationLattices.PoissonSummation` | ok | 4 | 0 | 2.25 |
| `SpherePacking.CohnElkies.PoissonSummationSchwartz.Basic` | ok | 3 | 0 | 2.41 |
| `SpherePacking.CohnElkies.PoissonSummationSchwartz.PoissonSummation` | ok | 4 | 0 | 2.64 |
| `SpherePacking.CohnElkies.PoissonSummationGeneral` | ok | 0 | 0 | 2.97 |
| `SpherePacking.CohnElkies.Prereqs` | ok | 0 | 0 | 1.89 |
| `SpherePacking.CohnElkies.LPBoundCalcLemmas` | ok | 1 | 0 | 1.40 |
| `SpherePacking.CohnElkies.LPBoundSummability` | ok | 0 | 0 | 1.19 |
| `SpherePacking.CohnElkies.LPBoundReindex` | ok | 1 | 0 | 2.31 |
| `SpherePacking.CohnElkies.LPBoundSwapSums` | ok | 1 | 0 | 2.12 |
| `SpherePacking.CohnElkies.LatticeSumBounds` | ok | 0 | 0 | 1.71 |
| `SpherePacking.CohnElkies.LPBound` | ok | 5 | 0 | 3.39 |
| `SpherePacking.ForMathlib.GaussianFourierCommon` | ok | 0 | 0 | 2.52 |
| `SpherePacking.ForMathlib.GaussianRexpIntegral` | ok | 0 | 0 | 1.45 |
| `SpherePacking.Contour.GaussianIntegral` | ok | 0 | 0 | 1.32 |
| `SpherePacking.Contour.MobiusInv.Basic` | ok | 0 | 0 | 1.21 |
| `SpherePacking.MagicFunction.IntegralParametrisations` | ok | 0 | 0 | 1.37 |
| `SpherePacking.Contour.Segments` | ok | 0 | 0 | 1.23 |
| `SpherePacking.Contour.MobiusInv.Segments` | ok | 0 | 0 | 1.14 |
| `SpherePacking.ForMathlib.ScalarOneForm` | ok | 0 | 0 | 1.05 |
| `SpherePacking.Contour.MobiusInv.ContourChange` | ok | 0 | 0 | 1.66 |
| `SpherePacking.Contour.MobiusInv.LineMap` | ok | 0 | 0 | 1.30 |
| `SpherePacking.Contour.MobiusInv.PermJ12PsiFourier` | ok | 0 | 0 | 1.21 |
| `SpherePacking.Contour.MobiusInv.WedgeSet` | ok | 0 | 0 | 1.37 |
| `SpherePacking.Contour.PermJ12Contour` | ok | 0 | 0 | 1.95 |
| `SpherePacking.Contour.MobiusInv.WedgeSetContour` | ok | 0 | 0 | 1.42 |
| `SpherePacking.Contour.PermJ12CurveIntegral` | ok | 0 | 0 | 1.24 |
| `SpherePacking.ForMathlib.ScalarOneFormDiffContOnCl` | ok | 0 | 0 | 1.11 |
| `SpherePacking.ForMathlib.ScalarOneFormFDeriv` | ok | 0 | 0 | 1.26 |
| `SpherePacking.Contour.PermJ12DiffContOnCl` | ok | 0 | 0 | 1.12 |
| `SpherePacking.Contour.PermJ12Fourier` | ok | 0 | 0 | 1.58 |
| `SpherePacking.Integration.Measure` | ok | 0 | 0 | 1.39 |
| `SpherePacking.Contour.PermJ12FourierCurveIntegral` | ok | 0 | 0 | 1.55 |
| `SpherePacking.Contour.PermJ12Tendsto` | ok | 0 | 0 | 2.24 |
| `SpherePacking.Contour.PermJ5Kernel` | ok | 0 | 0 | 1.22 |
| `SpherePacking.Dim8.E8.Basic` | ok | 7 | 0 | 2.85 |
| `SpherePacking.Dim8.E8.Packing` | ok | 0 | 0 | 2.03 |
| `SpherePacking.ModularForms.CLogArgLemmas` | ok | 0 | 0 | 2.02 |
| `SpherePacking.ForMathlib.Cusps` | ok | 0 | 0 | 1.40 |
| `SpherePacking.ModularForms.CSqrt` | ok | 1 | 0 | 1.37 |
| `SpherePacking.ModularForms.BigO` | ok | 0 | 0 | 1.25 |
| `SpherePacking.ModularForms.Equivs` | ok | 0 | 0 | 1.44 |
| `SpherePacking.ModularForms.IteratedDerivs` | ok | 0 | 0 | 1.32 |
| `SpherePacking.ModularForms.TSumDerivWithin` | ok | 0 | 0 | 2.29 |
| `SpherePacking.ModularForms.SummableLemmas.Basic` | ok | 0 | 0 | 1.64 |
| `SpherePacking.ModularForms.SummableLemmas.Cotangent` | ok | 0 | 0 | 2.11 |
| `SpherePacking.ModularForms.SummableLemmas.G2` | ok | 1 | 0 | 1.77 |
| `SpherePacking.ModularForms.SummableLemmas.IntPNat` | ok | 0 | 0 | 1.88 |
| `SpherePacking.ModularForms.SummableLemmas.QExpansion` | ok | 14 | 0 | 3.51 |
| `SpherePacking.ModularForms.Cauchylems` | ok | 0 | 0 | 1.86 |
| `SpherePacking.ModularForms.LimUnderLemmas` | ok | 0 | 0 | 1.02 |
| `SpherePacking.ModularForms.TendsToLemmas` | ok | 0 | 0 | 1.02 |
| `SpherePacking.ModularForms.E2.Basic` | ok | 0 | 0 | 2.18 |
| `SpherePacking.ModularForms.SlashActionAuxil` | ok | 0 | 0 | 1.81 |
| `SpherePacking.ModularForms.E2.Transform` | ok | 5 | 0 | 2.20 |
| `SpherePacking.ModularForms.LogDerivLemmas` | ok | 0 | 0 | 1.30 |
| `SpherePacking.ModularForms.MultipliableLemmas` | ok | 0 | 0 | 1.50 |
| `SpherePacking.ModularForms.Eta` | ok | 4 | 0 | 1.89 |
| `SpherePacking.ModularForms.Delta.Basic` | ok | 1 | 0 | 1.68 |
| `SpherePacking.ForMathlib.AtImInfty` | ok | 1 | 0 | 1.17 |
| `SpherePacking.ModularForms.ResToImagAxis` | ok | 3 | 0 | 2.14 |
| `SpherePacking.ModularForms.Delta.ImagAxis` | ok | 3 | 0 | 2.47 |
| `SpherePacking.ModularForms.Eisensteinqexpansions` | ok | 0 | 0 | 2.35 |
| `SpherePacking.ModularForms.QExpansionLemmas.LimitsAtInfinity` | ok | 1 | 0 | 1.35 |
| `SpherePacking.ModularForms.IsCuspForm` | ok | 0 | 0 | 1.37 |
| `SpherePacking.ModularForms.QExpansionLemmas.QExpansionAlgebra` | ok | 1 | 0 | 1.24 |
| `SpherePacking.Tactic.NormNumI` | ok | 0 | 0 | 1.36 |
| `SpherePacking.ModularForms.EisensteinBase` | ok | 7 | 0 | 3.26 |
| `SpherePacking.Dim8.MagicFunction.a.Basic` | ok | 1 | 0 | 1.88 |
| `SpherePacking.ModularForms.CuspFormIsoModforms` | ok | 1 | 0 | 1.60 |
| `SpherePacking.ForMathlib.ComplexI` | ok | 0 | 0 | 0.71 |
| `SpherePacking.ForMathlib.FunctionsBoundedAtInfty` | ok | 0 | 0 | 1.16 |
| `SpherePacking.ForMathlib.SlashActions` | ok | 0 | 0 | 1.10 |
| `SpherePacking.ForMathlib.UpperHalfPlane` | ok | 0 | 0 | 1.06 |
| `SpherePacking.ModularForms.JacobiTheta` | ok | 4 | 0 | 2.96 |
| `SpherePacking.Tactic.FunPropExt` | ok | 0 | 0 | 1.18 |
| `SpherePacking.ModularForms.Lv1Lv2Identities` | ok | 2 | 0 | 1.83 |
| `SpherePacking.ModularForms.Derivative` | ok | 2 | 0 | 4.76 |
| `SpherePacking.ForMathlib.ExpPiIMulMulI` | ok | 0 | 0 | 1.03 |
| `SpherePacking.ModularForms.Eisenstein` | ok | 1 | 0 | 1.97 |
| `SpherePacking.ModularForms.QExpansion` | ok | 0 | 0 | 1.66 |
| `SpherePacking.ForMathlib.BackportLevelOne` | ok | 1 | 0 | 1.28 |
| `SpherePacking.ModularForms.DimGenCongLevels.AuxLemmas` | ok | 1 | 0 | 1.89 |
| `SpherePacking.ModularForms.DimGenCongLevels.Basic` | ok | 5 | 0 | 1.31 |
| `SpherePacking.ModularForms.DimGenCongLevels.FiniteDimensional` | ok | 1 | 0 | 1.42 |
| `SpherePacking.ModularForms.DimGenCongLevels.NormReduction` | ok | 5 | 0 | 1.63 |
| `SpherePacking.ModularForms.DimGenCongLevels.NormTransfer` | ok | 8 | 0 | 1.59 |
| `SpherePacking.ModularForms.DimensionFormulas` | ok | 26 | 0 | 2.60 |
| `SpherePacking.ModularForms.ThetaDerivIdentities` | ok | 0 | 0 | 2.24 |
| `SpherePacking.ModularForms.FG.Basic` | ok | 0 | 0 | 3.70 |
| `SpherePacking.Dim8.MagicFunction.a.Integrability.ComplexIntegrands` | ok | 0 | 0 | 2.21 |
| `SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.BoundingAuxIci` | ok | 0 | 0 | 1.31 |
| `SpherePacking.Integration.InvChangeOfVariables` | ok | 0 | 0 | 1.25 |
| `SpherePacking.ForMathlib.SpecificLimits` | ok | 0 | 0 | 1.12 |
| `SpherePacking.ForMathlib.Tprod` | ok | 0 | 0 | 0.81 |
| `SpherePacking.MagicFunction.PolyFourierCoeffBound` | ok | 1 | 0 | 4.91 |
| `SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.I3` | ok | 0 | 0 | 1.59 |
| `SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.I1` | ok | 0 | 0 | 2.23 |
| `SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.I5` | ok | 0 | 0 | 1.76 |
| `SpherePacking.Dim8.MagicFunction.a.Integrability.RealIntegrands` | ok | 0 | 0 | 1.63 |
| `SpherePacking.ForMathlib.DerivHelpers` | ok | 0 | 0 | 1.18 |
| `SpherePacking.ForMathlib.BoundsOnIcc` | ok | 0 | 0 | 1.09 |
| `SpherePacking.Integration.UpperHalfPlaneComp` | ok | 0 | 0 | 1.19 |
| `SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.BoundingAux` | ok | 1 | 0 | 1.70 |
| `SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.PowExpBounds` | ok | 0 | 0 | 1.17 |
| `SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.I2` | ok | 0 | 0 | 2.04 |
| `SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.I4` | ok | 0 | 0 | 1.96 |
| `SpherePacking.ForMathlib.IntegrablePowMulExp` | ok | 0 | 0 | 1.26 |
| `SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.I6` | ok | 0 | 0 | 2.32 |
| `SpherePacking.ForMathlib.BackportCancelDenoms` | ok | 0 | 0 | 0.47 |
| `SpherePacking.Dim8.MagicFunction.a.Schwartz.DecayI1` | ok | 0 | 0 | 2.82 |
| `SpherePacking.ForMathlib.IteratedDeriv` | ok | 5 | 0 | 1.50 |
| `SpherePacking.Integration.DifferentiationUnderIntegral` | ok | 2 | 0 | 1.71 |
| `SpherePacking.MagicFunction.IntegralParametrisationsContinuity` | ok | 0 | 0 | 1.12 |
| `SpherePacking.Dim8.MagicFunction.a.Schwartz.SmoothI1` | ok | 0 | 0 | 1.89 |
| `SpherePacking.Dim8.MagicFunction.a.Schwartz.SmoothI2` | ok | 0 | 0 | 1.71 |
| `SpherePacking.Dim8.MagicFunction.a.Schwartz.SmoothI4` | ok | 0 | 0 | 1.70 |
| `SpherePacking.ForMathlib.ContDiffOnByDeriv` | ok | 0 | 0 | 1.03 |
| `SpherePacking.ForMathlib.RadialSchwartz.Cutoff` | ok | 0 | 0 | 1.26 |
| `SpherePacking.Integration.SmoothIntegralIciOne` | ok | 0 | 0 | 2.37 |
| `SpherePacking.Dim8.MagicFunction.a.Schwartz.SmoothI6` | ok | 0 | 0 | 2.23 |
| `SpherePacking.ForMathlib.RadialSchwartz.Multidimensional` | ok | 0 | 0 | 1.35 |
| `SpherePacking.ForMathlib.RadialSchwartz.OneSided` | ok | 0 | 0 | 1.48 |
| `SpherePacking.Dim8.MagicFunction.a.Schwartz.Basic` | ok | 2 | 0 | 3.44 |
| `SpherePacking.ForMathlib.ExpNormSqDiv` | ok | 0 | 0 | 1.07 |
| `SpherePacking.ModularForms.PhiTransform` | ok | 0 | 0 | 1.63 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI5Kernel` | ok | 0 | 0 | 1.94 |
| `SpherePacking.ForMathlib.GaussianRexpIntegrable` | ok | 0 | 0 | 1.30 |
| `SpherePacking.ForMathlib.IntegralProd` | ok | 0 | 0 | 1.15 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI5Integrability` | ok | 2 | 0 | 3.75 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI5Main` | ok | 0 | 0 | 2.62 |
| `SpherePacking.ForMathlib.SigmaBounds` | ok | 0 | 0 | 0.75 |
| `SpherePacking.ForMathlib.SigmaSummability` | ok | 0 | 0 | 1.20 |
| `SpherePacking.ModularForms.PhiTransformLemmas` | ok | 0 | 0 | 1.48 |
| `SpherePacking.Dim8.MagicFunction.a.SpecialValues` | ok | 1 | 0 | 3.17 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12Prelude` | ok | 0 | 0 | 1.96 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12WedgeDomain` | ok | 0 | 0 | 2.55 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12ContourAux` | ok | 0 | 0 | 1.43 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12ContourMain` | ok | 0 | 0 | 1.41 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12Fourier` | ok | 0 | 0 | 1.98 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12FourierAux` | ok | 0 | 0 | 2.17 |
| `SpherePacking.ForMathlib.FourierPhase` | ok | 0 | 0 | 1.40 |
| `SpherePacking.Integration.EndpointIntegrability` | ok | 0 | 0 | 1.40 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12FourierIntegrableI1` | ok | 0 | 0 | 2.05 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12FourierIntegrableI2` | ok | 0 | 0 | 2.02 |
| `SpherePacking.Integration.FubiniIoc01` | ok | 0 | 0 | 1.26 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12FourierMain` | ok | 0 | 0 | 1.87 |
| `SpherePacking.Dim8.MagicFunction.a.Eigenfunction.FourierPermutations` | ok | 0 | 0 | 2.14 |
| `SpherePacking.Dim8.MagicFunction.b.Psi` | ok | 2 | 0 | 1.92 |
| `SpherePacking.Dim8.MagicFunction.b.Basic` | ok | 1 | 0 | 1.57 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12Defs` | ok | 0 | 0 | 1.51 |
| `SpherePacking.Dim8.MagicFunction.b.PsiBounds` | ok | 0 | 0 | 1.70 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.BoundsAux` | ok | 0 | 0 | 1.33 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.PsiExpBounds.Basic` | ok | 0 | 0 | 1.86 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.PsiExpBounds.PsiSDecay` | ok | 1 | 0 | 2.61 |
| `SpherePacking.ForMathlib.ExpBounds` | ok | 0 | 0 | 1.78 |
| `SpherePacking.Integration.J6Integrable` | ok | 0 | 0 | 1.62 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.SmoothJ6.Bounds` | ok | 0 | 0 | 2.02 |
| `SpherePacking.MagicFunction.PsiTPrimeZ1` | ok | 0 | 0 | 1.25 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.SmoothJ1` | ok | 0 | 0 | 1.90 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12CurveIntegrals` | ok | 0 | 0 | 1.51 |
| `SpherePacking.MagicFunction.PsiTPrimeZ1Integrability` | ok | 0 | 0 | 1.79 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12FourierJ1Kernel` | ok | 0 | 0 | 4.17 |
| `SpherePacking.Integration.SmoothIntegralCommon` | ok | 0 | 0 | 1.73 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.SmoothJ24Common` | ok | 0 | 0 | 1.52 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.SmoothJ2` | ok | 0 | 0 | 1.53 |
| `SpherePacking.Dim8.MagicFunction.b.PsiParamRelations` | ok | 0 | 0 | 1.56 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.SmoothJ5` | ok | 2 | 0 | 2.05 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.SmoothJ3` | ok | 0 | 0 | 1.65 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.SmoothJ4` | ok | 0 | 0 | 1.52 |
| `SpherePacking.Dim8.MagicFunction.b.Schwartz.Basic` | ok | 0 | 0 | 1.85 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.Prelude` | ok | 0 | 0 | 2.02 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12FourierJ1` | ok | 0 | 0 | 3.63 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12FourierJ2` | ok | 0 | 0 | 3.73 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12Regularity` | ok | 1 | 0 | 1.65 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12DiffContOnCl` | ok | 0 | 0 | 1.55 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12ContourDeformation` | ok | 0 | 0 | 1.49 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.GaussianFourier` | ok | 0 | 0 | 1.59 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ5Integrability` | ok | 3 | 0 | 2.16 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ5` | ok | 0 | 0 | 2.66 |
| `SpherePacking.Dim8.MagicFunction.b.Eigenfunction.FourierPermutations` | ok | 0 | 0 | 1.98 |
| `SpherePacking.ForMathlib.CauchyGoursat.OpenRectangular` | ok | 2 | 0 | 2.04 |
| `SpherePacking.ForMathlib.IntervalIntegral` | ok | 0 | 0 | 1.37 |
| `SpherePacking.Dim8.MagicFunction.b.SpecialValues` | ok | 0 | 0 | 2.36 |
| `SpherePacking.Dim8.MagicFunction.g.Basic` | ok | 0 | 0 | 1.67 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.Common` | ok | 0 | 0 | 1.95 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.APrimeExtension` | ok | 0 | 0 | 3.21 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.Defs` | ok | 0 | 0 | 1.64 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Core` | ok | 0 | 0 | 1.44 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.DeltaBounds` | ok | 0 | 0 | 1.60 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Cancellation.ImagAxis` | ok | 1 | 0 | 3.92 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Cancellation.LargeImagApprox` | ok | 0 | 0 | 2.86 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Cancellation.Integrability` | ok | 0 | 0 | 5.03 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Parametric` | ok | 0 | 0 | 2.94 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.ContinuationCommon` | ok | 0 | 0 | 1.37 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralReductions` | ok | 0 | 0 | 1.51 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralReps.ACDomain` | ok | 0 | 0 | 1.30 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Continuation` | ok | 0 | 0 | 1.57 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralPieces` | ok | 0 | 0 | 1.64 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceLemmas` | ok | 0 | 0 | 1.46 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceA.Basic` | ok | 0 | 0 | 3.11 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceA.FiniteDifference` | ok | 0 | 0 | 1.81 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceA.StripBounds` | ok | 0 | 0 | 2.90 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceA.TailDeformation` | ok | 1 | 0 | 2.42 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceA.LaplaceRepresentation` | ok | 0 | 0 | 1.64 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.IntegralLemmas` | ok | 0 | 0 | 1.64 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Representation` | ok | 0 | 0 | 3.75 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.B.BPrimeExtension` | ok | 4 | 0 | 7.49 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.B.ThetaAxis.QExpansion` | ok | 0 | 0 | 3.50 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.B.ThetaAxis.HExpansions` | ok | 0 | 0 | 5.72 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.B.ThetaAxis.InvH2Sq` | ok | 0 | 0 | 4.18 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.B.PsiICancellation` | ok | 0 | 0 | 5.04 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.B.Cancellation` | ok | 0 | 0 | 2.18 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.B.Parametric` | ok | 0 | 0 | 2.19 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.B.Continuation` | ok | 0 | 0 | 1.53 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceB.Basic` | ok | 1 | 0 | 2.54 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceB.ContourIdentities` | ok | 0 | 0 | 1.61 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceB.LaplaceRepresentation` | ok | 0 | 0 | 4.35 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.B.AnotherIntegral` | ok | 0 | 0 | 1.97 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.ImagAxisReal` | ok | 0 | 0 | 1.83 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.IneqCommon` | ok | 0 | 0 | 1.87 |
| `SpherePacking.ModularForms.FG.AsymptoticsTools` | ok | 0 | 0 | 1.59 |
| `SpherePacking.ModularForms.FG.Positivity` | ok | 0 | 0 | 5.14 |
| `SpherePacking.ModularForms.FG.L10OverAsymptotics` | ok | 1 | 0 | 3.72 |
| `SpherePacking.ModularForms.FG.Inequalities` | ok | 0 | 0 | 3.07 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.IneqA` | ok | 0 | 0 | 1.53 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.IneqB` | ok | 0 | 0 | 1.52 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralA` | ok | 5 | 0 | 2.13 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralB` | ok | 4 | 0 | 3.64 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.PureImaginary` | ok | 0 | 0 | 2.12 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.RealValued` | ok | 8 | 0 | 1.66 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.SignConditions` | ok | 0 | 0 | 1.72 |
| `SpherePacking.Dim8.ScaledMagic` | ok | 0 | 0 | 1.92 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.ScaledMagic` | ok | 0 | 0 | 1.78 |
| `SpherePacking.Dim8.MagicFunction.g.CohnElkies.TheoremG1` | ok | 0 | 0 | 1.43 |
| `SpherePacking.Dim8.UpperBound` | ok | 0 | 0 | 1.69 |
| `SpherePacking.Dim8.MainTheorem` | ok | 0 | 0 | 1.21 |

## What remains

Nothing in the Dim8 closure. Not done: everything outside the closure (all of `Dim24/` and the rest of the 829-file tree, not copied).
Cosmetic leftovers: ~60 `simpa ... using!` sites and 16 `convert!` sites (listed by `scripts/audit_using.py`) could be restored to plain
`simpa`/`convert` with local repairs; the `set_option maxHeartbeats 1000000` I added before `exists_sub_partialSum_bound` in
`A/Cancellation/ImagAxis.lean` is probably unnecessary.

## Reproduce

`python3 work_spl_mi/drive2.py order_closure.txt` (repo root) compiles every non-ok module in dependency order, applying the
automatic `using!` repair; `python3 work_spl_mi/mklog.py` regenerates the table.

## 2026-11-17: one module did not compile

`SpherePacking.ModularForms.SlashActionAuxil` failed at the pin (7 errors) when rebuilt for
`intake/raw/thesis_final_2026-11-17/` (`RHClose.EisensteinFricke` needs `E2.Transform`, which imports it): the renaming pass's
`open ModularForm hiding E₄ E₆` (line 83) names `ModularForm.E₄`, which this file does not import, so the `open` failed and
`slash_action_eq'_iff`, `SL_slash_apply` were unknown. Changed to `open ModularForm`; with it the 15 modules of the `E2.Transform`
closure compile. The other port modules were not rebuilt.
