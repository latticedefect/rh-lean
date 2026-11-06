# Sphere-Packing-Lean port to Lean v4.33.1 / Mathlib 0df444a -- port log

Upstream: `thefundamentaltheor3m/Sphere-Packing-Lean` @ `77cf0a0c104f2e31501eab04d88bbc068d61c169`
(Lean v4.35.0-rc4, Mathlib v4.35.0-rc4). See `SOURCE.md`. Licence Apache-2.0.
Run: 2026-11-02, plain `lean`, one module at a time, oleans in the untracked `work_spl/build/`
(never `lake build`). Scripts used are copied to `scripts/` (`compile.sh`, `drive.py`).

Compile command per module `M` (repo root; `LEAN=$(lake env which lean)`, `BASE=$(lake env printenv LEAN_PATH)`):

    env LEAN_PATH="work_spl/build:$BASE" $LEAN -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -Dpp.unicode.fun=true -Dweak.linter.flexible=false -R <port> -o work_spl/build/<M>.olean \
      -i work_spl/build/<M>.ilean <port>/<M>.lean

(The upstream `lakefile.toml` leanOptions minus `weak.linter.mathlibStandardSet`, which only adds style linters.)
The `module` / `public import` / `@[expose] public section` system is supported by Lean 4.33.1 and by this
Mathlib (it is itself written in it), so it was kept unchanged throughout.

## Result

**84 modules (78 upstream + 6 new backport modules): 84 compile, 0 errors, 60 warnings.**
Of the 60 warnings, 58 are `declaration uses sorry` (20 modules) and 2 are unrelated linter warnings. Every
`sorry` is **upstream's own**; none was introduced by the port (see "Upstream sorries").

## Per-module status (final full from-scratch run, dependency order)

| module | exit | errors | warnings | decls using `sorry` | seconds |
|---|---|---|---|---|---|
| `SpherePacking.ForMathlib.VolumeOfBalls` | 0 | 0 | 0 | 0 | 1.23 |
| `SpherePacking.Basic.SpherePacking` | 0 | 0 | 0 | 0 | 2.24 |
| `SpherePacking.ForMathlib.ENNReal` | 0 | 0 | 0 | 0 | 1.05 |
| `SpherePacking.ForMathlib.ENat` | 0 | 0 | 0 | 0 | 0.89 |
| `SpherePacking.ForMathlib.Encard` | 0 | 0 | 0 | 0 | 1.05 |
| `SpherePacking.ForMathlib.ZLattice` | 0 | 0 | 0 | 0 | 1.22 |
| `SpherePacking.Basic.PeriodicPacking` | 0 | 0 | 1 | 1 | 4.47 |
| `SpherePacking.Basic.E8` | 0 | 0 | 0 | 0 | 3.60 |
| `SpherePacking.ForMathlib.InvPowSummability` | 0 | 0 | 1 | 1 | 1.56 |
| `SpherePacking.CohnElkies.Prereqs` | 0 | 0 | 3 | 3 | 3.18 |
| `SpherePacking.CohnElkies.LPBound` | 0 | 0 | 1 | 1 | 9.79 |
| `SpherePacking.ForMathlib.AtImInfty` | 0 | 0 | 0 | 0 | 2.49 |
| `SpherePacking.ForMathlib.CauchyGoursat.OpenRectangular` | 0 | 0 | 1 | 1 | 3.43 |
| `SpherePacking.ForMathlib.Cusps` | 0 | 0 | 0 | 0 | 2.76 |
| `SpherePacking.ForMathlib.Finsupp` | 0 | 0 | 0 | 0 | 1.76 |
| `SpherePacking.ForMathlib.Fourier` | 0 | 0 | 0 | 0 | 2.51 |
| `SpherePacking.ForMathlib.FunctionsBoundedAtInfty` | 0 | 0 | 0 | 0 | 2.38 |
| `SpherePacking.ModularForms.SlashActionAuxil` | 0 | 0 | 0 | 0 | 4.60 |
| `SpherePacking.ModularForms.E2` | 0 | 0 | 0 | 0 | 4.30 |
| `SpherePacking.ForMathlib.QSeriesBounds` | 0 | 0 | 0 | 0 | 2.74 |
| `SpherePacking.ForMathlib.QExpansionBounds` | 0 | 0 | 0 | 0 | 3.93 |
| `SpherePacking.ModularForms.ResToImagAxis` | 0 | 0 | 0 | 0 | 4.60 |
| `SpherePacking.ModularForms.exp_lems` | 0 | 0 | 0 | 0 | 3.05 |
| `SpherePacking.Tactic.NormNumI` | 0 | 0 | 0 | 0 | 2.55 |
| `SpherePacking.ModularForms.Delta` | 0 | 0 | 0 | 0 | 3.61 |
| `SpherePacking.ModularForms.tsumderivWithin` | 0 | 0 | 0 | 0 | 3.12 |
| `SpherePacking.ModularForms.Eisenstein` | 0 | 0 | 0 | 0 | 5.27 |
| `SpherePacking.ForMathlib.MDifferentiableFunProp` | 0 | 0 | 0 | 0 | 3.18 |
| `SpherePacking.ForMathlib.BackportRadialFunction` | 0 | 0 | 0 | 0 | 3.02 |
| `SpherePacking.ForMathlib.RadialSchwartz.Basic` | 0 | 0 | 0 | 0 | 6.43 |
| `SpherePacking.ForMathlib.RadialSchwartz.SchwartzMap` | 0 | 0 | 0 | 0 | 2.91 |
| `SpherePacking.ForMathlib.RadialSchwartz.Multidimensional` | 0 | 0 | 0 | 0 | 3.93 |
| `SpherePacking.ForMathlib.SlashActions` | 0 | 0 | 0 | 0 | 3.18 |
| `SpherePacking.ForMathlib.SpecificLimits` | 0 | 0 | 0 | 0 | 2.61 |
| `SpherePacking.ForMathlib.UpperHalfPlane` | 0 | 0 | 0 | 0 | 2.07 |
| `SpherePacking.ForMathlib.Vec` | 0 | 0 | 0 | 0 | 1.48 |
| `SpherePacking.ForMathlib.tprod` | 0 | 0 | 0 | 0 | 1.86 |
| `SpherePacking.MagicFunction.IntegralParametrisations` | 0 | 0 | 0 | 0 | 11.02 |
| `SpherePacking.ModularForms.IsCuspForm` | 0 | 0 | 0 | 0 | 3.62 |
| `SpherePacking.ModularForms.DimensionFormulas` | 0 | 0 | 1 | 1 | 3.50 |
| `SpherePacking.ForMathlib.BackportE2` | 0 | 0 | 0 | 0 | 4.19 |
| `SpherePacking.ForMathlib.BackportDerivative` | 0 | 0 | 0 | 0 | 4.15 |
| `SpherePacking.ForMathlib.BackportLogic` | 0 | 0 | 0 | 0 | 0.35 |
| `SpherePacking.ModularForms.Derivative` | 0 | 0 | 0 | 0 | 4.79 |
| `SpherePacking.ModularForms.EisensteinAsymptotics` | 0 | 0 | 0 | 0 | 3.25 |
| `SpherePacking.Tactic.TendstoContAttr` | 0 | 0 | 0 | 0 | 0.52 |
| `SpherePacking.Tactic.TendstoCont` | 0 | 0 | 0 | 0 | 1.75 |
| `SpherePacking.ModularForms.BackportRamanujan` | 0 | 0 | 0 | 0 | 2.09 |
| `SpherePacking.ForMathlib.BackportComplex` | 0 | 0 | 0 | 0 | 1.24 |
| `SpherePacking.ModularForms.JacobiTheta.Defs` | 0 | 0 | 0 | 0 | 1.60 |
| `SpherePacking.ModularForms.JacobiTheta.Basic` | 0 | 0 | 0 | 0 | 2.34 |
| `SpherePacking.ModularForms.JacobiTheta.MDifferentiable` | 0 | 0 | 0 | 0 | 1.64 |
| `SpherePacking.ModularForms.JacobiTheta.JacobiIdentity` | 0 | 0 | 0 | 0 | 1.92 |
| `SpherePacking.ModularForms.JacobiTheta.Derivative` | 0 | 0 | 0 | 0 | 2.15 |
| `SpherePacking.ModularForms.QExpansion` | 0 | 0 | 0 | 0 | 1.44 |
| `SpherePacking.ModularForms.FG` | 0 | 0 | 0 | 0 | 2.52 |
| `SpherePacking.MagicFunction.a.Phi` | 0 | 0 | 0 | 0 | 1.29 |
| `SpherePacking.MagicFunction.PolyFourierCoeffBound` | 0 | 0 | 1 | 1 | 2.54 |
| `SpherePacking.MagicFunction.a.Basic` | 0 | 0 | 1 | 0 | 1.84 |
| `SpherePacking.MagicFunction.a.Schwartz` | 0 | 0 | 11 | 11 | 1.55 |
| `SpherePacking.MagicFunction.a.Eigenfunction` | 0 | 0 | 2 | 2 | 1.89 |
| `SpherePacking.MagicFunction.a.IntegralEstimates.I1` | 0 | 0 | 0 | 0 | 1.48 |
| `SpherePacking.MagicFunction.a.Integrability.ComplexIntegrands` | 0 | 0 | 0 | 0 | 1.56 |
| `SpherePacking.MagicFunction.a.Integrability.CuspPath` | 0 | 0 | 0 | 0 | 1.31 |
| `SpherePacking.MagicFunction.a.Integrability.RealIntegrands` | 0 | 0 | 0 | 0 | 1.38 |
| `SpherePacking.MagicFunction.a.IntegralEstimates.I2` | 0 | 0 | 2 | 2 | 1.59 |
| `SpherePacking.MagicFunction.a.IntegralEstimates.I3` | 0 | 0 | 0 | 0 | 1.65 |
| `SpherePacking.MagicFunction.a.IntegralEstimates.I4` | 0 | 0 | 2 | 2 | 1.47 |
| `SpherePacking.MagicFunction.a.IntegralEstimates.I5` | 0 | 0 | 0 | 0 | 1.56 |
| `SpherePacking.MagicFunction.a.IntegralEstimates.I6` | 0 | 0 | 2 | 2 | 1.60 |
| `SpherePacking.MagicFunction.a.Integrability.Integrability` | 0 | 0 | 6 | 6 | 1.30 |
| `SpherePacking.MagicFunction.a.Integrability.RealDecay` | 0 | 0 | 0 | 0 | 1.27 |
| `SpherePacking.MagicFunction.a.SpecialValues` | 0 | 0 | 1 | 1 | 1.41 |
| `SpherePacking.MagicFunction.b.Psi` | 0 | 0 | 0 | 0 | 1.43 |
| `SpherePacking.MagicFunction.b.Basic` | 0 | 0 | 1 | 0 | 1.40 |
| `SpherePacking.MagicFunction.b.Schwartz` | 0 | 0 | 12 | 12 | 1.52 |
| `SpherePacking.MagicFunction.b.Eigenfunction` | 0 | 0 | 2 | 2 | 2.25 |
| `SpherePacking.MagicFunction.b.SpecialValues` | 0 | 0 | 1 | 1 | 1.28 |
| `SpherePacking.MagicFunction.g.Basic` | 0 | 0 | 6 | 6 | 1.49 |
| `SpherePacking.MainTheorem` | 0 | 0 | 1 | 1 | 1.12 |
| `SpherePacking.ModularForms.PhiTransform` | 0 | 0 | 0 | 0 | 1.50 |
| `SpherePacking.Tactic.Test.NormNumI` | 0 | 0 | 1 | 1 | 1.16 |
| `SpherePacking.Tactic.Test.TendstoCont` | 0 | 0 | 0 | 0 | 1.51 |
| `SpherePacking` | 0 | 0 | 0 | 0 | 1.23 |

## Files changed relative to upstream (everything else is byte-identical)

No mathematical statement was changed. `diff -r upstream/SpherePacking port/SpherePacking`:

| file | change |
|---|---|
| `Basic/PeriodicPacking.lean` | `pairwise_aedisjoint_of_aedisjoint_forall_ne_zero` is `Measure.pairwise_...` at this pin (namespace); in `aux_bhavik` the two trailing `positivity` bullets became `all_goals positivity` (an extra side goal `k'+1 ≠ 0` is produced by `one_sub_div` here). |
| `CohnElkies/LPBound.lean` | import `Mathlib.Basic.IsEmpty.Basic` (not a file in this Mathlib) -> `Mathlib.Logic.IsEmpty.Basic`. |
| `MagicFunction/IntegralParametrisations.lean`, `Tactic/NormNumI.lean` | import `Mathlib.Basic.Complex.Basic` (absent) -> `Mathlib.Data.Complex.Basic`. |
| `ForMathlib/tprod.lean` | `Finset.prod_le_prod₀` -> `Finset.prod_le_prod` (the `₀` name does not exist here; same statement). |
| `ForMathlib/RadialSchwartz/Basic.lean`, `.../Multidimensional.lean` | import the local `BackportRadialFunction` instead of `Mathlib.Analysis.Normed.Group.RadialFunction`; in `Multidimensional.lean` the `@[fun_prop]` attribute on `isRadial_schwartzMap_multidimensional_of_schwartzMap_real` was dropped and its proof written directly (statement identical). |
| `ModularForms/Derivative.lean` | adds imports `BackportDerivative`, `BackportLogic`. |
| `ModularForms/DimensionFormulas.lean` | import `Mathlib.Algebra.Order.Star.Rat` (absent) -> `Mathlib.Data.Rat.Star`. |
| `ModularForms/E2.lean` | `E₂_periodic`: `EisensteinSeries.E2_T_smul` is absent; proof now derived from `EisensteinSeries.E2_slash_action` (statement identical). |
| `ModularForms/EisensteinAsymptotics.lean` | adds import `BackportE2`. |
| `ModularForms/FG.lean` | drops `Mathlib.NumberTheory.ModularForms.RamanujanFormula` (absent), imports `BackportRamanujan`; three lines pass the now-explicit `F G` arguments to `serreDerivative_sub` / `serreDerivative_mul` (`_ _`). |
| `ModularForms/JacobiTheta/Basic.lean`, `ModularForms/QExpansion.lean` | add import `BackportComplex`. |

## Backports (new files, `port/SpherePacking/...`; all `sorry`-free, axioms `propext, Classical.choice, Quot.sound`)

All written locally; no Mathlib source was fetched.

* `ForMathlib/BackportRadialFunction.lean` -- `Function.IsRadial`, `isRadial_def`, `IsRadial.even`,
  `isRadial_iff_comp_linearIsometryEquiv` (the part of Mathlib's `Analysis/Normed/Group/RadialFunction.lean`
  that the project uses; via `Submodule.reflection_sub`). Definition: `∀ ⦃x y⦄, ‖x‖ = ‖y‖ → f x = f y`.
* `ForMathlib/BackportLogic.lean` -- `dite_eq_left` (= `dif_pos` in lemma form).
* `ForMathlib/BackportComplex.lean` -- `Complex.norm_exp_mul_I : ‖exp (x * I)‖ = Real.exp (-x.im)`.
* `ForMathlib/BackportDerivative.lean` -- `Derivative.isZeroAtImInfty_normalizedDerivOfComplex`
  (holomorphic and bounded at `i∞` implies `D F → 0`; Cauchy estimate on the disc of radius `Im z / 2`).
* `ForMathlib/BackportE2.lean` -- `EisensteinSeries.E2_periodic`, `EisensteinSeries.tendsto_E2_atImInfty`
  (dominated convergence on `E₂ = 1 - 24 ∑ σ₁(n) qⁿ`), plus `E2_vadd_one`.
* `ModularForms/BackportRamanujan.lean` -- Ramanujan's identities `Derivative.normalizedDerivOfComplex_E₂ / _E₄ / _E₆`
  (stated, as in Mathlib's `RamanujanFormula`, for `⇑ModularForm.E₄` etc. with `(c : ℂ) • _`), proved via
  `serreDerivative 1 E₂`, `serreDerivative 4 E₄`, `serreDerivative 6 E₆` being level-one modular forms of weight
  4, 6, 8 (dimension one: `weight_{four,six,eight}_one_dimensional` from Mathlib's `levelOne_weight_*_rank_one`
  and `rank_eq_one_add_rank_cuspForm`), with scalars read off at `i∞`. Also contains `D_D2`, the slash invariance
  of `∂₁ E₂` (the non-modular case), `serreDerivativeModularForm`, `modularFormOfInvariant`. Modelled on upstream's own
  earlier `RamanujanIdentities.lean` / `SerreDerivativeSlash.lean` (commit `42bf3dbec3`, read in full; kept under
  `upstream_prev42bf3dbec3/` for provenance only).

## Upstream sorries (kept; nothing here is "done" because of the port)

The upstream project is a work in progress. `SpherePacking.MainTheorem : SpherePackingConstant 8 = E8Packing.density`
is itself `:= sorry` in `MainTheorem.lean`. 58 declarations use `sorry`, in 20 modules (counts in the table):
`MainTheorem`; `Basic/PeriodicPacking` (`periodic_constant_eq_constant`); `CohnElkies/Prereqs` (3),
`CohnElkies/LPBound` (the Cohn-Elkies bound `LinearProgrammingBound`, via 4 internal `sorry`s);
`ForMathlib/InvPowSummability`, `ForMathlib/CauchyGoursat/OpenRectangular`; `ModularForms/DimensionFormulas`
(`dim_gen_cong_levels`); `MagicFunction/PolyFourierCoeffBound` (2 in `calc_aux`);
`MagicFunction/a/Schwartz` (11) and `b/Schwartz` (12) -- the Schwartz-space membership of the magic functions `a`, `b`;
`a/IntegralEstimates/I2,I4,I6` (2 each); `a/Integrability/Integrability` (6); `a/Eigenfunction` and `b/Eigenfunction`
(the Fourier permutation lemmas, hence `eig_a`, `eig_b`); `a/SpecialValues` (`a_zero`), `b/SpecialValues` (`b_zero`);
`g/Basic` (the sign conditions `g_nonpos`, `g_Fourier_nonneg` and 4 more); `Tactic/Test/NormNumI` (1, a test).

Sorry-free upstream pieces that this port verifies at our pin: the whole modular-form side (Eisenstein, Delta,
Jacobi theta, `F`, `G`, `FG` inequalities, `E₂`, Ramanujan identities via the backport), `E8` lattice and
`E8Packing_density`, and the general periodic-packing / density machinery up to the sorries listed.

## Constructs that the repository's own "Never" list forbids but upstream contains

Not removed (they are upstream's, and the first two are tactic metaprogramming, not part of any theorem's axiom set):
`meta partial def` in `Tactic/TendstoCont.lean` (`findAtomsAux`, `abstractBody`) and `Tactic/NormNumI.lean` (`parse`);
`private axiom opaqueF`, `opaqueF_tendsto` in `Tactic/Test/TendstoCont.lean` (a test file, used only inside that file).
No `native_decide`, `unsafe`, `extern`, `implemented_by`, `#eval` or `debug.skipKernelTC` occurs. If Tom wants these gone
(drop `Tactic/Test/*`, or rewrite the tactics without `partial`), that is a separate decision.

## `#print axioms` (file `check/AxiomCheck.lean`, output `check/AxiomCheck.out`; not part of the port)

```
'SpherePacking.MainTheorem' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'E8Packing_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinearProgrammingBound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'LinearProgrammingBound'' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'periodic_constant_eq_constant' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'MagicFunction.FourierEigenfunctions.a' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'MagicFunction.FourierEigenfunctions.b' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'MagicFunction.a.Fourier.eig_a' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'MagicFunction.b.Fourier.eig_b' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'MagicFunction.a.SpecialValues.a_zero' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'MagicFunction.b.SpecialValues.b_zero' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'g' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'g_zero' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'g_zero_eq_fourier_g_zero' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'g_nonpos' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'g_Fourier_nonneg' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Derivative.normalizedDerivOfComplex_E₂' depends on axioms: [propext, Classical.choice, Quot.sound]
'Derivative.normalizedDerivOfComplex_E₄' depends on axioms: [propext, Classical.choice, Quot.sound]
'Derivative.normalizedDerivOfComplex_E₆' depends on axioms: [propext, Classical.choice, Quot.sound]
'Derivative.isZeroAtImInfty_normalizedDerivOfComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
'EisensteinSeries.tendsto_E2_atImInfty' depends on axioms: [propext, Classical.choice, Quot.sound]
'EisensteinSeries.E2_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Function.isRadial_iff_comp_linearIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Headline reading: `E8Packing_density` and the ported modular-form/Ramanujan backports are sorry-free; `MainTheorem`, `LinearProgrammingBound`, `a`, `b`, `eig_a`, `eig_b`, `a_zero`, `b_zero`, `g_*` all depend on `sorryAx` through upstream sorries, so none of them is established.
