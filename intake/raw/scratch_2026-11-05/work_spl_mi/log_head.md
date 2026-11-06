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

**RESULT_LINE**

The dimension-8 main theorem `SpherePacking.Dim8.MainTheorem` is therefore **not yet reached**: see "What remains".
What does compile and is axiom-clean (`check/AxiomCheck.out`): the Cohn-Elkies linear-programming bound
(`LinearProgrammingBound`, `LinearProgrammingBound'`) and `E8Packing_density` (the E8 density, `ENNReal.ofReal π ^ 4 / 384`),
all on exactly `propext, Classical.choice, Quot.sound`.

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

## Axioms

See `check/AxiomCheck.lean` / `check/AxiomCheck.out`. Compiled so far: `LinearProgrammingBound`, `LinearProgrammingBound'`,
`E8Packing_density`: `[propext, Classical.choice, Quot.sound]`. The Dim8 main theorem, the eigen relations, sign conditions and
`f(0)=f̂(0)=1` are not yet compiled (their modules are blocked, below).

## Per-module status (dependency order)

| module | status | warnings | decls using `sorry` | seconds |
|---|---|---|---|---|
