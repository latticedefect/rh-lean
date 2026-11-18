/-
intake/raw/thesis_final_2026-11-17/axioms.lean — the axioms of every theorem, and every `axiom`, of the modules of this
folder that compile at the pin (built one at a time by test.sh into .lake/intake_build_thesisfinal/). Run from the
repository root after those builds:
  lake env sh -c 'LEAN_PATH=$LEAN_PATH:$PWD/.lake/intake_build_thesisfinal lean intake/raw/thesis_final_2026-11-17/axioms.lean'
One line per declaration: module, name, `theorem` or `axiom`, and for a theorem the axioms it depends on.
Not imported (they do not compile here): YMClosure.BrandtAsAutomorphicForm (FLT), YMClosure.ContinuumBridge (OSforGFF).
-/
import YMClosure
import YMClosure.KreinMassGap
import YMClosure.VacuumStability
import YMClosure.BrandtGJBridge
import YMClosure.NissimDeligneComposition
import YMClosure.RicciFlowSurgery
import YMClosure.RicciFlowConvergence
import YMClosure.YangMillsMeasure
import YMClosure.YangMillsExistence
import YMClosure.LeeYangNSpinFull
import Framework.Substrate.SpinlessBootstrap
import Framework.Substrate.HagedornGibbsBias
import RHClose.EisensteinFricke
import SheetSwapIcosian
open Lean Meta

/-- A lemma Lean writes by itself for a definition or a structure (as in scripts/whole_axioms.lean). -/
def selfWritten (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s =>
    s == "eq_def" || s == "eq_unfold" || s == "congr_simp" || s == "injEq" || s == "sizeOf_spec"
      || (s == "inj" && env.contains (.str p "injEq"))
      || (s.startsWith "eq_" && s.length > 3 && (s.toList.drop 3).all Char.isDigit)
  | _ => false

run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let pre : List Name := [`YMClosure, `Framework.Substrate, `RHClose.EisensteinFricke, `SheetSwapIcosian]
  let mut rows : Array String := #[]
  for (c, ci) in env.constants.toList do
    if c.isInternal then continue
    let some i := env.getModuleIdxFor? c | continue
    let some m := mods[i.toNat]? | continue
    unless pre.any (·.isPrefixOf m) do continue
    match ci with
    | .thmInfo _ =>
      if selfWritten env c then continue
      let ax ← collectAxioms c
      rows := rows.push s!"{m}\t{c}\ttheorem\t{ax.toList}"
    | .axiomInfo _ => rows := rows.push s!"{m}\t{c}\taxiom\t-"
    | _ => pure ()
  let sorted := rows.qsort (fun a b => a < b)
  logInfo (String.intercalate "\n" sorted.toList)
