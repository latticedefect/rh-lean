import MomentOperator
import GoldenTree
import PrimeTrees
import GoldenArithmetic
import WalkEntropy
import LatticeClasses
import Ramanujan167a
import Ramanujan167b
import TwoPlaces
import ClassField
import PolyakovClasses
import LinkHolonomy
import Level23
import Flip167
import Level167Curves
import HalfBlock
import E8Block
import HolonomyTrace
import WindingCopies
import HankelGap

/-! The axioms of every theorem declared in the twenty files of this folder, at the pin (the method of
`scripts/whole_axioms.lean`, restricted to these modules). Compile the twenty modules with `test.sh` first, then
`sh intake/raw/plans_2026-11-17/ym_gap_newer/test.sh AxiomsCheck` (output in `AxiomsCheck.out`). It fails if any
theorem depends on anything but `propext`, `Classical.choice` and `Quot.sound` (so also on `sorryAx`). -/

open Lean Meta

/-- A lemma Lean writes by itself for a definition or a structure (as in `scripts/whole_axioms.lean`). -/
def selfWritten (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s =>
    s == "eq_def" || s == "eq_unfold" || s == "congr_simp" || s == "injEq" || s == "sizeOf_spec"
      || (s == "inj" && env.contains (.str p "injEq"))
      || (s.startsWith "eq_" && s.length > 3 && (s.toList.drop 3).all Char.isDigit)
  | _ => false

def folderModules : List Name :=
  [`MomentOperator, `GoldenTree, `PrimeTrees, `GoldenArithmetic, `WalkEntropy, `LatticeClasses, `Ramanujan167a,
   `Ramanujan167b, `TwoPlaces, `ClassField, `PolyakovClasses, `LinkHolonomy, `Level23, `Flip167, `Level167Curves,
   `HalfBlock, `E8Block, `HolonomyTrace, `WindingCopies, `HankelGap]

run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut bad : Array String := #[]
  let mut counts : NameMap Nat := {}
  let mut gen : Nat := 0
  for (c, ci) in env.constants.toList do
    if c.isInternal then continue
    let some i := env.getModuleIdxFor? c | continue
    let some m := mods[i.toNat]? | continue
    unless folderModules.contains m do continue
    if let .thmInfo _ := ci then
      if selfWritten env c then gen := gen + 1
      else counts := counts.insert m ((counts.find? m).getD 0 + 1)
      let ax ← collectAxioms c
      for a in ax do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          bad := bad.push s!"{c} depends on {a}"
  let mut total : Nat := 0
  for m in folderModules do
    let k := (counts.find? m).getD 0
    total := total + k
    logInfo s!"{m}: {k} theorems"
  logInfo s!"twenty modules: {total} theorems (and {gen} lemmas Lean wrote for their definitions), {bad.size} outside [propext, Classical.choice, Quot.sound]"
  for b in bad do logInfo b
  if bad.size > 0 then throwError "a theorem of this folder depends on a non-standard axiom"
