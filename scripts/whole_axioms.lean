/-
scripts/whole_axioms.lean — the axioms of every theorem in the whole-file modules (Vendor.Whole.*, written by
scripts/seal_whole.py). Run from the repository root after `lake build Vendor`:
  lake env lean scripts/whole_axioms.lean
It fails if any theorem of those modules depends on anything but propext, Classical.choice and Quot.sound.
It imports every frozen statement and every vendored module together, so a name a whole-file module declares that a
frozen statement or another vendored module also declares stops it at the import.
-/
import Theorems
import Vendor
open Lean Meta

/-- A lemma Lean writes by itself for a definition or a structure (`f.eq_1`, `f.eq_def`, `f.congr_simp`, `C.injEq`, `C.inj`,
`C.sizeOf_spec`): it is in a whole-file module's environment and is not a statement of the source file. -/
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
  let mut bad : Array String := #[]
  let mut n : Nat := 0
  let mut gen : Nat := 0   -- lemmas Lean wrote by itself: their axioms are checked, they are not counted as theorems
  let mut files : NameSet := {}
  for (c, ci) in env.constants.toList do
    if c.isInternal then continue
    let some i := env.getModuleIdxFor? c | continue
    let some m := mods[i.toNat]? | continue
    unless (`Vendor.Whole).isPrefixOf m do continue
    if let .thmInfo _ := ci then
      if selfWritten env c then gen := gen + 1 else n := n + 1
      files := files.insert m
      let ax ← collectAxioms c
      for a in ax do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          bad := bad.push s!"{c} depends on {a}"
  logInfo s!"whole-file modules: {files.size} modules, {n} theorems (and {gen} lemmas Lean wrote for their definitions), {bad.size} outside [propext, Classical.choice, Quot.sound]"
  for b in bad do logInfo b
  if bad.size > 0 then throwError "a whole-file theorem depends on a non-standard axiom"
