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

run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut bad : Array String := #[]
  let mut n : Nat := 0
  let mut files : NameSet := {}
  for (c, ci) in env.constants.toList do
    if c.isInternal then continue
    let some i := env.getModuleIdxFor? c | continue
    let some m := mods[i.toNat]? | continue
    unless (`Vendor.Whole).isPrefixOf m do continue
    if let .thmInfo _ := ci then
      n := n + 1
      files := files.insert m
      let ax ← collectAxioms c
      for a in ax do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          bad := bad.push s!"{c} depends on {a}"
  logInfo s!"whole-file modules: {files.size} modules, {n} theorems, {bad.size} outside [propext, Classical.choice, Quot.sound]"
  for b in bad do logInfo b
  if bad.size > 0 then throwError "a whole-file theorem depends on a non-standard axiom"
