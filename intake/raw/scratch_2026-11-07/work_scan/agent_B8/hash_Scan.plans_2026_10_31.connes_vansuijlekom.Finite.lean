import Scan.plans_2026_10_31.connes_vansuijlekom.Finite
open Lean Meta

partial def clos (env : Environment) (idx : Nat) (todo : Array Name) (seen : NameSet) : NameSet := Id.run do
  let mut seen := seen
  let mut todo := todo
  while h : todo.size > 0 do
    let x := todo.back; todo := todo.pop
    if seen.contains x then continue
    let some i := env.getModuleIdxFor? x | continue
    unless i.toNat == idx do continue
    seen := seen.insert x
    if let some ci := env.find? x then
      todo := todo ++ ci.type.getUsedConstants
      match ci with
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | _ => pure ()
  return seen

run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let some idx := mods.findIdx? (· == `Scan.plans_2026_10_31.connes_vansuijlekom.Finite) | logInfo "nomod"
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some i := env.getModuleIdxFor? n | continue
    unless i.toNat == idx do continue
    let .thmInfo _ := ci | continue
    let cl := (clos env idx #[n] {}).toList.toArray.qsort (fun a b => a.toString < b.toString)
    let mut h : UInt64 := 7
    for c in cl do
      let some k := env.find? c | continue
      h := mixHash h (hash c.toString)
      h := mixHash h k.type.hash
      match k with
      | .defnInfo d => h := mixHash h d.value.hash
      | _ => pure ()
    -- statement only hash (closure of defs but theorem value excluded)
    IO.println s!"H\t{n}\t{h}"
