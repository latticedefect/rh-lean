import MODULE
open Lean Meta in
run_meta do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let getMod : Name → Option Name := fun n => match env.getModuleIdxFor? n with
    | some idx => modNames[idx.toNat]? | none => none
  let isProj : Name → Bool := fun m => (`Plans).isPrefixOf m
  let keep : Name → Bool := fun n => !n.isInternal || (privateToUserName? n).isSome
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    unless keep n do continue
    let some m := getMod n | continue
    unless isProj m do continue
    let usedT := ci.type.getUsedConstants
    let usedV := match ci with
      | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo o => o.value.getUsedConstants | _ => #[]
    let mods : Array Name → List String := fun cs => Id.run do
      let mut s : Std.HashSet Name := {}
      for c in cs do
        if let some cm := getMod c then
          unless isProj cm do s := s.insert cm
      return s.toList.map toString
    let tm := String.intercalate "," ((mods usedT).map (s!"\"{·}\""))
    let vm := String.intercalate "," ((mods usedV).map (s!"\"{·}\""))
    let userName := (privateToUserName? n).getD n
    out := out.push s!"\{\"name\":\"{userName}\",\"module\":\"{m}\",\"typeMods\":[{tm}],\"valueMods\":[{vm}]}"
  IO.FS.writeFile "used_mods.jsonl" (String.intercalate "\n" out.toList)
  logInfo s!"wrote {out.size}"
