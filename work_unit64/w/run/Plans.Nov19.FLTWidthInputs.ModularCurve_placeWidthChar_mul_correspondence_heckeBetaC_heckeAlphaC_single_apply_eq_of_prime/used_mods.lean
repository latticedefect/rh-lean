import Plans.Nov19.FLTWidthInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
open Lean Meta in
run_meta do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let getMod : Name → Option Name := fun n => match env.getModuleIdxFor? n with
    | some idx => modNames[idx.toNat]? | none => none
  let isProj : Name → Bool := fun m => (`Plans).isPrefixOf m
  let keep : Name → Bool := fun n => !n.isInternal || (privateToUserName? n).isSome
  -- unit 29: an internal auxiliary constant (`foo.proof_1`, `foo._proof_2`, `foo.match_1`, ...) belongs to the user declaration it hangs off:
  -- its used constants (and their modules) are added to that declaration's value uses, so a `where`-structure's inline proofs count.
  let rec userOf (n : Name) : Name := if n.isInternal && (privateToUserName? n).isNone then userOf n.getPrefix else n
  let mut aux : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if keep n then continue
    let some m := getMod n | continue
    unless isProj m do continue
    let u := userOf n
    if u == n || u.isAnonymous then continue
    let us := (ci.type.getUsedConstants) ++ (match ci with
      | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo o => o.value.getUsedConstants | _ => #[])
    aux := aux.insert u ((aux.getD u #[]) ++ us)
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    unless keep n do continue
    let some m := getMod n | continue
    unless isProj m do continue
    let usedT := ci.type.getUsedConstants
    let usedV := (match ci with
      | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo o => o.value.getUsedConstants | _ => #[]) ++ (aux.getD n #[])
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
