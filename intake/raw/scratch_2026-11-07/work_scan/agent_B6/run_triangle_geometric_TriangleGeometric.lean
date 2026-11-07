import Scan.plans_2026_11_03.triangle_geometric.TriangleGeometric
open Lean Meta Elab
def dump (modName : Name) : MetaM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? modName | throwError "no mod"
  let mut out := ""
  for n in env.header.moduleData[idx.toNat]!.constNames do
    let some ci := env.find? n | continue
    match ci with
    | .thmInfo _ | .defnInfo _ | .axiomInfo _ | .opaqueInfo _ =>
      if n.isInternal || n.isImplementationDetail then continue
      let s := n.toString
      if (s.splitOn "eq_").length > 1 && ((s.splitOn ".eq_").length > 1) then continue
      if (s.splitOn ".match_").length > 1 || (s.splitOn "._").length > 1 then continue
      let kind := match ci with | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM" | _ => "opq"
      let ax ← try
          let axs ← collectAxioms n
          pure (axs.toList.map toString |>.filter (· != "propext") |>.filter (· != "Classical.choice") |>.filter (· != "Quot.sound"))
        catch _ => pure ["?"]
      let mut ext := true
      for c in ci.type.getUsedConstants do
        match env.getModuleIdxFor? c with
        | some i => if (env.header.moduleNames[i.toNat]!.toString.startsWith "Scan") then ext := false
        | none => ext := false
      let ty ← try withOptions (fun o => o.set `pp.fullNames true |>.set `pp.funBinderTypes true |>.set `pp.proofs true) (ppExpr ci.type) >>= fun f => pure (toString f) catch _ => pure "?"
      let ty := (ty.replace "
" " ").replace "  " " "
      out := out ++ s!"{kind}	{n}	{ax}	{ty}	{if ext then "E" else "L"}
"
    | _ => pure ()
  IO.print out
run_meta dump `Scan.plans_2026_11_03.triangle_geometric.TriangleGeometric
