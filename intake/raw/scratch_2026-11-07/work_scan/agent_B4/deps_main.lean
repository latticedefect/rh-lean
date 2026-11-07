import Lean
import Scan.plans_2026_10_31.connes_consani.Main
open Lean Elab Command Meta
run_meta do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Scan.plans_2026_10_31.connes_consani.Main | throwError "no"
  for (n, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx && !n.isInternal && !n.isImplementationDetail then
      let s := n.toString
      if (s.splitOn ".eq_").length > 1 then continue
      let mut used : NameSet := {}
      used := ci.type.foldConsts used fun c a => a.insert c
      match (match ci with | .thmInfo t => some t.value | .defnInfo d => some d.value | _ => none) with
      | some v => used := v.foldConsts used fun c a => a.insert c
      | none => pure ()
      let ds := used.toList.filter fun c => env.getModuleIdxFor? c == some idx && c != n && !c.isInternal
      IO.println s!"DEP\t{n}\t{ds}"
