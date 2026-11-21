import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_generalized_riemann_hypothesis

/-! Quick test (Tom 2026-11-21: "can't you run the lean kernal to see what we need to close"): walk the dependency cone of each
root through the environment (types and values of every constant reached) and list every declaration whose own type or value
mentions `sorryAx`, i.e. the holes the kernel's `sorryAx` comes from. A scratch metaprogram, not filed as a proof. -/

open Lean Elab Command

def holesOf (root : Name) : CoreM (Array Name × Nat) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut out : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => pure ()
    | some ci =>
      let val : Option Expr := match ci with
        | .thmInfo v => some v.value
        | .defnInfo v => some v.value
        | .opaqueInfo v => some v.value
        | _ => none
      let used := ci.type.getUsedConstants ++ ((val.map (·.getUsedConstants)).getD #[])
      if used.contains ``sorryAx then out := out.push c
      for d in used do
        if !seen.contains d then stack := stack.push d
  return (out, seen.size)

#eval show CommandElabM Unit from do
  for r in [``RH.riemann_hypothesis, ``RH.generalized_riemann_hypothesis] do
    let (hs, n) ← liftCoreM (holesOf r)
    logInfo m!"{r}: cone of {n} constants; {hs.size} use sorryAx directly: {hs.toList}"
