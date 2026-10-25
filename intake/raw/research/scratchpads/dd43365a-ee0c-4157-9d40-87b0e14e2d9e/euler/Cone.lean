import OAI.Bridge.HalfChainMotive
open Lean Meta Elab Command

/-- For the union cone of the given leaves inside the closure of the final theorem: each declaration, its module, and
the binder types of its statement that mention the literal `1/2` (pretty-printed). -/
partial def hasHalf (e : Expr) : Bool :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``HDiv.hDiv, #[_, _, _, _, a, b] =>
      (a.nat? == some 1 || a.rawNatLit? == some 1 || (match a.getAppFn.constName?, a.getAppArgs with
        | some ``OfNat.ofNat, #[_, n, _] => n.rawNatLit? == some 1 | _, _ => false)) &&
      (match b.getAppFn.constName?, b.getAppArgs with
        | some ``OfNat.ofNat, #[_, n, _] => n.rawNatLit? == some 2 | _, _ => false)
      || e.getAppArgs.any hasHalf
  | _, _ => match e with
    | .app f a => hasHalf f || hasHalf a
    | .lam _ t b _ => hasHalf t || hasHalf b
    | .forallE _ t b _ => hasHalf t || hasHalf b
    | .mdata _ b => hasHalf b
    | _ => false

#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := `OAI.Bridge.HalfChainMotive.riemannHypothesis_half_motive
  let leaves : List Name := [
    `OAI.SevenEighths.ProbeEuler.unramifiedClosed_second_region_bound_half,
    `OAI.SevenEighths.ProbeEuler.open_region_denominators_half,
    `OAI.SevenEighths.ProbeFiniteProductBounds.marked_bound_half]
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[root]
  let mut rev : Std.HashMap Name (Array Name) := {}
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => pure ()
    | some ci =>
      let deps := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for d in deps.toList.eraseDups do
        rev := rev.insert d ((rev.getD d #[]).push c)
        if !seen.contains d then stack := stack.push d
  let mut cone : Std.HashSet Name := {}
  let mut st := leaves.toArray
  while !st.isEmpty do
    let c := st.back!
    st := st.pop
    if cone.contains c then continue
    cone := cone.insert c
    for u in rev.getD c #[] do
      if !cone.contains u then st := st.push u
  for c in cone.toList do
    if c.isInternal then continue
    let some ci := env.find? c | continue
    let mod := (env.getModuleIdxFor? c).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `none
    let hyps ← liftTermElabM <| forallTelescope ci.type fun xs body => do
      let mut out : Array String := #[]
      for x in xs do
        let t ← inferType x
        if hasHalf t then out := out.push (toString (← ppExpr t))
      if hasHalf body then out := out.push ("⊢ " ++ (toString (← ppExpr body)))
      return out
    IO.println s!"{mod} {c.componentsRev.head!} :: {hyps.toList}"
