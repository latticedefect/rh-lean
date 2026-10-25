import OAI.Bridge.HalfChainMotive
/-! For each free-row leaf of the ½ chain: the declarations of the ½ chain (in the closure of
`riemannHypothesis_half_motive`, descent copies not entered) that use it, transitively, with their direct users.
This is the set a statement change of the leaf (an extra line hypothesis) has to be threaded through.
Output: `USER <leaf> <decl> <- <direct users in the cone>` and `FIRST <decl> <FirstTail hypotheses>`. -/
open Lean Meta Elab Command

def isDescent (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "_descA").length > 1 || (s.splitOn "_descB").length > 1 || (`OAI.Bridge.DescentAMotive).isPrefixOf n ||
    (`OAI.Bridge.DescentBMotive).isPrefixOf n

def depsOf (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := ``OAI.Bridge.HalfChainMotive.riemannHypothesis_half_motive
  -- closure (not entering the descent)
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    if isDescent c then continue
    for d in depsOf ci do
      if (`OAI).isPrefixOf ((privateToUserName? d).getD d) && !seen.contains d then stack := stack.push d
  -- reverse edges inside the closure
  let mut rev : Std.HashMap Name (Array Name) := {}
  for c in seen.toList do
    let some ci := env.find? c | continue
    if isDescent c then continue
    for d in (depsOf ci).toList.eraseDups do
      if seen.contains d then rev := rev.insert d ((rev.getD d #[]).push c)
  let leaves : List Name :=
    [`OAI.SevenEighths.ProbeFinalAssemblyUnconditional.terminal_band_half,
     `OAI.SevenEighths.ProbeHighRowFamily.continuedRowOnLines_x_transport_half,
     `OAI.SevenEighths.ProbeHighRowFamily.continuedRowOnLines_z_transport_half,
     `OAI.SevenEighths.ProbeHighRowFamily.nonprincipal_w_integral_eq_half,
     `OAI.SevenEighths.ProbeHighRowFamily.calibrated_physical_tuple_sum_half]
  for leaf in leaves do
    let mut cone : NameSet := {}
    let mut st : Array Name := #[leaf]
    while !st.isEmpty do
      let c := st.back!
      st := st.pop
      if cone.contains c then continue
      cone := cone.insert c
      for u in rev.getD c #[] do
        if !cone.contains u then st := st.push u
    IO.println s!"CONE {leaf} {cone.size}"
    let pub (n : Name) : Name := Id.run do
      let mut m := n
      while m.isInternal && !m.isAnonymous do m := m.getPrefix
      return m
    for c in cone.toList do
      if c.isInternal then continue
      let us := ((rev.getD c #[]).filter (fun u => cone.contains u)).map pub |>.toList.eraseDups.filter (· != c)
      IO.println s!"USER {leaf.components.getLast!} {c} <- {us}"
