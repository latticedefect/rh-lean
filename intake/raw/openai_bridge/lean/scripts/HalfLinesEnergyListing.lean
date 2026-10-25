import OAI.NumberTheory.DirichletL.Energy.CertifiedExistence
/-! The energy chain under OpenAI's terminal certificate, as a copy set for `gen_half.py` (config
`half_lines_patches` with `BOUNDARY_CFG=half_lines_patches`): the declarations in the closure of
`CenteredMomentEnergyCertifiedExistence.terminal_certificate` whose statement carries OpenAI's zero bound
`HeckeZeroSupremum.beta` (a constant use, or a definition whose body carries it), the private helpers they use, and
every source declaration of their modules (the `KEEP`/`ALL` format of `HalfDirty.lean`). The copy replaces `beta` by
`HalfLines.betaLine = max beta (51/100)`, an upper bound for the zeros that is `≥ 51/100`; OpenAI's certificate then
holds without its hypothesis `51/100 ≤ beta`. -/
open Lean Meta Elab Command

def isSourceDecl (env : Environment) (n : Name) : Bool :=
  !(env.isProjectionFn n) && !(isAuxRecursor env n) && !(isNoConfusion env n) &&
    !(n.components.getLast!.toString.startsWith "_") &&
    !((env.find? n).any (fun ci => ci matches .ctorInfo _ || ci matches .recInfo _)) &&
    !(n.toString.endsWith ".mk") && !(n.toString.endsWith ".eq_1") && !(n.toString.endsWith "_def")

#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots := [``OAI.SevenEighths.CenteredMomentEnergyCertifiedExistence.terminal_certificate]
  let betaC := ``OAI.SevenEighths.HeckeZeroSupremum.beta
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  let mut stack : Array (Name × Bool) := roots.toArray.map (·, false)
  while !stack.isEmpty do
    let (c, done) := stack.back!
    stack := stack.pop
    if done then order := order.push c; continue
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    stack := stack.push (c, true)
    let ctors : Array Name := match ci with | .inductInfo i => i.ctors.toArray | _ => #[]
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++ ctors
    for d in deps do
      if (`OAI).isPrefixOf ((privateToUserName? d).getD d) && !seen.contains d then stack := stack.push (d, false)
  -- β-carrying declarations (the constant itself is not copied)
  let mut dirty : NameSet := {}
  for c in order do
    if c == betaC then continue
    let some ci := env.find? c | continue
    let carries (e : Expr) : Bool := e.getUsedConstants.any (fun d => d == betaC || dirty.contains d)
    let tyDirty := carries ci.type
    match ci with
    | .thmInfo _ => if tyDirty then dirty := dirty.insert c
    | .defnInfo d => if tyDirty || carries d.value then dirty := dirty.insert c
    | .inductInfo i => if tyDirty || i.ctors.any dirty.contains then dirty := dirty.insert c
    | .ctorInfo c' => if tyDirty then dirty := dirty.insert c; dirty := dirty.insert c'.induct
    | _ => pure ()
  -- only the energy chain proper: OpenAI's declarations whose own statement is not about `beta` alone
  -- (the basic facts on `beta` in `Hecke.ZeroSupremum` are restated for `betaLine` in `HalfLinesBeta`)
  let modOf (n : Name) : Name := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `none
  let skipMod (m : Name) : Bool := m == `OAI.NumberTheory.DirichletL.Hecke.ZeroSupremum
  let mut keep : NameSet := {}
  let mut work : Array Name := #[]
  for c in order do
    if dirty.contains c && isSourceDecl env c && !skipMod (modOf c) then keep := keep.insert c; work := work.push c
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    let some ci := env.find? c | continue
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    for d in deps do
      if isPrivateName d && modOf d == modOf c && !keep.contains d && isSourceDecl env d then
        keep := keep.insert d; work := work.push d
  let mut mods : NameSet := {}
  for c in order do
    if keep.contains c then mods := mods.insert (modOf c)
  for c in order do
    if !keep.contains c then continue
    let some r ← liftCoreM (findDeclarationRanges? c) | IO.println s!"NORANGE {c}"
    IO.println s!"KEEP {modOf c} {c} {dirty.contains c} {isPrivateName c} {r.range.pos.line} {r.range.endPos.line}"
  for (n, _) in env.constants.toList do
    if !mods.contains (modOf n) then continue
    if !isSourceDecl env n then continue
    if let some r ← liftCoreM (findDeclarationRanges? n) then
      IO.println s!"ALL {modOf n} {n} {r.range.pos.line} {r.range.endPos.line}"
