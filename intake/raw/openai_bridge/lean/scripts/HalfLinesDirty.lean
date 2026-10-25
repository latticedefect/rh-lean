import OAI.Bridge.HalfChainMotive
/-! Which declarations in the closure of `HalfChainMotive.riemannHypothesis_half_motive` (through the ½ chain: the
descent copies `_descA`, `_descB` are not entered) carry OpenAI's x-line constant `51/100` or its margin
`1/50 = 2·(51/100) − 1` in their *statement* (a literal, or a definition whose body carries it), in the style of
`HalfDirty.lean`. Also: for each free-row leaf of the ½ chain, the line-carrying declarations used by OpenAI's
original proof of that leaf (what a parametric line has to reach).
Output lines:
  LINE <copy|orig> <module> <name> <literal|via-def>   statement carries `51/100`
  CAP  <copy|orig> <module> <name> <literal|via-def>   statement carries the tail cap `1/50` (every `FirstTail`)
  LEAF <leaf> <n> : <names>                 line-carrying declarations in the closure of the leaf's original proof
  ROOT <name> <n>                           closure sizes -/
open Lean Meta Elab Command

partial def natLit? (e : Expr) : Option Nat :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``OfNat.ofNat, #[_, n, _] => n.rawNatLit?
  | some ``Neg.neg, #[_, _, a] => natLit? a
  | _, _ => none

partial def ratLitsAux (e : Expr) (acc : Array (Nat × Nat)) : Array (Nat × Nat) :=
  let acc := match e.getAppFn.constName?, e.getAppArgs with
    | some ``HDiv.hDiv, #[_, _, _, _, a, b] =>
      match natLit? a, natLit? b with
      | some n, some m => if m ≠ 0 then (let g := Nat.gcd n m; acc.push (n / g, m / g)) else acc
      | _, _ => acc
    | _, _ => acc
  match e with
  | .app f a => ratLitsAux a (ratLitsAux f acc)
  | .lam _ t b _ => ratLitsAux b (ratLitsAux t acc)
  | .forallE _ t b _ => ratLitsAux b (ratLitsAux t acc)
  | .letE _ t v b _ => ratLitsAux b (ratLitsAux v (ratLitsAux t acc))
  | .mdata _ b => ratLitsAux b acc
  | .proj _ _ b => ratLitsAux b acc
  | _ => acc

/-- the x-line `51/100` (pass `line`) and its margin `1/50 = 2·(51/100) − 1` (pass `cap`: OpenAI's tail cap in
`firstPrimeDefectBound`, which every `FirstTail` statement carries) -/
def litsOf (lits : List (Nat × Nat)) (e : Expr) : List (Nat × Nat) :=
  let ls := ratLitsAux e #[]
  lits.filter (ls.contains ·)

def isSourceDecl (env : Environment) (n : Name) : Bool :=
  !(env.isProjectionFn n) && !(isAuxRecursor env n) && !(isNoConfusion env n) &&
    !(n.components.getLast!.toString.startsWith "_") &&
    !((env.find? n).any (fun ci => ci matches .ctorInfo _ || ci matches .recInfo _)) &&
    !(n.toString.endsWith ".mk") && !(n.toString.endsWith ".eq_1") && !(n.toString.endsWith "_def")

def isDescent (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "_descA").length > 1 || (s.splitOn "_descB").length > 1 || (`OAI.Bridge.DescentAMotive).isPrefixOf n ||
    (`OAI.Bridge.DescentBMotive).isPrefixOf n

/-- post-order closure of `roots` over OAI constants (types and values), not entering the descent copies -/
def closureOrder (env : Environment) (roots : List Name) : Array Name := Id.run do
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
    if isDescent c then continue
    let ctors : Array Name := match ci with | .inductInfo i => i.ctors.toArray | _ => #[]
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
      ctors
    for d in deps do
      if (`OAI).isPrefixOf ((privateToUserName? d).getD d) && !seen.contains d then stack := stack.push (d, false)
  return order

/-- line-carrying declarations of a post-order (statement carries the line; defs: body too) -/
def lineDirty (lits : List (Nat × Nat)) (env : Environment) (order : Array Name) : NameSet := Id.run do
  let lineOf := litsOf lits
  let mut dirty : NameSet := {}
  for c in order do
    let some ci := env.find? c | continue
    let tyDirty := !(lineOf ci.type).isEmpty || ci.type.getUsedConstants.any dirty.contains
    match ci with
    | .thmInfo _ => if tyDirty then dirty := dirty.insert c
    | .defnInfo d =>
      if tyDirty || !(lineOf d.value).isEmpty || d.value.getUsedConstants.any dirty.contains then
        dirty := dirty.insert c
    | .inductInfo i => if tyDirty || i.ctors.any dirty.contains then dirty := dirty.insert c
    | .ctorInfo c' => if tyDirty then dirty := dirty.insert c; dirty := dirty.insert c'.induct
    | _ => pure ()
  return dirty

#eval show CommandElabM Unit from do
  let env ← getEnv
  let modOf (n : Name) : Name := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `none
  let root := ``OAI.Bridge.HalfChainMotive.riemannHypothesis_half_motive
  let order := closureOrder env [root]
  IO.println s!"ROOT {root} {order.size}"
  for (tag, lits) in [("LINE", [(51, 100)]), ("CAP", [(1, 50)])] do
    let dirty := lineDirty lits env order
    let mut n := 0
    for c in order do
      if !dirty.contains c || !isSourceDecl env c then continue
      let some ci := env.find? c | continue
      let lineOf := litsOf lits
      let direct := lineOf ci.type ++ (match ci with | .defnInfo d => lineOf d.value | _ => [])
      let kind := if (`OAI.Bridge).isPrefixOf (modOf c) then "copy" else "orig"
      n := n + 1
      IO.println s!"{tag} {kind} {modOf c} {c} {if direct.isEmpty then "via-def" else "literal"}"
    IO.println s!"COUNT {tag} {n}"
  -- the free-row leaves of the ½ chain and the line-carrying declarations of OpenAI's original proofs
  let leaves : List (Name × Name) :=
    [(`OAI.SevenEighths.ProbeFinalAssemblyUnconditional.terminal_band_half,
        `OAI.SevenEighths.CenteredMomentEnergyCertifiedExistence.terminal_certificate),
     (`OAI.SevenEighths.ProbeHighRowFamily.continuedRowOnLines_x_transport_half,
        `OAI.SevenEighths.ProbeHighRowFamily.continuedRowOnLines_x_transport),
     (`OAI.SevenEighths.ProbeHighRowFamily.continuedRowOnLines_z_transport_half,
        `OAI.SevenEighths.ProbeHighRowFamily.continuedRowOnLines_z_transport),
     (`OAI.SevenEighths.ProbeHighRowFamily.nonprincipal_w_integral_eq_half,
        `OAI.SevenEighths.ProbeHighRowFamily.nonprincipal_w_integral_eq),
     (`OAI.SevenEighths.ProbeHighRowFamily.calibrated_physical_tuple_sum_half,
        `OAI.SevenEighths.ProbeHighRowFamily.calibrated_physical_tuple_sum)]
  for (leaf, orig) in leaves do
    let o := closureOrder env [orig]
    let d := lineDirty [(51, 100)] env o
    let ns := o.filter (fun c => d.contains c && isSourceDecl env c)
    IO.println s!"LEAF {leaf} {ns.size} : {ns.toList}"
