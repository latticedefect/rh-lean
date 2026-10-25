import OAI.NumberTheory.DirichletL.Detector.FinalAssembly
import OAI.NumberTheory.DirichletL.Nonvanishing
import OAI.Bridge.LowPhotonChain
/-! Which declarations under a root carry OpenAI's geometry (`l_x = 17/48`, `l_y = 5747/12000`, `c = −11/16`,
`M = 9997/12000`, `θ = 41999/48000`, `θ + c = 8999/48000`, `1 − θ = 6001/48000`). A theorem needs a photon copy
iff its *statement* carries the geometry (a literal, or a definition whose body carries it); a theorem with a
clean statement is reused as is. `1/6` (slot sum vs `z₀`) is reported separately. -/
open Lean Meta Elab Command

def geomLits : List (Nat × Nat) :=
  [(8500,48000),(8500,24000),(499,4000),(11,48),
   (17,48),(5747,12000),(11,16),(9997,12000),(41999,48000),(8999,48000),(17,96),
   (6253,12000),(181,300),(26253,2000),(2239,1000),(8249,10000),(18149,10000),(1137,200000),(331,16000),(2209,1000),(7749,10000),(789,8000),(207,125),(5747,240000),(629,8000),(37,42)]

partial def natLit? (e : Expr) : Option Nat :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``OfNat.ofNat, #[_, n, _] => n.rawNatLit?
  | some ``Neg.neg, #[_, _, a] => natLit? a
  | _, _ => none

/-- Literals `n/m` occurring in `e` (with `n, m` reduced). -/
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

def ratLits (e : Expr) : Array (Nat × Nat) := ratLitsAux e #[]

/-- A slot-sum hypothesis `∑ … = 1/6` (the slot length `ℓ`, as opposed to `z₀ = 1/6`). -/
partial def hasSlotSum (e : Expr) : Bool :=
  (e.isAppOfArity ``Eq 3 && (e.getArg! 1).getAppFn.isConstOf ``Finset.sum && ratLits (e.getArg! 2) == #[(1, 6)]) ||
  (e.isAppOfArity ``LE.le 4 && (e.getArg! 2).getAppFn.isConstOf ``Finset.sum && ratLits (e.getArg! 3) == #[(1, 6)]) ||
  match e with
  | .app f a => hasSlotSum f || hasSlotSum a
  | .lam _ t b _ => hasSlotSum t || hasSlotSum b
  | .forallE _ t b _ => hasSlotSum t || hasSlotSum b
  | .letE _ t v b _ => hasSlotSum t || hasSlotSum v || hasSlotSum b
  | .mdata _ b => hasSlotSum b
  | _ => false

def hasGeom (e : Expr) : Bool := (ratLits e).any (geomLits.contains ·) || hasSlotSum e
def hasSixth (e : Expr) : Bool := (ratLits e).contains (1, 6)

def isSourceDecl (env : Environment) (n : Name) : Bool :=
  !(env.isProjectionFn n) && !(isAuxRecursor env n) && !(isNoConfusion env n) &&
    !(n.components.getLast!.toString.startsWith "_") &&
    !((env.find? n).any (fun ci => ci matches .ctorInfo _ || ci matches .recInfo _)) &&
    !(n.toString.endsWith ".mk") && !(n.toString.endsWith ".eq_1") && !(n.toString.endsWith "_def")

#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots := [``OAI.SevenEighths.ProbeFinalAssembly.fixed_high_bound, ``OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re,
    ``OAI.Bridge.LowPhotonChain.probe_low_photon]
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
  let mut dirty : NameSet := {}
  for c in order do
    let some ci := env.find? c | continue
    let tyDirty := hasGeom ci.type || ci.type.getUsedConstants.any dirty.contains
    match ci with
    | .thmInfo _ => if tyDirty then dirty := dirty.insert c
    | .defnInfo d =>
      if tyDirty || hasGeom d.value || d.value.getUsedConstants.any dirty.contains then dirty := dirty.insert c
    | .inductInfo i => if tyDirty || i.ctors.any dirty.contains then dirty := dirty.insert c
    | .ctorInfo c' => if tyDirty then dirty := dirty.insert c; dirty := dirty.insert c'.induct
    | _ => pure ()
  -- structures whose constructor is dirty are dirty
  -- private helpers used (transitively) by dirty declarations, same module
  let modOf (n : Name) : Name := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `none
  let mut keep : NameSet := {}
  let mut work : Array Name := #[]
  for c in order do
    if dirty.contains c && isSourceDecl env c then keep := keep.insert c; work := work.push c
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    let some ci := env.find? c | continue
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    for d in deps do
      if isPrivateName d && modOf d == modOf c && !keep.contains d && isSourceDecl env d then
        keep := keep.insert d; work := work.push d
  -- output: KEEP <module> <name> <dirty?> <private?> <line> <endLine>; ALL <module> <name> <line> <endLine>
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
