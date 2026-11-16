/-
scripts/routes.lean — the routes to the root, read off the kernel environment (Tom 2026-11-06: "make sure we know what the
live proof paths are ... the wiring and the hypothesis the individual routes"). Run from the repo root after `lake build`:
  lake env lean scripts/routes.lean          (writes dag/routes.jsonl; scripts/routes.py renders dag/ROUTES.md)
One JSON line per frozen statement (a constant declared in a `Theorems.*` module):
  name, module, open (its value uses sorryAx directly), door (its conclusion is RiemannHypothesis, the thesis RH, the leaf,
  or ζ s ≠ 0), equiv (an Iff with RiemannHypothesis on one side, or with the live path's open statement — the hypothesis of
  RH.Stitch.riemannHypothesis_of_widen_core, itself equivalent to RiemannHypothesis by the sealed
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis — on one side; 2026-11-10), hyps (its explicit binders, pretty-printed), concl,
  reaches_open (the open frozen statements its proof reaches), used_by_doors (the doors whose proofs reach it),
  live (reached from RH.riemann_hypothesis).
-/
import Solutions
import Theorems
import Vendor   -- 2026-11-15: the whole-file modules (Vendor.Whole.*, scripts/seal_whole.py) hold statements too
open Lean Meta

/-- A lemma Lean writes by itself for a definition or a structure (`f.eq_1`, `f.eq_def`, `f.congr_simp`, `C.injEq`, `C.inj`,
`C.sizeOf_spec`): it is in a whole-file module's environment and is not a statement of the source file. -/
def selfWritten (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s =>
    s == "eq_def" || s == "eq_unfold" || s == "congr_simp" || s == "injEq" || s == "sizeOf_spec"
      || (s == "inj" && env.contains (.str p "injEq"))
      || (s.startsWith "eq_" && s.length > 3 && (s.toList.drop 3).all Char.isDigit)
  | _ => false

/-- Constants used by a declaration: its type and its value (theorem, definition or opaque). -/
def usedConsts (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants | _ => #[])

/-- Everything reachable from `n` (types and values). -/
partial def reach (env : Environment) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[n]
  while h : todo.size > 0 do
    let x := todo.back; todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    if let some ci := env.find? x then todo := todo ++ usedConsts ci
    -- 2026-11-10: a vendored copy `X_vendored` is the proof of the frozen statement `X` (its solution is
    -- `type_of% @X_vendored := @X_vendored`), so a proof that uses the copy uses `X`
    if let .str p s := x then
      if s.endsWith "_vendored" then todo := todo.push (.str p (s.dropRight "_vendored".length))
  return seen

/-- The open frozen statements that the proof of `n` reaches, for any declaration of ours (memoised; a vendored copy
`X_vendored` stands for `X`, as in `reach`). 2026-11-15: computed for every frozen statement, not only for doors: a statement
closed by applying the root (`RH.RungRoute.rungMap_all`) reaches the root's open statement and was shown as reaching none. -/
partial def openReach (env : Environment) (ours isOpenF : Name → Bool) (n : Name) :
    StateM (Std.HashMap Name (Array Name)) (Array Name) := do
  if !ours n then return #[]
  if let some r := (← get)[n]? then return r
  modify (·.insert n #[])
  let mut acc : Array Name := if isOpenF n then #[n] else #[]
  let mut next : Array Name := match env.find? n with
    | some ci => usedConsts ci
    | none => #[]
  if let .str p s := n then
    if s.endsWith "_vendored" then next := next.push (.str p (s.dropRight "_vendored".length))
  for c in next do
    for x in ← openReach env ours isOpenF c do
      if !acc.contains x then acc := acc.push x
  modify (·.insert n acc)
  return acc

def isRHConcl (e : Expr) : Bool :=
  e.isConstOf ``RiemannHypothesis || e.isConstOf `RH.Thesis.RiemannHypothesis || e.isConstOf `RH.Hub.Leaf ||
  (e.isAppOfArity ``Ne 3 && (e.getArg! 1).getAppFn.isConstOf ``riemannZeta)

def jstr (s : String) : String := (Json.str s).compress

run_meta do
  let env ← getEnv
  -- the live path's open statement: the hypothesis of the door the root goes through
  let some doorCi := env.find? `RH.Stitch.riemannHypothesis_of_widen_core | throwError "no RH.Stitch.riemannHypothesis_of_widen_core"
  let hole : Expr := doorCi.type.bindingDomain!
  let isHole (e : Expr) : MetaM Bool := withReducible <| isDefEq e hole
  let mods := env.header.moduleNames
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).bind (fun i => mods[i.toNat]?)
  -- frozen statements: user theorems declared in Theorems.* modules
  let mut frozen : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some m := modOf n | continue
    unless (`Theorems).isPrefixOf m || (`Vendor.Whole).isPrefixOf m do continue
    if (`Vendor.Whole).isPrefixOf m && selfWritten env n then continue   -- not a statement of the file
    if let .thmInfo _ := ci then frozen := frozen.push (n, m)
  let frozenSet : NameSet := frozen.foldl (fun s (n, _) => s.insert n) {}
  let isOpen (n : Name) : Bool := match env.find? n with
    | some ci => (usedConsts ci).contains ``sorryAx | none => false
  -- doors and equivalences
  let mut doors : Array Name := #[]
  let mut info : Std.HashMap Name (Bool × Bool × Array String × String) := {}
  for (n, _) in frozen do
    let some ci := env.find? n | continue
    let (isDoor, isEquiv, hyps, concl) ← forallTelescope ci.type fun xs c => do
      let mut hs : Array String := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isExplicit then
          let nm := if d.userName.hasMacroScopes then "_" else d.userName.toString
          hs := hs.push s!"({nm} : {← ppExpr d.type})"
      let eq ← if c.isAppOfArity ``Iff 2 then
          pure (isRHConcl (c.getArg! 0) || isRHConcl (c.getArg! 1)) <||> isHole (c.getArg! 0) <||> isHole (c.getArg! 1)
        else pure false
      return (isRHConcl c, eq, hs, toString (← ppExpr c))
    info := info.insert n (isDoor, isEquiv, hyps, concl)
    if isDoor || isEquiv then doors := doors.push n
  -- reachability: from the root, and from each door
  let live := reach env `RH.riemann_hypothesis
  let mut usedBy : Std.HashMap Name (Array Name) := {}
  let mut reachOpen : Std.HashMap Name (Array Name) := {}
  for d in doors do
    let r := reach env d
    let mut ro : Array Name := #[]
    for x in r.toList do
      if frozenSet.contains x && x != d then
        usedBy := usedBy.insert x ((usedBy.getD x #[]).push d)
        if isOpen x then ro := ro.push x
    if isOpen d then ro := ro.push d
    reachOpen := reachOpen.insert d ro
  let rootOpen := live.toList.filter (fun x => frozenSet.contains x && isOpen x)
  -- every frozen statement, door or not: the open statements its proof reaches
  let oursR : Name → Bool := fun c => match modOf c with
    | some m => let r := m.getRoot
                r == `Theorems || r == `Solutions || r == `Definitions || r == `Vendor || r == `Certificates || r == `ForMathlib || r == `P2M
    | none => false
  let mut memo : Std.HashMap Name (Array Name) := {}
  let mut reachAll : Std.HashMap Name (Array Name) := {}
  for (n, _) in frozen do
    let (r, m') := (openReach env oursR (fun x => frozenSet.contains x && isOpen x) n).run memo
    memo := m'
    reachAll := reachAll.insert n r
  let mut out : Array String := #[]
  for (n, m) in frozen do
    let (isDoor, isEquiv, hyps, concl) := info.getD n (false, false, #[], "")
    let arr (xs : Array String) := "[" ++ ",".intercalate (xs.map jstr).toList ++ "]"
    out := out.push ("{" ++ s!"\"name\":{jstr n.toString},\"module\":{jstr m.toString},\"open\":{isOpen n}," ++
      s!"\"door\":{isDoor},\"equiv\":{isEquiv},\"live\":{live.contains n},\"hyps\":{arr hyps},\"concl\":{jstr concl}," ++
      s!"\"reaches_open\":{arr ((reachAll.getD n #[]).map toString)},\"used_by_doors\":{arr ((usedBy.getD n #[]).map toString)}" ++ "}")
  IO.FS.writeFile "dag/routes.jsonl" ("\n".intercalate out.toList ++ "\n")
  logInfo s!"routes: {frozen.size} frozen statements, {doors.size} doors/equivalences, root reaches open: {rootOpen}"
