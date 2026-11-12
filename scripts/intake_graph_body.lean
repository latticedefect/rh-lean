/-
scripts/intake_graph_body.lean — the analysis scripts/intake_graph.py runs on one compiled intake module (it writes
`import <module>` followed by this text to .lake/intake_graph/G_<module>.lean and runs it with the search path of
.lake/intake_build/). The same reading of the kernel environment as scripts/graph.lean and scripts/routes.lean, for the
theorems of one intake module. Inputs (environment variables): INTAKE_MODULE (the module), INTAKE_NODES (the intake modules
whose theorems are nodes, comma-separated), INTAKE_ALL (every intake module, the nodes' and the `QiChunk_*` ones),
INTAKE_OUT (the output file). One JSON line per theorem of INTAKE_MODULE:
  name, namespace, module,
  deps          the frozen statements its type or proof reaches first (walking through definitions and helpers of this
                workspace and of intake, stopping at each frozen statement), as in graph.jsonl,
  twins         the subset of deps reached as a vendored copy `X_vendored` of a frozen `X`,
  intake_deps   the intake theorems (of any node module, its own included) it reaches first,
  open          its value uses sorryAx directly; door, equiv, hyps, concl as in routes.jsonl,
  reaches_open  the open frozen statements its proof reaches (through this workspace and intake),
  axioms        what `#print axioms` prints for it.
-/
open Lean Meta

def usedConstsI (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants | _ => #[])

-- plain name literals: an intake module need not import Mathlib's `RiemannHypothesis` or `riemannZeta`
def isRHConclI (e : Expr) : Bool :=
  e.isConstOf `RiemannHypothesis || e.isConstOf `RH.Thesis.RiemannHypothesis || e.isConstOf `RH.Hub.Leaf ||
  (e.isAppOfArity ``Ne 3 && (e.getArg! 1).getAppFn.isConstOf `riemannZeta)

def jstrI (s : String) : String := (Json.str s).compress

def namesOfEnvList (s : String) : NameSet :=
  (s.splitOn ",").foldl (fun acc x => if x.isEmpty then acc else acc.insert x.toName) {}

/-- An equation lemma Lean generates for a definition (`f.eq_1`, `f.eq_def`), not a theorem of the file. -/
def isEqnName (n : Name) : Bool := match n with
  | .str _ s => s == "eq_def" || s == "eq_unfold" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3)
  | _ => false

-- the reading (types, axioms, the hole test) of a large module can exceed the default heartbeats; it changes no proof
set_option maxHeartbeats 4000000 in
run_meta do
  let env ← getEnv
  let target := ((← IO.getEnv "INTAKE_MODULE").getD "").toName
  let nodeMods := namesOfEnvList ((← IO.getEnv "INTAKE_NODES").getD "")
  let allMods := namesOfEnvList ((← IO.getEnv "INTAKE_ALL").getD "")
  let outPath := (← IO.getEnv "INTAKE_OUT").getD "intake_graph.jsonl"
  let mods := env.header.moduleNames
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).bind (fun i => mods[i.toNat]?)
  let ours : List Name := [`Theorems, `Solutions, `Vendor, `Definitions, `Certificates, `P2M, `ForMathlib, `Refutations]
  let isOurs (n : Name) : Bool := match modOf n with
    | some m => ours.contains m.getRoot || allMods.contains m | none => false
  let isThm (n : Name) : Bool := match env.find? n with | some (.thmInfo _) => true | _ => false
  let isFrozen (n : Name) : Bool := match modOf n with
    | some m => (`Theorems).isPrefixOf m && isThm n | none => false
  let isNode (n : Name) : Bool := match modOf n with
    | some m => nodeMods.contains m && isThm n && !n.isInternal && !isEqnName n | none => false
  let isOpen (n : Name) : Bool := match env.find? n with
    | some ci => (usedConstsI ci).contains ``sorryAx | none => false
  let twinOf (n : Name) : Option Name := match n with
    | .str p s =>
      if s.endsWith "_vendored" then
        let x := Name.str p (s.dropEnd "_vendored".length).toString
        if isFrozen x then some x else none
      else none
    | _ => none
  let hole? : Option Expr := (env.find? `RH.Stitch.riemannHypothesis_of_widen_core).map (·.type.bindingDomain!)
  -- the theorems of the target module
  let mut targets : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal || isEqnName n then continue
    unless modOf n == some target do continue
    if let .thmInfo _ := ci then targets := targets.push n
  targets := targets.qsort (fun a b => a.toString < b.toString)
  let arr (xs : List Name) := "[" ++ ",".intercalate (xs.map (jstrI ·.toString)) ++ "]"
  let sortN (ns : NameSet) : List Name := (ns.toList.map toString |>.toArray.qsort (· < ·)).toList.map String.toName
  let mut out : Array String := #[]
  for s in targets do
    let some ci := env.find? s | continue
    -- first frozen statements and intake nodes reached (graph.lean's walk)
    let mut seen : NameSet := ({} : NameSet).insert s
    let mut todo : Array Name := usedConstsI ci
    let mut deps : NameSet := {}
    let mut twins : NameSet := {}
    let mut ideps : NameSet := {}
    while h : todo.size > 0 do
      let x := todo.back; todo := todo.pop
      if seen.contains x then continue
      seen := seen.insert x
      if isFrozen x then deps := deps.insert x; continue
      if let some t := twinOf x then deps := deps.insert t; twins := twins.insert t; continue
      if isNode x then ideps := ideps.insert x; continue
      unless isOurs x do continue
      if let some cx := env.find? x then todo := todo ++ usedConstsI cx
    -- open frozen statements reached through the whole workspace and intake (routes.lean's reach, without Mathlib)
    let mut seen2 : NameSet := {}
    let mut todo2 : Array Name := #[s]
    let mut ro : NameSet := {}
    while h : todo2.size > 0 do
      let x := todo2.back; todo2 := todo2.pop
      if seen2.contains x then continue
      seen2 := seen2.insert x
      if x != s && isFrozen x && isOpen x then ro := ro.insert x
      if let .str p q := x then
        if q.endsWith "_vendored" then todo2 := todo2.push (.str p (q.dropEnd "_vendored".length).toString)
      unless x == s || isOurs x do continue
      if let some cx := env.find? x then todo2 := todo2 ++ usedConstsI cx
    let (isDoor, isEquiv, hyps, concl) ← forallTelescope ci.type fun xs c => do
      let mut hs : Array String := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isExplicit then
          let nm := if d.userName.hasMacroScopes then "_" else d.userName.toString
          hs := hs.push s!"({nm} : {← ppExpr d.type})"
      let isHole (e : Expr) : MetaM Bool := match hole? with
        | some hl => withReducible <| isDefEq e hl
        | none => pure false
      let eq ← if c.isAppOfArity ``Iff 2 then
          pure (isRHConclI (c.getArg! 0) || isRHConclI (c.getArg! 1)) <||> isHole (c.getArg! 0) <||> isHole (c.getArg! 1)
        else pure false
      return (isRHConclI c, eq, hs, toString (← ppExpr c))
    let axs ← collectAxioms s
    let axList := (axs.map toString |>.qsort (· < ·)).toList.map String.toName
    let hypsJ := "[" ++ ",".intercalate (hyps.map jstrI).toList ++ "]"
    out := out.push ("{" ++ s!"\"name\":{jstrI s.toString},\"namespace\":{jstrI s.getPrefix.toString}," ++
      s!"\"module\":{jstrI target.toString},\"deps\":{arr (sortN deps)},\"twins\":{arr (sortN twins)}," ++
      s!"\"intake_deps\":{arr (sortN ideps)},\"open\":{isOpen s},\"door\":{isDoor},\"equiv\":{isEquiv}," ++
      s!"\"hyps\":{hypsJ},\"concl\":{jstrI concl}," ++
      s!"\"reaches_open\":{arr (sortN ro)},\"axioms\":{arr axList}" ++ "}")
  IO.FS.writeFile outPath ("\n".intercalate out.toList ++ (if out.isEmpty then "" else "\n"))
  logInfo s!"intake graph: {target}: {targets.size} theorems"
