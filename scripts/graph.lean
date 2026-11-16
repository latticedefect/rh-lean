/-
scripts/graph.lean — the direct dependency edges between frozen statements, read off the kernel environment (companion
to scripts/routes.lean; feeds scripts/viewer.py). Run from the repo root after `lake build`:
  lake env lean scripts/graph.lean           (writes dag/graph.jsonl)
One JSON line per frozen statement (a theorem declared in a `Theorems.*` module):
  name, namespace, module,
  deps   the frozen statements S's type or proof reaches first: the search walks through non-frozen constants of this
         workspace (solutions, vendored theorems, definitions, auxiliary lemmas) and stops at each frozen statement, so an
         edge skips the plumbing; constants of Mathlib and other packages are not entered,
  twins  the subset of deps reached as a vendored copy `X_vendored` of a frozen `X` (the edge is recorded on `X`),
  defs   the constants of `Definitions.*` modules occurring in S's type.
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
def usedConsts' (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants | _ => #[])

def jstr' (s : String) : String := (Json.str s).compress

run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).bind (fun i => mods[i.toNat]?)
  let ours : List Name := [`Theorems, `Solutions, `Vendor, `Definitions, `Certificates, `P2M, `ForMathlib, `Refutations]
  let isOurs (n : Name) : Bool := match modOf n with
    | some m => ours.contains m.getRoot | none => false
  let mut frozen : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some m := modOf n | continue
    unless (`Theorems).isPrefixOf m || (`Vendor.Whole).isPrefixOf m do continue
    if (`Vendor.Whole).isPrefixOf m && selfWritten env n then continue   -- not a statement of the file
    if let .thmInfo _ := ci then frozen := frozen.push (n, m)
  let frozenSet : NameSet := frozen.foldl (fun s (n, _) => s.insert n) {}
  -- a vendored copy `X_vendored` of a frozen `X` stands for `X`
  let twinOf (n : Name) : Option Name := match n with
    | .str p s =>
      if s.endsWith "_vendored" then
        let x := Name.str p (s.dropEnd "_vendored".length).toString
        if frozenSet.contains x then some x else none
      else none
    | _ => none
  let mut out : Array String := #[]
  let mut nEdges := 0
  for (s, m) in frozen do
    let some ci := env.find? s | continue
    let mut seen : NameSet := ({} : NameSet).insert s
    let mut todo : Array Name := usedConsts' ci
    let mut deps : NameSet := {}
    let mut twins : NameSet := {}
    while h : todo.size > 0 do
      let x := todo.back; todo := todo.pop
      if seen.contains x then continue
      seen := seen.insert x
      if frozenSet.contains x then deps := deps.insert x; continue
      if let some t := twinOf x then
        if t != s then deps := deps.insert t; twins := twins.insert t; continue
      unless isOurs x do continue
      if let some cx := env.find? x then todo := todo ++ usedConsts' cx
    let defs := (ci.type.getUsedConstants.filter fun c =>
      match modOf c with | some mc => (`Definitions).isPrefixOf mc | none => false).toList.eraseDups
    let arr (xs : List Name) := "[" ++ ",".intercalate (xs.map (jstr' ·.toString)) ++ "]"
    let sortN (ns : NameSet) := (ns.toList.map toString |>.toArray.qsort (· < ·)).toList.map String.toName
    nEdges := nEdges + deps.size
    out := out.push ("{" ++ s!"\"name\":{jstr' s.toString},\"namespace\":{jstr' s.getPrefix.toString}," ++
      s!"\"module\":{jstr' m.toString},\"deps\":{arr (sortN deps)},\"twins\":{arr (sortN twins)},\"defs\":{arr defs}" ++ "}")
  IO.FS.writeFile "dag/graph.jsonl" ("\n".intercalate out.toList ++ "\n")
  logInfo s!"graph: {frozen.size} frozen statements, {nEdges} direct edges"
