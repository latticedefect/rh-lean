import Batteries.Tactic.PrintDependents

/-!
# RHClose dependency-map command

`#rhclose_deps d n₁ ... nₖ` asks the elaborated Lean environment for the
constants in each declaration's type and body.  It prints direct project
dependencies and a depth-`d` graph, recursively expanding only declarations in
the `RHClose` namespace.  `RiemannHypothesis` and `ClassicalRH` references are
kept as external leaves.
-/

open Lean Elab Command

namespace RHClose.DependencyMap

private def declarationConstants (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.axiomInfo v)  => v.type.getUsedConstants
  | some (.defnInfo v)   => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v)    => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.quotInfo _)   => #[]
  | some (.ctorInfo v)   => v.type.getUsedConstants
  | some (.recInfo v)    => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors
  | none                 => #[]

private def isProjectName (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "RHClose." ||
    s.startsWith "RiemannHypothesis." ||
    s.startsWith "ClassicalRH."

private def isRHCloseName (n : Name) : Bool :=
  n.toString.startsWith "RHClose."

private def directProjectDependencies (env : Environment) (n : Name) : Array Name :=
  (((declarationConstants env n).filter isProjectName).qsort Name.quickLt).toList.eraseDups.toArray

private structure GraphState where
  seen : NameSet := {}
  edges : Array (Name × Name) := #[]

private partial def visit (env : Environment) (depth : Nat) (n : Name)
    (st : GraphState) : GraphState :=
  if depth = 0 || st.seen.contains n then
    st
  else
    let deps := directProjectDependencies env n
    let st := { st with
      seen := st.seen.insert n
      edges := deps.foldl (fun es d => es.push (n, d)) st.edges }
    (deps.filter isRHCloseName).foldl (fun st d => visit env (depth - 1) d st) st

private def renderNames (xs : Array Name) : String :=
  String.intercalate ", " (xs.toList.map Name.toString)

syntax (name := rhcloseDeps) "#rhclose_deps " num ident+ : command
syntax (name := rhcloseTypeUsers) "#rhclose_type_users " ident+ : command

elab_rules : command
  | `(command| #rhclose_deps $depth:num $ids:ident*) => do
      let depth := depth.getNat
      let env ← getEnv
      let roots ← ids.mapM fun id =>
        liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      for root in roots do
        let deps := directProjectDependencies env root
        logInfo m!"ROOT {root}\n  -> {renderNames deps}"
        let graph := visit env depth root {}
        logInfo m!"GRAPH {root}: {graph.seen.size} declarations, {graph.edges.size} edges"
        logInfo "BEGIN_RHCLOSE_DOT"
        logInfo m!"digraph \"{root}\" \u007b"
        for (a, b) in graph.edges do
          logInfo m!"  \"{a}\" -> \"{b}\";"
        logInfo "}"
        logInfo "END_RHCLOSE_DOT"

elab_rules : command
  | `(command| #rhclose_type_users $ids:ident*) => do
      let env ← getEnv
      let needles ← ids.mapM fun id =>
        liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      for needle in needles do
        let mut users : Array Name := #[]
        for (n, ci) in env.constants.map₁ do
          if isRHCloseName n && ci.type.getUsedConstants.contains needle then
            users := users.push n
        for (n, ci) in env.constants.map₂ do
          if isRHCloseName n && ci.type.getUsedConstants.contains needle then
            users := users.push n
        users := users.qsort Name.quickLt
        logInfo m!"TYPE_USERS {needle} ({users.size})\n  {renderNames users}"

end RHClose.DependencyMap
