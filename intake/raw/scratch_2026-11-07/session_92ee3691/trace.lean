import Solutions
import Theorems
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo : List Name := [`RH.riemann_hypothesis]
  let mut hits : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let cs := ci.type.getUsedConstants ++ (match ci with | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants | .opaqueInfo d => d.value.getUsedConstants | _ => #[])
    if cs.contains ``sorryAx then hits := hits.push n
    todo := cs.toList ++ todo
  IO.println s!"declarations using sorryAx directly: {hits} (of {seen.size} reached)"
