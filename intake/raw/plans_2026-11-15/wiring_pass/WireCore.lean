/-
WireCore — for a door `D : (hyps) → RH`, which sealed theorems prove or reduce one of its hypotheses.
For each hypothesis `H` of `D`: the binders of `H` are introduced (our own named predicates are unfolded at the head, `¬` and `≠`
are not), giving local hypotheses and a body. A theorem `T` matches when one of its outcomes (its conclusion with our predicates
unfolded, either side of an `↔`, a conjunct) unifies with that body at instance transparency. What `T` still needs after the
local hypotheses of `H` are used is its residual: `D` applied to `T` is then a door whose hypothesis is that residual.
-/
import Lean
open Lean Meta

namespace Wire

/-- Unfold the head while it is one of our own definitions (a named predicate); the names unfolded are added to `seen`. -/
partial def unfoldOurs (ours : Name → Bool) (e : Expr) (seen : NameSet) : MetaM (Expr × NameSet) := do
  let e ← instantiateMVars e
  match e.getAppFn with
  | .const c _ =>
    if ours c then
      match ← unfoldDefinition? e with
      | some e' => unfoldOurs ours e'.headBeta (seen.insert c)
      | none => return (e, seen)
    else return (e, seen)
  | _ => return (e, seen)

/-- Introduce every binder of `e` as a local hypothesis (unfolding our own predicates at the head), then run `k` on the
local hypotheses, the body and the predicates unfolded on the way. -/
partial def introOurs (ours : Name → Bool) (e : Expr) (k : Array Expr → Expr → NameSet → MetaM (Array String))
    (acc : Array Expr := #[]) (seen : NameSet := {}) : MetaM (Array String) := do
  let (e, seen) ← unfoldOurs ours e seen
  if e.isForall then
    forallBoundedTelescope e (some 1) fun xs b => introOurs ours b k (acc ++ xs) seen
  else k acc e seen

/-- What a statement gives: its conclusion (binders as metavariables, our predicates unfolded at the head), and from an `↔`
each side (needing the other), from a conjunction each conjunct. Each outcome: the target, the metavariables made on the way,
what else it needs, the predicates unfolded on the way. -/
partial def outcomes (ours : Name → Bool) (t : Expr) (ms : Array Expr) (needs : Array Expr) (seen : NameSet) :
    MetaM (Array (Expr × Array Expr × Array Expr × NameSet)) := do
  let (t, seen) ← unfoldOurs ours t seen
  if t.isForall then
    let (m, _, b) ← forallMetaBoundedTelescope t 1
    outcomes ours b (ms ++ m) needs seen
  else
    let mut out := #[(t, ms, needs, seen)]
    if let some (a, b) := t.iff? then
      out := out ++ (← outcomes ours b ms (needs.push a) seen) ++ (← outcomes ours a ms (needs.push b) seen)
    else if let some (a, b) := t.and? then
      out := out ++ (← outcomes ours a ms needs seen) ++ (← outcomes ours b ms needs seen)
    return out

/-- The constants of `e` that carry content: our own, and the anchors. -/
def content (keep : Name → Bool) (e : Expr) : NameSet :=
  e.getUsedConstants.foldl (fun s c => if keep c then s.insert c else s) {}

def subsetOf (a b : NameSet) : Bool := a.toList.all b.contains
def meets (a b : NameSet) : Bool := a.toList.any b.contains
def union (a b : NameSet) : NameSet := b.toList.foldl (fun s c => s.insert c) a

def oneLine (s : String) : String := s.map fun c => if c == '\n' || c == '\t' then ' ' else c

/-- Per theorem, for each outcome: its head constant, the content of its final form, and all its content (with the
predicates unfolded on the way). -/
def preOf (ours keep : Name → Bool) (T : Name) : MetaM (Array (Option Name × NameSet × NameSet)) :=
  withoutModifyingState do
    try
      let ci ← getConstInfo T
      let os ← outcomes ours ci.type #[] #[] {}
      return os.map fun (t, _, _, seen) => (t.getAppFn.constName?, content keep t, union (content keep t) seen)
    catch _ => return #[]

/-- The matches of one door: lines `door ⟶ index ⟶ binder ⟶ theorem ⟶ outcome ⟶ residual count ⟶ residuals`. -/
def scanDoor (ours keep : Name → Bool) (pre : Array (Name × Array (Option Name × NameSet × NameSet))) (D : Name) :
    MetaM (Array String) := do
  let ci ← getConstInfo D
  forallTelescope ci.type fun xs _ => do
    let mut out : Array String := #[]
    let mut idx := 0
    for x in xs do
      idx := idx + 1
      let H ← inferType x
      unless ← isProp H do continue
      let bn := (← x.fvarId!.getDecl).userName
      let lines ← introOurs ours H fun ys B seenB => do
        let hB := B.getAppFn.constName?
        let cB := content keep B
        let aB := union cB seenB
        let mut acc : Array String := #[]
        for (T, cs) in pre do
          if T == D then continue
          let mut i := 0
          for (hd, cc, ca) in cs do
            let j := i
            i := i + 1
            unless hd == hB && subsetOf cc cB && meets ca aB do continue
            let r ← withoutModifyingState do
              try
                let tci ← getConstInfo T
                let os ← outcomes ours tci.type #[] #[] {}
                let some (tgt, ms, needs, _) := os[j]? | return none
                unless ← withTransparency .instances (isDefEq tgt B) do return none
                for m in ms do
                  let m' ← instantiateMVars m
                  if m'.isMVar then
                    let ty ← instantiateMVars (← inferType m')
                    if ← isProp ty then
                      for y in ys do
                        if !(← m'.mvarId!.isAssigned) then
                          if ← withTransparency .instances (isDefEq ty (← inferType y)) then
                            m'.mvarId!.assign y
                let mut res : Array String := #[]
                for m in ms do
                  let m' ← instantiateMVars m
                  if m'.isMVar then
                    res := res.push (oneLine (toString (← ppExpr (← instantiateMVars (← inferType m')))))
                for n in needs do
                  res := res.push ("↔ " ++ oneLine (toString (← ppExpr (← instantiateMVars n))))
                return some res
              catch _ => return none
            if let some res := r then
              acc := acc.push s!"{D}\t{idx}\t{bn}\t{T}\t{j}\t{res.size}\t{" ;; ".intercalate res.toList}"
        return acc
      out := out ++ lines
    return out

end Wire
