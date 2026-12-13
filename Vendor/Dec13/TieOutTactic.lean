-- VENDORED from intake/raw/plans_2026-12-13/rh_tie_out/TieOutTactic.lean@2d13b6646 (whole file; commit 2d13b6646, the tie_out tactic: one side of an equivalence matched against statements already derived from RH): the module laid out at Gate A as Plans.Dec13.TieOutTactic, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit65. Do not edit; regenerate.
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Rify

open Lean Meta Elab

/-!
# TieOutTactic — prove a statement from known ones, through an equivalence of the record

`tie_out c using e₁, …, eₖ` closes a goal `∀ xs, a` (or `∀ xs, b`) from the equivalence `c : ∀ xs, a ↔ b` and proofs
`eᵢ`: the other side of `c` is matched against the statements of the `eᵢ` (up to instances; a definition at the head read
unfolded; the leading binders of `eᵢ`'s statement instantiated by the match; a conjunction side by side; an existential by a
witness the match fixes; the goal's own binders introduced first when needed), and a Prop binder of `eᵢ` the match leaves
open is discharged from the local context (`assumption`, `omega`, `norm_num`, `positivity`, `linarith`, `rify; linarith`, an
anonymous constructor of hypotheses). `tie_out using e₁, …` proves the goal itself from the `eᵢ` the same way. The proof is
an ordinary term, checked by the kernel.
-/

namespace RH.TieOutTac

/-- A statement known from a base: `proof : base → stmt`, closed terms. `grh`: the base is `EveryCharacter`. -/
structure Known where
  stmt  : Expr
  proof : Expr
  grh   : Bool
  via   : Name
  /-- universe parameters of `stmt` and `proof`, instantiated afresh at each use -/
  lps   : List Name := []
  /-- the theorem `proof` is (anonymous for a base) -/
  decl  : Name := .anonymous

/-- Number of leading syntactic `∀` binders. -/
def arity : Expr → Nat
  | .forallE _ _ b _ => arity b + 1
  | .mdata _ e => arity e
  | _ => 0

/-- A cheap key for the head of a statement: constant and arity, `∀`, or a wildcard. -/
def headKey (e : Expr) : String :=
  match e.consumeMData.getAppFn with
  | .const n _ => n.toString ++ "/" ++ toString e.consumeMData.getAppNumArgs
  | .forallE .. => "∀"
  | _ => "*"

def keyMatch (a b : String) : Bool := a == b || a == "*" || b == "*"

/-- The body of `e` after `j` syntactic binders (loose bound variables left in place), for its head key. -/
def bodyAfter : Nat → Expr → Expr
  | j+1, .forallE _ _ b _ => bodyAfter j b
  | j, .mdata _ e => bodyAfter j e
  | _, e => e

/-- `e` and its unfoldings at the head (a Prop-valued definition such as `RH.Hub.Leaf`), up to four. -/
def unfoldings (e : Expr) : MetaM (Array Expr) := do
  let mut out := #[e]
  let mut cur := e
  for _ in [0:4] do
    match ← unfoldDefinition? cur with
    | some e' => cur := e'.headBeta; out := out.push cur
    | none => break
  return out

/-- Discharge a Prop goal from its local context. -/
def discharge (g : MVarId) : MetaM Bool := do
  let tacs : Array (TSyntax `tactic) := #[← `(tactic| assumption), ← `(tactic| omega), ← `(tactic| norm_num),
    ← `(tactic| positivity), ← `(tactic| linarith), ← `(tactic| (rify at *; linarith)),
    ← `(tactic| exact ⟨‹_›, ‹_›⟩), ← `(tactic| exact ⟨‹_›, ‹_›, ‹_›⟩), ← `(tactic| exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩)]
  for tac in tacs do
    let s ← saveState
    try
      -- errors throw (no error recovery), and a proof with an elaboration hole is refused
      let gs ← Term.TermElabM.run' (Term.withoutErrToSorry (Tactic.run g (Tactic.evalTactic tac)))
      if gs.isEmpty && !(← instantiateMVars (mkMVar g)).hasSorry then return true
      s.restore
    catch _ => s.restore
  return false

/-- Run `x` within its own budget of `n` thousand heartbeats; running out, or any error, counts as no result (the state
is restored). -/
def budgeted {α : Type} (n : Nat) (x : MetaM (Option α)) : MetaM (Option α) := do
  let s ← saveState
  -- `tryCatchRuntimeEx`: a heartbeat timeout is a runtime exception, which plain `try … catch` passes on
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) x)
    (fun _ => do s.restore; return none)

/-- Prove `goal` from the known statement `k`, given `hk : base of k`: open `j` leading binders of `k.stmt` as
metavariables (`j = 0, 1, …`), match the body with `goal` up to instances; left-over Prop binders are discharged. -/
def matchKnown (hk : Expr) (k : Known) (mkGoal : MetaM (Expr × Array Expr)) : MetaM (Option (Expr × Array Expr)) := do
  for j in [0:arity k.stmt + 1] do
    let r? ← budgeted 50000 <| withNewMCtxDepth do
      -- the goal, with its witnesses (metavariables the match must fix) at this depth
      let (goal, ws) ← mkGoal
      unless keyMatch (headKey (bodyAfter j k.stmt)) (headKey goal) do return none
      let ls ← k.lps.mapM fun _ => mkFreshLevelMVar
      let stmt := k.stmt.instantiateLevelParams k.lps ls
      let proof := k.proof.instantiateLevelParams k.lps ls
      let (ms, _, body) ← forallMetaTelescopeReducing stmt (some j)
      unless ← withTransparency .instances (isDefEq body goal) do return none
      -- every non-Prop binder must be fixed by the match
      for m in ms do
        let m ← instantiateMVars m
        if m.isMVar && !(← isProp (← inferType m)) then return none
      for m in ms do
        let m ← instantiateMVars m
        if m.isMVar then
          unless ← discharge m.mvarId! do return none
      let ms ← ms.mapM instantiateMVars
      let ws ← ws.mapM instantiateMVars
      if ms.any (·.hasExprMVar) || ws.any (·.hasExprMVar) then return none
      let pf := (← instantiateMVars (mkAppN (mkApp proof hk) ms)).headBeta
      if pf.hasLevelMVar then return none
      return some (pf, ws)
    if let some p := r? then return some p
  return none

def fromKnown (hk : Expr) (k : Known) (goal : Expr) : MetaM (Option Expr) := do
  return (← matchKnown hk k (pure (goal, #[]))).map (·.1)

/-- `∃ w : α, p w` from a known statement that proves `p w` for a witness `w` the match fixes. -/
def fromKnownEx (hk : Expr) (k : Known) (α p : Expr) : MetaM (Option Expr) := do
  let some (pf, ws) ← matchKnown hk k (do
      let w ← mkFreshExprMVar α
      return ((mkApp p w).headBeta, #[w])) | return none
  let u ← getLevel α
  return some (mkApp4 (mkConst ``Exists.intro [u]) α p ws[0]! pf)

/-- Try every known statement usable under the base `grh` (an RH-known under the GRH base goes through
`RH.AlpoClose.riemannHypothesis_of_everyCharacter`), against `goal` and its unfoldings. -/
def fromKnownsAux (grh : Bool) (hb : Expr) (ks : Array Known) : Nat → Expr → MetaM (Option (Expr × Known))
  | 0, _ => return none
  | fuel + 1, goal => do
    let gs ← unfoldings goal
    for g in gs do
      for k in ks do
        if k.grh && !grh then continue
        let hk := if grh && !k.grh then mkApp (mkConst `RH.AlpoClose.riemannHypothesis_of_everyCharacter) hb else hb
        if let some p ← fromKnown hk k g then return some (p, k)
    -- an existential: a witness fixed by matching a known statement
    for g in gs do
      let g := g.consumeMData
      if g.isAppOfArity ``Exists 2 then
        for k in ks do
          if k.grh && !grh then continue
          let hk := if grh && !k.grh then mkApp (mkConst `RH.AlpoClose.riemannHypothesis_of_everyCharacter) hb else hb
          if let some p ← fromKnownEx hk k (g.getArg! 0) (g.getArg! 1) then return some (p, k)
    -- a conjunction: each side
    for g in gs do
      let g := g.consumeMData
      if g.isAppOfArity ``And 2 then
        if let some (pa, ka) ← fromKnownsAux grh hb ks fuel (g.getArg! 0) then
          if let some (pb, _) ← fromKnownsAux grh hb ks fuel (g.getArg! 1) then
            return some (mkApp4 (mkConst ``And.intro) (g.getArg! 0) (g.getArg! 1) pa pb, ka)
    -- introduce the goal's binders and prove its body (the binders feed the discharger)
    for g in gs do
      if arity g == 0 then continue
      let r ← forallTelescope g fun ys body => do
        match ← fromKnownsAux grh hb ks fuel body with
        | some (p, k) => return some (← mkLambdaFVars ys p, k)
        | none => return none
      if r.isSome then return r
    return none

def fromKnowns (grh : Bool) (hb : Expr) (ks : Array Known) (goal : Expr) : MetaM (Option (Expr × Known)) :=
  fromKnownsAux grh hb ks 3 goal

/-- `tie_out c using e,…` and `tie_out using e,…` (see the module docstring). -/
syntax (name := tieOut) "tie_out" (ppSpace ident)? " using " term,+ : tactic

elab_rules : tactic
  | `(tactic| tie_out $[$c?]? using $ts,*) => Tactic.withMainContext do
    let g ← Tactic.getMainGoal
    let T ← instantiateMVars (← g.getType)
    let mut ks : Array Known := #[]
    for t in ts.getElems do
      let e ← instantiateMVars (← Tactic.elabTerm t none)
      let S ← instantiateMVars (← inferType e)
      for s in ← unfoldings S do
        ks := ks.push { stmt := s, proof := mkLambda `_ .default (mkConst ``True) e, grh := false, via := `using }
    let hb := mkConst ``True.intro
    let pf? ← match c? with
      | none => pure ((← fromKnowns false hb ks T).map (·.1))
      | some c => do
        let cn ← realizeGlobalConstNoOverloadWithInfo c
        let ci ← getConstInfo cn
        let n ← forallTelescope ci.type fun ys _ => pure ys.size
        let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
        let cT := ci.type.instantiateLevelParams ci.levelParams us
        forallBoundedTelescope T (some n) fun xs body => do
          if xs.size != n then return none
          let cb ← instantiateForall cT xs
          let cb := cb.consumeMData
          unless cb.isAppOfArity ``Iff 2 do return none
          let a := cb.getArg! 0
          let b := cb.getArg! 1
          let cx := mkAppN (mkConst cn us) xs
          if ← withTransparency .instances (isDefEq body a) then
            if let some (p, _) ← fromKnowns false hb ks b then
              return some (← mkLambdaFVars xs (mkAppN (mkConst ``Iff.mpr) #[a, b, cx, p]))
          if ← withTransparency .instances (isDefEq body b) then
            if let some (p, _) ← fromKnowns false hb ks a then
              return some (← mkLambdaFVars xs (mkAppN (mkConst ``Iff.mp) #[a, b, cx, p]))
          return none
    let some pf := pf? | throwError "tie_out: no match"
    let pf ← instantiateMVars pf
    if pf.hasExprMVar || pf.hasLevelMVar then throwError "tie_out: the match left a hole"
    unless ← isDefEq (← inferType pf) T do throwError "tie_out: the proof does not have the goal's type"
    g.assign pf
    Tactic.replaceMainGoal []

end RH.TieOutTac
