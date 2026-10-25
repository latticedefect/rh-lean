import OAI.Bridge.DescentBMotive
import OAI.Bridge.HalfChainMotive
import OAI.Bridge.DescentB.Detector.FinalAssemblyUnconditional
open Lean Meta Elab Command

def conclusionKind (b : Expr) : Option String :=
  if b.isConstOf ``RiemannHypothesis then some "RH"
  else if b.isAppOfArity ``Ne 3 && (b.getArg! 1).getAppFn.isConstOf ``riemannZeta then some "zeta≠0"
  else if b.isAppOfArity ``LE.le 4 && (b.getArg! 2).isConstOf ``OAI.SevenEighths.HeckeZeroSupremum.beta then
    some "beta≤"
  else none

def isBridgePred (env : Environment) (n : Name) : MetaM Bool := do
  if !(`OAI.Bridge).isPrefixOf n then return false
  match env.find? n with
  | some (.defnInfo d) => forallTelescope d.type fun _ b => pure b.isProp
  | _ => return false

/-- Sorry leaves below every constant reachable from `root`, memoized (iterative post-order). -/
def sorryLeaves (env : Environment) (root : Name) (memo : Std.HashMap Name (Array Name)) :
    Std.HashMap Name (Array Name) := Id.run do
  let mut memo := memo
  let mut stack : Array (Name × Bool) := #[(root, false)]
  while !stack.isEmpty do
    let (c, done) := stack.back!
    stack := stack.pop
    if memo.contains c then continue
    match env.find? c with
    | none => memo := memo.insert c #[]
    | some ci =>
      let deps := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      if done then
        let mut acc : Array Name := if deps.contains ``sorryAx then #[c] else #[]
        for d in deps do
          for l in memo.getD d #[] do
            if !acc.contains l then acc := acc.push l
        memo := memo.insert c acc
      else
        stack := stack.push (c, true)
        for d in deps do
          if !memo.contains d then stack := stack.push (d, false)
  return memo

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut memo : Std.HashMap Name (Array Name) := {}
  for n in [``OAI.Bridge.DescentBMotive.beta_le_descB, ``OAI.Bridge.HalfChainMotive.riemannHypothesis_half_motive,
      ``OAI.SevenEighths.ProbeFinalAssemblyUnconditional.zeta_nonzero_descB] do
    memo := sorryLeaves env n memo
    IO.println s!"== {n}"
    for l in memo.getD n #[] do IO.println s!"   {l}"
