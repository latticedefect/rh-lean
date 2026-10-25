import Mathlib.NumberTheory.LSeries.RiemannZeta
import OAI.Bridge.Archimedean
import OAI.Bridge.Boundary0874
import OAI.Bridge.BowenLanford
import OAI.Bridge.CMLevels
import OAI.Bridge.CMShift
import OAI.Bridge.CMStrip
import OAI.Bridge.CMStripLevel
import OAI.Bridge.CMTower
import OAI.Bridge.CMWindow
import OAI.Bridge.Ceiling
import OAI.Bridge.Chirality
import OAI.Bridge.ConnectPhoton
import OAI.Bridge.Constant232
import OAI.Bridge.ContractHigh
import OAI.Bridge.ContractProbe
import OAI.Bridge.ContractSpine
import OAI.Bridge.CrossBlockPhoton
import OAI.Bridge.DeBruijnLadder
import OAI.Bridge.DualCancel
import OAI.Bridge.EndpointTheta
import OAI.Bridge.EulerClauseTheta
import OAI.Bridge.FieldWall
import OAI.Bridge.FifthFrequency
import OAI.Bridge.ForceHalf
import OAI.Bridge.Front
import OAI.Bridge.FrontStrip
import OAI.Bridge.GeneralRowNorm
import OAI.Bridge.GoldenEndpoint
import OAI.Bridge.GoldenPhase
import OAI.Bridge.GramPhotonSplit
import OAI.Bridge.GraphRH
import OAI.Bridge.HalfConnect
import OAI.Bridge.HalfFill
import OAI.Bridge.HilbertPolya
import OAI.Bridge.Hurwitz
import OAI.Bridge.JacobiTower
import OAI.Bridge.JoinUp
import OAI.Bridge.LeeYangPrimes
import OAI.Bridge.LevelTower
import OAI.Bridge.LongDualObstruction
import OAI.Bridge.LowContour
import OAI.Bridge.LowPhotonBound
import OAI.Bridge.LowPhotonCauchy
import OAI.Bridge.MotiveEuler
import OAI.Bridge.MotiveLocal
import OAI.Bridge.PaymentPhoton
import OAI.Bridge.PhotonCollective
import OAI.Bridge.PhotonContinuation
import OAI.Bridge.PhotonFrontAny
import OAI.Bridge.PhotonLevel
import OAI.Bridge.PhotonLevelBound
import OAI.Bridge.PhotonLevelCM
import OAI.Bridge.PhotonLevelSignal
import OAI.Bridge.PhotonLevelsRH
import OAI.Bridge.PhotonPrincipalSplit
import OAI.Bridge.PhotonRenorm
import OAI.Bridge.PhotonSector
import OAI.Bridge.PhotonSignal
import OAI.Bridge.PhotonTargetEta0
import OAI.Bridge.PhotonWallBox
import OAI.Bridge.PoleCheck
import OAI.Bridge.PrincipalPhoton
import OAI.Bridge.ProbeBraid
import OAI.Bridge.ProbeOnly
import OAI.Bridge.QuadraticSwing
import OAI.Bridge.RHTie
import OAI.Bridge.Socket
import OAI.Bridge.SplitWall
import OAI.Bridge.StrongFront
import OAI.Bridge.StrongFrontExp
import OAI.Bridge.SymmetricLevels
import OAI.Bridge.TailEventually
import OAI.Bridge.TailOpenAI
import OAI.Bridge.TeethContour
import OAI.Bridge.TeethFit
import OAI.Bridge.Throat
import OAI.Bridge.TowerProbe
import OAI.Bridge.WardGrassmann
import OAI.Bridge.WilsonPencil

open Lean Meta Elab Command

/-- Is `n` a Bridge-defined predicate (a def whose type ends in `Prop`)? -/
def isBridgeProp (env : Environment) (n : Name) : MetaM Bool := do
  if !(`OAI.Bridge).isPrefixOf n then return false
  match env.find? n with
  | some (.defnInfo d) => forallTelescope d.type fun _ b => pure b.isProp
  | _ => return false

/- For every Bridge-defined predicate `P`: every OAI theorem concluding `P …`, with its Prop hypotheses
(those whose own head is a Bridge predicate are marked `[OPEN P']`). -/
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut producers : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if !(`OAI).isPrefixOf n || n.isInternal then continue
    unless ci matches .thmInfo _ do continue
    let head? ← liftTermElabM <| forallTelescope ci.type fun _ b => pure b.getAppFn.constName?
    if let some h := head? then
      if ← liftTermElabM (isBridgeProp env h) then
        producers := producers.insert h ((producers.getD h #[]).push n)
  let keys := producers.toArray.map (·.1) |>.qsort (·.toString < ·.toString)
  for p in keys do
    IO.println s!"##### {p}"
    for n in (producers.getD p #[]).qsort (·.toString < ·.toString) do
      let ci := env.find? n |>.get!
      let hs ← liftTermElabM <| forallTelescope ci.type fun xs _ => do
        let mut out : Array String := #[]
        for x in xs do
          let t ← inferType x
          if (← isProp t) then
            let hd := t.getAppFn.constName?
            let tag ← match hd with
              | some h => do pure (if ← isBridgeProp env h then s!"[OPEN {h}] " else "")
              | none => pure ""
            out := out.push (tag ++ (toString (← ppExpr t)).take 160)
        pure out
      IO.println s!"  <- {n}"
      for h in hs do IO.println s!"       hyp: {h}"
