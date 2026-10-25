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
import OAI.Bridge.PhotonFrontAny
import OAI.Bridge.PhotonLevel
import OAI.Bridge.PhotonLevelBound
import OAI.Bridge.PhotonLevelSignal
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

open Lean Meta Elab Command

/-- transitive dependencies restricted to `OAI.` constants -/
partial def oaiDeps (env : Environment) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[n]
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | some ci =>
      for d in ci.getUsedConstantsAsSet.toList do
        if (`OAI).isPrefixOf d && !seen.contains d then stack := stack.push d
    | none => pure ()
  return seen

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut hits : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if (`OAI.Bridge).isPrefixOf n && !n.isInternal then
      let concl ← liftTermElabM <| forallTelescope ci.type fun _ b => pure b
      if concl.isConstOf ``RiemannHypothesis then hits := hits.push n
  hits := hits.qsort (·.toString < ·.toString)
  for n in hits do
    let ci := env.find? n |>.get!
    let deps := oaiDeps env n
    let mods := deps.toList.filterMap (fun d => env.getModuleIdxFor? d >>= fun i => env.header.moduleNames[i.toNat]?)
    let modSet := (mods.foldl (fun (s : NameSet) m => s.insert m) {}).toList.filter (fun m => (`OAI.Bridge).isPrefixOf m)
    let ax ← liftCoreM <| collectAxioms n
    let hyps ← liftTermElabM <| forallTelescope ci.type fun xs _ => do
      let mut out : Array String := #[]
      for x in xs do
        let t ← inferType x
        out := out.push (toString (← ppExpr t))
      pure out
    IO.println s!"=== {n}"
    IO.println s!"  axioms: {ax.toList}"
    IO.println s!"  Bridge modules used ({modSet.length}): {modSet.map toString}"
    for h in hyps do IO.println s!"  hyp: {h.take 220}"
