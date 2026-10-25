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
import OAI.NumberTheory.DirichletL.Nonvanishing
open Lean Meta Elab Command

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

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `none

#eval show CommandElabM Unit from do
  let env ← getEnv
  -- 1. OpenAI's final theorem: direct OAI dependencies, three levels
  let top := `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re
  IO.println s!"=== OpenAI final: {top}  [{modOf env top}]"
  let deps := oaiDeps env top
  let mods := (deps.toList.map (modOf env)).foldl (fun (s : NameSet) m => s.insert m) {}
  IO.println s!"  closure: {deps.size} OAI constants in {mods.size} modules; Bridge modules in closure: {(mods.toList.filter fun m => (`OAI.Bridge).isPrefixOf m).length}"
  let mut frontier : Array Name := #[top]
  for lvl in [1, 2, 3, 4, 5, 6] do
    let mut next : Array Name := #[]
    for c in frontier do
      match env.find? c with
      | some ci =>
        for d in ci.getUsedConstantsAsSet.toList do
          if (`OAI).isPrefixOf d && !d.isInternal then
            match env.find? d with
            | some (.thmInfo _) => next := next.push d
            | _ => pure ()
      | none => pure ()
    IO.println s!"  level {lvl}: {(next.toList.map fun d => s!"{d} [{modOf env d}]").take 6}"
    frontier := next.toList.take 4 |>.toArray
  -- 2. Bridge theorems concluding ζ ≠ 0, and which RH/ζ theorems pass through OpenAI's chain
  let markers := [`OAI.Bridge.ForceHalf.beta_le_of_probe_at, `OAI.SevenEighths.HeckeCommonProbe.beta_le_seven_eighths,
    `OAI.SevenEighths.ProbeFinalAssemblyUnconditional.detector_certified_bands]
  for (n, ci) in env.constants.toList do
    if (`OAI.Bridge).isPrefixOf n && !n.isInternal then
      let concl ← liftTermElabM <| forallTelescope ci.type fun _ b => pure b
      let isRH := concl.isConstOf ``RiemannHypothesis
      let isZeta := concl.isAppOfArity ``Ne 3 && (concl.getArg! 1).isAppOf ``riemannZeta
      if isRH || isZeta then
        let d := oaiDeps env n
        let via := markers.filter fun m => d.contains m
        let ax ← liftCoreM <| collectAxioms n
        let hasSorry := ax.contains ``sorryAx
        IO.println s!"CHAIN {if isRH then "RH  " else "ZETA"} {n} | sorry={hasSorry} | via={via.map fun m => m.components.getLast!}"
