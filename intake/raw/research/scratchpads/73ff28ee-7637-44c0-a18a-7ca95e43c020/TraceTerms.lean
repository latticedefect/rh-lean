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
open Lean Meta Elab Command
def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `none
#eval show CommandElabM Unit from do
  let env ← getEnv
  let targets := [`OAI.Bridge.PhotonLevels.PhotonLevel, `OAI.Bridge.CMWindow.Level, `OAI.Bridge.CMWindow.LevelOf,
    `OAI.Bridge.CMStrip.StripLevel, `OAI.Bridge.PhotonSignal.PhotonSignalTower, `OAI.Bridge.PhotonSector.PhotonTower,
    `OAI.Bridge.PhotonRenorm.RenormalizedTower, `OAI.Bridge.SymmetricLevels.SymmetricLevelTower,
    `OAI.Bridge.HilbertPolya.Tower, `OAI.Bridge.HalfConnect.SignalTower, `OAI.Bridge.CMTower.Tower,
    `OAI.Bridge.PhotonLevels.PhotonTarget]
  for (n, ci) in env.constants.toList do
    if (`OAI).isPrefixOf n && !n.isInternal then
      match ci with
      | .defnInfo _ | .opaqueInfo _ =>
        let concl ← liftTermElabM <| forallTelescope ci.type fun _ b => whnfR b
        for t in targets do
          if concl.isAppOf t then
            let ax ← liftCoreM <| collectAxioms n
            IO.println s!"{t.components.getLast!} <- {n}  [{modOf env n}]  sorry={ax.contains ``sorryAx}"
      | _ => pure ()
