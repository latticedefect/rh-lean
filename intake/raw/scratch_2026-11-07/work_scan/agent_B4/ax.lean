import Lean
import Scan.plans_2026_11_05.hammer.WidenTwo
import Scan.plans_2026_11_05.hammer.WidenTwoQ
import Scan.plans_2026_11_05.hammer.WidenTwoTail
import Scan.plans_2026_11_05.hammer.WidenCoreHammer
import Scan.plans_2026_11_05.hammer.WidenDilate
import Scan.plans_2026_11_05.hammer.WidenHammer
import Scan.plans_2026_11_05.hammer.WidenEps
import Scan.plans_2026_11_05.hammer.WidenKernelNoGo
import Scan.plans_2026_11_05.hammer.GalerkinStep
import Scan.plans_2026_11_05.hammer.ResonanceStrip
import Scan.plans_2026_11_05.hammer.StripCS
import Scan.plans_2026_11_03.widen_prime.WidenPrime
import Scan.plans_2026_11_03.door_widen.DoorWiden
import Scan.plans_2026_11_03.stitches.Stitches
import Scan.plans_2026_11_03.attack_thermal.ArchSplit
import Scan.plans_2026_11_01.ccfill.CCFill
import Scan.plans_2026_10_31.connes_consani.Main
import Scan.plans_2026_10_31.connes_consani.Open
import Scan.plans_2026_10_31.sonnet_grind.ArchFacts
import Scan.plans_2026_10_31.sonnet_grind.FourthMoment
import Scan.plans_2026_10_31.sonnet_grind.SquareWave
import Scan.plans_2026_10_31.sonnet_grind.Stitch
import Scan.plans_2026_10_31.sonnet_grind.Hurwitz
import Scan.plans_2026_10_30.window_doors.Lucas
open Lean Elab Command Meta

def mods : List Name := [
 `Scan.plans_2026_11_05.hammer.WidenTwo, `Scan.plans_2026_11_05.hammer.WidenTwoQ, `Scan.plans_2026_11_05.hammer.WidenTwoTail,
 `Scan.plans_2026_11_05.hammer.WidenCoreHammer, `Scan.plans_2026_11_05.hammer.WidenDilate, `Scan.plans_2026_11_05.hammer.WidenHammer,
 `Scan.plans_2026_11_05.hammer.WidenEps, `Scan.plans_2026_11_05.hammer.WidenKernelNoGo, `Scan.plans_2026_11_05.hammer.GalerkinStep,
 `Scan.plans_2026_11_05.hammer.ResonanceStrip, `Scan.plans_2026_11_05.hammer.StripCS, `Scan.plans_2026_11_03.widen_prime.WidenPrime,
 `Scan.plans_2026_11_03.door_widen.DoorWiden, `Scan.plans_2026_11_03.stitches.Stitches, `Scan.plans_2026_11_03.attack_thermal.ArchSplit,
 `Scan.plans_2026_11_01.ccfill.CCFill, `Scan.plans_2026_10_31.connes_consani.Main, `Scan.plans_2026_10_31.connes_consani.Open,
 `Scan.plans_2026_10_31.sonnet_grind.ArchFacts, `Scan.plans_2026_10_31.sonnet_grind.FourthMoment, `Scan.plans_2026_10_31.sonnet_grind.SquareWave,
 `Scan.plans_2026_10_31.sonnet_grind.Stitch, `Scan.plans_2026_10_31.sonnet_grind.Hurwitz, `Scan.plans_2026_10_30.window_doors.Lucas]

run_meta do
  let env ← getEnv
  for m in mods do
    let some idx := env.getModuleIdx? m | continue
    for (n, ci) in env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some idx then
        if n.isInternal || n.isImplementationDetail then continue
        match ci with
        | .thmInfo _ | .defnInfo _ | .axiomInfo _ | .opaqueInfo _ =>
          if n.toString.endsWith "eq_1" || (n.toString.splitOn ".eq_").length > 1 then continue
          let axs ← collectAxioms n
          let bad := axs.filter fun a => !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
          let kind := match ci with | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM" | _ => "opaque"
          IO.println s!"AX\t{m}\t{n}\t{kind}\t{bad.toList}"
        | _ => pure ()
