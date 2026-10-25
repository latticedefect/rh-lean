import RHClose.ClippedGlobalClose
import RHClose.GoldenWindowAdapter
import RHClose.BanachResidualClosure
import RHClose.ThreeColorHalfClose
import RHClose.FlankCrossSign
import RHClose.verification.September21PeterssonTarget
import RiemannHypothesis.Close
import Lean.Util.CollectAxioms

/-!
Compiled-type search across the selected current closing cones. This does
not import the umbrella/Gate or rebuild dependencies. Matching constructors
and conditional suppliers are printed with all their arguments intact.
-/

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let targets := [
    "RiemannHypothesis.StabilityHypothesis",
    "RiemannHypothesis.RiemannHypothesis",
    "RiemannHypothesis.NormIdentityExists",
    "RiemannHypothesis.Transport.TransportHypothesis",
    "ClassicalRH.KestenMcKay.EichlerSelbergHypothesis",
    "RHClose.ArchDominance.ArchDominatesComb",
    "RHClose.PolyaSpectralGap.SharpGap",
    "RHClose.PolyaWeightedIdentity.PolyaGap",
    "RHClose.Verification.PeterssonTarget.PeterssonDominance",
    "RHClose.ClippedGlobalClose.ClippedCompleteWaveLimits",
    "RHClose.GoldenDiagonalPencil.GoldenWindowLiftEstimates",
    "RHClose.GoldenHorizonTraceClose.GoldenHorizonSecondMomentLimits",
    "RHClose.ThreeColorHalfClose.ThreeColorHorizonLimits",
    "RHClose.ThreeColorHalfClose.AsymptoticThreeColorHorizonLimits",
    "RiemannHypothesis.TheClose.StepClosure",
    "RHClose.FlankCrossSign.StepClosureSign",
    "RHClose.InvoluteQToP.GoldenPrimeWaveResidualMatch",
    "RHClose.BanachResidualClosure.GoldenPrimeWaveBanachMatch",
    "RHClose.BanachResidualClosure.GoldenPrimeWaveFixedPointMatch",
    "RHClose.BanachResidualClosure.GoldenPrimeWaveRicciScalingMatch"]
  let env ← getEnv
  let rec conclusion (e : Expr) : Expr :=
    match e with
    | .forallE _ _ body _ => conclusion body
    | .mdata _ body => conclusion body
    | _ => e
  let mut count := 0
  for (name, info) in env.constants.toList do
    let root := name.toString
    if root.startsWith "RHClose." || root.startsWith "RiemannHypothesis." ||
        root.startsWith "ClassicalRH." then
      if let some result := (conclusion info.type).getAppFn.constName? then
        if targets.contains result.toString then
          logInfo m!"CANDIDATE {name}\nTYPE {info.type}"
          if !info.type.isForall then
            let axioms ← collectAxioms name
            logInfo m!"CLOSED_CANDIDATE_AXIOMS {name}: {axioms}"
          count := count + 1
  logInfo m!"COMPILED_CONCLUSION_SEARCH_COUNT {count}"
