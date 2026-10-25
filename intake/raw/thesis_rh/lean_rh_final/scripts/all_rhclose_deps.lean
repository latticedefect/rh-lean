import RHClose
-- `RHClose.olean` may lag the source root during active work.  Import the
-- current frontier explicitly so this audit cannot silently omit it.
import RHClose.CompleteWaveTraceStitch
import RHClose.GoldenHorizonTraceClose
import RHClose.OctantGoldenBridge
import RHClose.OctantUniformQuotient
import RHClose.OctantMatchingEnergy
import RHClose.AlphaFullSpectrumAssembly
import RHClose.OctantCompleteWaveStitch
import RHClose.MetricCovariantGolden
import RHClose.OctantGoldenMetricStitch
import RHClose.FaceBrandtMetric167
import RHClose.GoldenMetricTraceTransport
import RHClose.SignedMetricCovariantGolden
import RHClose.GoldenHorizonVarianceQuadrature
import RHClose.GoldenHorizonCovarianceQuadrature
import RHClose.AnthropicFLTTraceAdapter
import RHClose.PhotonWardCentering
import RHClose.JacquetLanglandsAdelicLift
import RHClose.CanonicalHeckePacketTrace
import RHClose.CanonicalWickTrace
import RHClose.WickCovariance
import RHClose.ThreeColorHalfClose

/-!
# Complete RHClose declaration dependency dump

This is a read-only environment audit.  It emits one TSV row for every
elaborated declaration in the `RHClose` namespace, separating constants used
by the declaration's type from constants used by its proof/body.  The output
is consumed by `render_all_rhclose_deps.py`.
-/

open Lean

private def isRHClose (n : Name) : Bool :=
  n.toString.startsWith "RHClose."

private def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"

private def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).toString
  | none => "<current>"

private def valueConstants : ConstantInfo → Array Name
  | .defnInfo v => v.value.getUsedConstants
  | .thmInfo v => v.value.getUsedConstants
  | .opaqueInfo v => v.value.getUsedConstants
  | _ => #[]

private def joinNames (xs : Array Name) : String :=
  String.intercalate ";" <| (xs.filter isRHClose).qsort Name.quickLt |>.toList.eraseDups.map Name.toString

private def dumpAll : CoreM Unit := do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁ do
    if isRHClose n then names := names.push n
  for (n, _) in env.constants.map₂ do
    if isRHClose n then names := names.push n
  names := names.qsort Name.quickLt
  IO.println "kind\tname\tmodule\tusesSorry\tisRHTerminal\tproofDeps\ttypeDeps"
  for n in names do
    let some ci := env.find? n | continue
    let tdeps := ci.type.getUsedConstants
    let pdeps := valueConstants ci
    let usesSorry := tdeps.contains ``sorryAx || pdeps.contains ``sorryAx
    let isRHTerminal :=
      tdeps.contains ``RiemannHypothesis.RiemannHypothesis
    IO.println s!"{kindOf ci}\t{n}\t{moduleOf env n}\t{usesSorry}\t{isRHTerminal}\t{joinNames pdeps}\t{joinNames tdeps}"

#eval dumpAll
