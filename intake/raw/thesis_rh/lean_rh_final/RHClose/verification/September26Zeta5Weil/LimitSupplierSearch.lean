import RHClose.verification.September26Zeta5Weil.CurrentProducerSearch
import RHClose.TwistedVFixedPairLimit
import Lean.Util.CollectAxioms

/- Search actual convergence conclusions, and the remaining older
certificate/pinning propositions, in the compiled imported environment. -/
open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let leafTargets := [
    "RiemannHypothesis.TheProof.WindowCertificate",
    "RiemannHypothesis.TheProof.WindowCertificate'",
    "RiemannHypothesis.StabilityBand.HeadCertificate",
    "RiemannHypothesis.PinningLemma.UniformPinningInput",
    "RiemannHypothesis.CombBound.TeethPinningInput",
    "RiemannHypothesis.PinningWire.ConnesDescent",
    "RiemannHypothesis.TowerLimitClosed.AtomicZeroSide",
    "RHClose.AnthropicFLTTraceAdapter.SecondMomentSupplier"]
  let fragments := ["clippedCoherentTrace", "clippedOrientationTrace",
    "eichlerNormSq", "primePowerWaveEnergy", "polyaWeightedEnergy",
    "positivePolyaCovariance", "goldenPrimeWaveDiscrepancy",
    "finiteResidual", "fullWeightedPrimeEnergy", "horizonOrientationEnergy",
    "coherentHorizonTraceSquare"]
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
      let body := conclusion info.type
      let payload := if body.isAppOfArity ``Nonempty 1 then body.appArg! else body
      let leaf := match payload.getAppFn.constName? with
        | some n => leafTargets.contains n.toString
        | none => false
      let relevantLimit := body.getAppFn.isConstOf ``Filter.Tendsto &&
        body.getUsedConstants.any (fun n => fragments.any (fun s => n.toString.endsWith s))
      if leaf || relevantLimit then
        logInfo m!"SUPPLIER {name}\nTYPE {info.type}"
        count := count + 1
  logInfo m!"COMPILED_SUPPLIER_SEARCH_COUNT {count}"

#print axioms RiemannHypothesis.TheProof.window_certificate_exists
#print axioms RiemannHypothesis.TheProof.window_certificate_exists'
#print axioms RHClose.TwistedVFixedPairLimit.twistedCuspEnergy_tendsto_fullPrime_of_fixedPairs_rank
