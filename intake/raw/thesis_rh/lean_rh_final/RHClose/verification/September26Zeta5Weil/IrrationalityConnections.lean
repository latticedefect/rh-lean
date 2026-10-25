import RHClose.DependencyMap
import RHClose.Zeta5Application
import RHClose.Zeta5WeilTransfer
import RHClose.verification.September26Zeta5Weil.CurrentProducerSearch

-- Upstream proof dependencies of the actual application at the vacuum level.
#rhclose_deps 5 RHClose.Zeta5Application.photon167_and_archimedean_irrational
#print axioms RHClose.Zeta5Input.irrational_realZetaFive
#print axioms RHClose.Zeta5Application.photon167_and_archimedean_irrational
#print axioms RHClose.Zeta5Application.photon_archimedean_weight_five_weld
#print axioms RHClose.Zeta5WeilTransfer.weilForm_eq_zeta5_weight

-- Reverse, transitive proof-dependency query using the collector already
-- provided by the dependency-graph tooling. Imports alone do not count.
open Lean Batteries.Tactic in
set_option maxHeartbeats 4000000 in
run_cmd do
  let input := ``RHClose.Zeta5Input.irrational_realZetaFive
  let env ← getEnv
  let mut state := CollectDependents.mkState #[(input, true)] false
  let mut count := 0
  for (name, _) in env.constants.toList do
    let s := name.toString
    if s.startsWith "RHClose." || s.startsWith "RiemannHypothesis." ||
        s.startsWith "ClassicalRH." then
      let (usesInput, next) := (CollectDependents.collect name).run env |>.run state
      state := next
      if usesInput then
        logInfo m!"USES_ZETA5_IRRATIONALITY {name}"
        count := count + 1
  logInfo m!"IRRATIONALITY_DEPENDENT_COUNT {count}"
