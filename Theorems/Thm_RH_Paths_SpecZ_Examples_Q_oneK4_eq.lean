-- GENERATED statement from intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean@08df6aaa (whole file; commit 08df6aaa, SpecGraph sanity examples) :: RH.Paths.SpecZ.Examples.Q_oneK4_eq
-- (intake copy intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean; laid out at the pin as module Plans.Nov01.SpecGraphExamples = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_SpecZ_Examples_Q_oneK4_eq
import Definitions.Def_RH_DoorsMisc_SpecGraphExamples
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Defs

namespace RH.Paths.SpecZ.Examples

section
open Matrix

/-- `Q_oneK4` is the integer matrix with 5 on the diagonal and -2 elsewhere. Proof path: rh_of_hodgeRealisation (a Hodge realisation implies RH) — the finite-graph examples of the graph specification (the Ramanujan graph at 167 and one K4 satisfy it; two copies of K4 and a bound-1 variant do not), where the specification is equivalent to photon-free positivity of a finite form. -/
@[blueprint "thm:rh-paths-specz-examples-q-onek4-eq"]
theorem Q_oneK4_eq : Q_oneK4 = !![5, -2, -2, -2; -2, 5, -2, -2; -2, -2, 5, -2; -2, -2, -2, 5] := by p2m_exact_reverting @P2MW.S_RH_Paths_SpecZ_Examples_Q_oneK4_eq.solution

end

end RH.Paths.SpecZ.Examples
