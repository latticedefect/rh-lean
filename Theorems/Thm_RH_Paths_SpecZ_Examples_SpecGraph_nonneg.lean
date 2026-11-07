-- GENERATED statement from intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean@08df6aaa (whole file; commit 08df6aaa, SpecGraph sanity examples) :: RH.Paths.SpecZ.Examples.SpecGraph.nonneg
-- (intake copy intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean; laid out at the pin as module Plans.Nov01.SpecGraphExamples = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_SpecZ_Examples_SpecGraph_nonneg
import Definitions.Def_RH_DoorsMisc_SpecGraphExamples
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Paths.SpecZ.Examples

section
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} {c : n → ℝ}

/-- A SpecGraph object for (Q, c) makes the form v·Qv nonnegative for all v orthogonal to c. Proof path: rh_of_hodgeRealisation (a Hodge realisation implies RH) — the finite-graph examples of the graph specification (the Ramanujan graph at 167 and one K4 satisfy it; two copies of K4 and a bound-1 variant do not), where the specification is equivalent to photon-free positivity of a finite form. -/
@[blueprint "thm:rh-paths-specz-examples-specgraph-nonneg"]
theorem SpecGraph.nonneg (S : SpecGraph Q c) (v : n → ℝ) (hv : c ⬝ᵥ v = 0) : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by p2m_exact_reverting @P2MW.S_RH_Paths_SpecZ_Examples_SpecGraph_nonneg.solution

end

end RH.Paths.SpecZ.Examples
