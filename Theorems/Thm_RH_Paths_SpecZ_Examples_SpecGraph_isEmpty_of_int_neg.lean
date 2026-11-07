-- GENERATED statement from intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean@08df6aaa (whole file; commit 08df6aaa, SpecGraph sanity examples) :: RH.Paths.SpecZ.Examples.SpecGraph.isEmpty_of_int_neg
-- (intake copy intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean; laid out at the pin as module Plans.Nov01.SpecGraphExamples = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_SpecZ_Examples_SpecGraph_isEmpty_of_int_neg
import Definitions.Def_RH_DoorsMisc_SpecGraphExamples
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.IsEmpty.Defs

namespace RH.Paths.SpecZ.Examples

section
open Matrix

/-- If an integer vector v orthogonal to an integer vector cz has v·Av < 0 for an integer matrix A, there is no SpecGraph object for the real casts of (A, cz). Proof path: rh_of_hodgeRealisation (a Hodge realisation implies RH) — the finite-graph examples of the graph specification (the Ramanujan graph at 167 and one K4 satisfy it; two copies of K4 and a bound-1 variant do not), where the specification is equivalent to photon-free positivity of a finite form. -/
@[blueprint "thm:rh-paths-specz-examples-specgraph-isempty-of-int-neg"]
theorem SpecGraph.isEmpty_of_int_neg {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (cz v : n → ℤ) (hc : cz ⬝ᵥ v = 0) (hneg : v ⬝ᵥ (A *ᵥ v) < 0) :
    IsEmpty (SpecGraph (A.map (Int.cast : ℤ → ℝ)) (fun i => (cz i : ℝ))) := by p2m_exact_reverting @P2MW.S_RH_Paths_SpecZ_Examples_SpecGraph_isEmpty_of_int_neg.solution

end

end RH.Paths.SpecZ.Examples
