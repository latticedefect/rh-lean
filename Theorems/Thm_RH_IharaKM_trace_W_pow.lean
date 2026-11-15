-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.trace_W_pow
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_trace_W_pow
import Definitions.Def_U63_IharaKM
import Definitions.Def_U63_WilsonCycles
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- **Wilson loops.** `Tr(W^k)` is the sum, over the closed reduced paths of length `k`, of the traces of their Wilson
loops. This is the statement that joins the determinant side of `IharaKM` (`extended_ihara`, `gKM_det_eq_ihara`) to
loops on the graph. -/
@[blueprint "thm:rh-iharakm-trace-w-pow"]
theorem trace_W_pow (n : ℕ) : trace (W G X ^ (n + 1)) = loopSum G X n := by p2m_exact_reverting @P2MW.S_RH_IharaKM_trace_W_pow.solution

end

end RH.IharaKM
