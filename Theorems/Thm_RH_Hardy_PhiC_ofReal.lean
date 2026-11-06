-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.PhiC_ofReal
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_PhiC_ofReal
import Definitions.Def_RH_Hardy
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- On the real line `PhiC` is Pólya's series `Σ_{n ≥ 0} (2π²n⁴e^{9u/2} − 3πn²e^{5u/2}) e^{−πn²e^{2u}}`. -/
@[blueprint "thm:rh-hardy-phic-ofreal"]
theorem PhiC_ofReal (u : ℝ) :
    HasSum (fun n : ℕ => (((2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) * Real.exp (-(π * (n : ℝ) ^ 2 * Real.exp (2 * u))) : ℝ) : ℂ))
      (PhiC u) := by p2m_exact_reverting @P2MW.S_RH_Hardy_PhiC_ofReal.solution

end

end RH.Hardy
