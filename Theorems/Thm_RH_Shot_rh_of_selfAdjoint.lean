-- GENERATED statement from intake/raw/plans_2026-10-31/selfadjoint/RhOfSelfAdjoint.lean@bed3ee4 (namespace RH.Shot) :: RH.Shot.rh_of_selfAdjoint
-- (intake copy intake/raw/plans_2026-10-31/selfadjoint/RhOfSelfAdjoint.lean; laid out at the pin as module Plans.Oct31.RhOfSelfAdjoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit13 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_rh_of_selfAdjoint
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Shot

/-- The self-adjoint door with its real-axis hypothesis discharged by the sealed `riemannZeta_ne_zero_of_real`:
only `hsa` is left. -/
@[blueprint "thm:rh-shot-rh-of-selfadjoint"]
theorem rh_of_selfAdjoint
    (hsa : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0) : RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Shot_rh_of_selfAdjoint.solution

end RH.Shot
