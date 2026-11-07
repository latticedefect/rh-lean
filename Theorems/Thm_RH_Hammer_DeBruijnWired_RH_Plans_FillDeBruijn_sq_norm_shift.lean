-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.sq_norm_shift
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_sq_norm_shift
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex

/-- The squared norm of $z+\mathrm{sgn}\cdot a\,i-r$ in real and imaginary coordinates. Proof path: rh_of_realRooted_near_zero (real-rootedness of H t at times t ≥ 0 arbitrarily close to 0 implies RH) — the endpoint of the flow chain: RealRooted 0 is equivalent to RH, and Λ_T ≤ 0 implies RH. -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-sq-norm-shift"]
theorem sq_norm_shift (z r : ℂ) (a : ℝ) (sgn : ℝ) :
    ‖z + (sgn * a : ℝ) * I - r‖ ^ 2 = (z.re - r.re) ^ 2 + (z.im + sgn * a - r.im) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_sq_norm_shift.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
