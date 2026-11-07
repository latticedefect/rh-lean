-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.pair_lt
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_pair_lt
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex

/-- For `a > 0`, `Im z > 0`, `(Im r)^2 < (Im z)^2 + a^2`: `‖z - a*I - r‖ * ‖z - a*I - conj r‖ < ‖z + a*I - r‖ * ‖z + a*I - conj r‖`. Proof path: rh_of_realRooted_near_zero (real-rootedness of H t at times t ≥ 0 arbitrarily close to 0 implies RH) — the endpoint of the flow chain: RealRooted 0 is equivalent to RH, and Λ_T ≤ 0 implies RH. -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-pair-lt"]
theorem pair_lt (z r : ℂ) (a : ℝ) (ha : 0 < a) (hY : 0 < z.im)
    (hr : r.im ^ 2 < z.im ^ 2 + a ^ 2) :
    ‖z - a * I - r‖ * ‖z - a * I - starRingEnd ℂ r‖
      < ‖z + a * I - r‖ * ‖z + a * I - starRingEnd ℂ r‖ := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_pair_lt.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
