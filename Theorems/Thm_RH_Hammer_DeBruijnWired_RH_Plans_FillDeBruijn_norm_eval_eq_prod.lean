-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.norm_eval_eq_prod
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_norm_eval_eq_prod
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex

/-- `‖Q.eval z‖ = ‖Q.leadingCoeff‖ * ∏ ‖z - r‖` over the roots `r` of `Q`. Proof path: rh_of_realRooted_near_zero (real-rootedness of H t at times t ≥ 0 arbitrarily close to 0 implies RH) — polynomial case of the strip argument: a cosine step shrinks the imaginary strip. -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-norm-eval-eq-prod"]
theorem norm_eval_eq_prod (Q : ℂ[X]) (z : ℂ) :
    ‖Q.eval z‖ = ‖Q.leadingCoeff‖ * (Q.roots.map (fun r => ‖z - r‖)).prod := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_norm_eval_eq_prod.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
