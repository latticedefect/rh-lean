-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.nonneg_of_realRooted
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_nonneg_of_realRooted
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya

/-- If `RealRooted t` (every zero of `H t` is real) then `0 <= t`. Proof path: rh_of_realRooted_near_zero (real-rootedness of H t at times t ≥ 0 arbitrarily close to 0 implies RH) — real-rootedness of H t forces t ≥ 0, from the nonnegativity of the de Bruijn–Newman constant Λ. -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-fillm13-nonneg-of-realrooted"]
theorem nonneg_of_realRooted {t : ℝ} (h : RealRooted t) : 0 ≤ t := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_nonneg_of_realRooted.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13
