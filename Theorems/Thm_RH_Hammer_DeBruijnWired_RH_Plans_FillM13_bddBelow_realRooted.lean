-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.bddBelow_realRooted
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_bddBelow_realRooted
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Bounds.Defs

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya

/-- The set `{t | RealRooted t}` of real-rooted times is bounded below. Proof path: rh_of_realRooted_near_zero (real-rootedness of H t at times t ≥ 0 arbitrarily close to 0 implies RH) — the bridge from the thesis normalisation of H to the classical de Bruijn–Newman H. -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-fillm13-bddbelow-realrooted"]
theorem bddBelow_realRooted : BddBelow {t : ℝ | RealRooted t} := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_bddBelow_realRooted.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13
