-- GENERATED statement from intake/raw/plans_2026-12-17/qi_wire/QiWire.lean@d8efcb22f (whole file; commit d8efcb22f, the Q(i) ladder at levels 5 and 6 in the DAG) :: RH.QiWire.qk5_nonneg
-- (intake copy intake/raw/plans_2026-12-17/qi_wire/QiWire.lean; laid out at the pin as module Plans.Dec17.QiWire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit68 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiWire_qk5_nonneg
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_U63_LevelFive
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.QiWire

noncomputable section
open RH.Thesis

/-- Every window `g` of level 5 with zero pole moment has `0 ≤ QK5 g`. Proof path: the spectral side of
`RH.QiLevelFive.pfLevelK_five_iff`, read at the level-5 certificate. -/
@[blueprint "thm:rh-qiwire-qk5-nonneg"]
theorem qk5_nonneg : ∀ g : ℝ → ℝ, IsWindow 5 g → poleMoment g = 0 → 0 ≤ RH.QiLevelFive.QK5 g := by p2m_exact_reverting @P2MW.S_RH_QiWire_qk5_nonneg.solution

end

end RH.QiWire
