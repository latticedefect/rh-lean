-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Brandt167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang on the Brandt 167 graph) :: ClassicalRH.LeeYang.Brandt167.lee_yang_brandt167
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Brandt167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Brandt167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Brandt167_lee_yang_brandt167
import Definitions.Def_RH_Ruelle_Brandt167
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Brandt167

noncomputable section
open Complex RH.Ruelle.NSpinFull

/-- **Lee-Yang at Brandt167**: the Ising partition function of the symmetrized, normalized
    Brandt coupling `J167` is nonvanishing inside the polydisc at every temperature β > 0.
    This is `lee_yang_at_level_167` specialized to `J167`; `ruelle_core` is proved (AsanoLemma + edge induction, 2026-09-03), so this is pure trio
    (see `NSpinFull.lean`). -/
@[blueprint "thm:rh-ruelle-brandt167-lee-yang-brandt167"]
theorem lee_yang_brandt167 (β : ℝ) (hβ : 0 < β) (z : Fin 15 → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ 15 J167 β z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Brandt167_lee_yang_brandt167.solution

end

end RH.Ruelle.Brandt167
