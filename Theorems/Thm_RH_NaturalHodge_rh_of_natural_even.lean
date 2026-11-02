-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean@8931fbe1 (whole file except the chunks of the pasted duplicates (config spans); commit 8931fbe1, the natural Hodge realisation and the level-167 finite model) :: RH.Plans.NaturalHodge.rh_of_natural_even
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean; laid out at the pin as module Plans.Nov02.NaturalHodge = config preamble + lines 1-257, 261-907 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodge_rh_of_natural_even
import Definitions.Def_RH_NaturalHodge
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.NaturalHodge

section
open RH.Thesis MeasureTheory

/-- **The even-sector natural realisation proves RH.** The Hodge hypothesis needed by the sealed hub is only on `U g` for
photon-free windows `g`; such `U g` is `F`-fixed (`NatData.F_U_fix`) and `B`-orthogonal to `H`, so the even-sector half
suffices. The odd (Dirichlet) half of the Hodge hypothesis is NOT used. -/
@[blueprint "thm:rh-naturalhodge-rh-of-natural-even"]
theorem rh_of_natural_even (E : EvenNaturalRealisation) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_NaturalHodge_rh_of_natural_even.solution

end

end RH.NaturalHodge
