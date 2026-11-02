-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean@8931fbe1 (whole file except the chunks of the pasted duplicates (config spans); commit 8931fbe1, the natural Hodge realisation and the level-167 finite model) :: RH.Plans.NaturalHodge.natural_iff_even_odd
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean; laid out at the pin as module Plans.Nov02.NaturalHodge = config preamble + lines 1-257, 261-907 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodge_natural_iff_even_odd
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory

/-- **A natural Hodge realisation is exactly an even one with the odd half.** -/
@[blueprint "thm:rh-naturalhodge-natural-iff-even-odd"]
theorem natural_iff_even_odd (R : NaturalHodgeRealisation) (x : ℝ) (hx : 1 < x) :
    HodgeHyp (R.B x) (R.H x) ↔
      (∀ D, R.nat.F x D = D → R.B x D (R.H x) = 0 → R.B x D D ≤ 0) ∧ (∀ D, R.nat.F x D = -D → R.B x D D ≤ 0) := by p2m_exact_reverting @P2MW.S_RH_NaturalHodge_natural_iff_even_odd.solution

end

end RH.NaturalHodge
