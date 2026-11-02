-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean@8931fbe1 (whole file except the chunks of the pasted duplicates (config spans); commit 8931fbe1, the natural Hodge realisation and the level-167 finite model) :: RH.Plans.NaturalHodge.finite167_even_hodge
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean; laid out at the pin as module Plans.Nov02.NaturalHodge = config preamble + lines 1-257, 261-907 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodge_finite167_even_hodge
import Definitions.Def_RH_NaturalHodge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.NaturalHodge

section
open RH.Thesis MeasureTheory

/-- **Level 167, even sector, explicitly**: the photon is `F`-fixed with positive square, and every `F`-fixed class
orthogonal to it has non-positive square. -/
@[blueprint "thm:rh-naturalhodge-finite167-even-hodge"]
theorem finite167_even_hodge :
    finite167.F finite167.H = finite167.H ∧ 0 < finite167.B finite167.H finite167.H ∧
      ∀ D, finite167.F D = D → finite167.B D finite167.H = 0 → finite167.B D D ≤ 0 := by p2m_exact_reverting @P2MW.S_RH_NaturalHodge_finite167_even_hodge.solution

end

end RH.NaturalHodge
