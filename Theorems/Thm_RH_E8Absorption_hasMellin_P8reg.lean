-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/E8Absorption.lean@8931fbe1 (whole file; commit 8931fbe1, the E8 absorption spectrum; the one owner of the weight-generic theta/Mellin machinery) :: RH.Plans.E8Absorption.hasMellin_P8reg
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Absorption.lean; laid out at the pin as module Plans.Nov02.E8Absorption = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_E8Absorption_hasMellin_P8reg
import Definitions.Def_RH_E8Absorption
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **Step 3, strip form.** For `0 < Re s < 8` the regularised state `P₈(u) − u^{-8}` has a convergent Mellin
transform equal to `Λ₈(s)`, the analytic continuation of the Epstein–Mellin expression across the critical strip. -/
@[blueprint "thm:rh-e8absorption-hasmellin-p8reg"]
theorem hasMellin_P8reg {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) :
    HasMellin (fun u => ((P8reg u : ℝ) : ℂ)) s (Λ8 s) := by p2m_exact_reverting @P2MW.S_RH_E8Absorption_hasMellin_P8reg.solution

end

end RH.E8Absorption
