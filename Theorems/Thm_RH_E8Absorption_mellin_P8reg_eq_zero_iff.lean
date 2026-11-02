-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/E8Absorption.lean@8931fbe1 (whole file; commit 8931fbe1, the E8 absorption spectrum; the one owner of the weight-generic theta/Mellin machinery) :: RH.Plans.E8Absorption.mellin_P8reg_eq_zero_iff
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Absorption.lean; laid out at the pin as module Plans.Nov02.E8Absorption = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_E8Absorption_mellin_P8reg_eq_zero_iff
import Definitions.Def_RH_E8Absorption
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **Step 3, absorption statement.** In the strip, the regularised Mellin spectrum of `P₈` vanishes exactly where
the continued Epstein–theta transform `Λ_{E8}(s/2)` does. -/
@[blueprint "thm:rh-e8absorption-mellin-p8reg-eq-zero-iff"]
theorem mellin_P8reg_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) :
    mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0 ↔ E8FE.Λ (s / 2) = 0 := by p2m_exact_reverting @P2MW.S_RH_E8Absorption_mellin_P8reg_eq_zero_iff.solution

end

end RH.E8Absorption
