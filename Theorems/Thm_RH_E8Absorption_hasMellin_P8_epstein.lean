-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/E8Absorption.lean@8931fbe1 (whole file; commit 8931fbe1, the E8 absorption spectrum; the one owner of the weight-generic theta/Mellin machinery) :: RH.Plans.E8Absorption.hasMellin_P8_epstein
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Absorption.lean; laid out at the pin as module Plans.Nov02.E8Absorption = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_E8Absorption_hasMellin_P8_epstein
import Definitions.Def_RH_E8Absorption
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

/-- **Step 1, in the `u`-variable.** For `Re s > 8`: the Mellin transform of the E8 absorption state is
`𝓜P₈(s) = ½ π^{-s/2} Γ(s/2) ∑_{v ≠ 0} Q(v)^{-s/2}`; the integral converges. -/
@[blueprint "thm:rh-e8absorption-hasmellin-p8-epstein"]
theorem hasMellin_P8_epstein {s : ℂ} (hs : 8 < s.re) :
    HasMellin (fun u => ((P8 u : ℝ) : ℂ)) s
      ((1 / 2 : ℂ) * ((π : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) * ZE8 (s / 2))) := by p2m_exact_reverting @P2MW.S_RH_E8Absorption_hasMellin_P8_epstein.solution

end

end RH.E8Absorption
