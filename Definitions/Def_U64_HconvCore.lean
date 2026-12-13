-- GENERATED definitions from intake/raw/plans_2026-11-21/hconv/HconvCore.lean@d15c74e78 (whole file; commit d15c74e78, plans 2026-11-21/hconv: HconvCore) :: RH.HconvCore.DeficitLimit
-- (intake copy intake/raw/plans_2026-11-21/hconv/HconvCore.lean; laid out at the pin as module Plans.Nov21.HconvCore = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Vendor.Whole.Nov19.BrandtLatch

namespace RH.HconvCore

noncomputable section
open Filter Topology RH.Thesis RH.BrandtLatch RH.BoundGivesHeat

/-- The convergence the deficit door asks for: forms nonnegative on the side conditions, converging to `ζ`'s deficit. -/
def DeficitLimit (q : ℕ) : Prop :=
  ∃ D : ℕ → ℝ → (ℝ → ℝ) → ℝ,
    (∀ k y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 → 0 ≤ D k y v) ∧
    (∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      Tendsto (fun k => D k y v) atTop (𝓝 (zetaDeficit q y v)))

end

end RH.HconvCore
