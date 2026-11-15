-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: YM.EveryPhase.nearby
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YM_EveryPhase_nearby
import Definitions.Def_U63_VitaliLeeYang
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace YM.EveryPhase

noncomputable section
open Function Set Filter Metric
open scoped Topology
variable {α : Type*} {L : Filter α} {F : α → ℂ → ℂ} {U : Set ℂ} {x y : ℂ}

@[blueprint "thm:ym-everyphase-nearby"]
theorem nearby (h : IsOpen U) (he : ∀ᶠ a in L, DifferentiableOn ℂ (F a) U) (hx : x∈U)
    (hh : boundedHere F L x) : ∃ D : ℝ, 0<D ∧ ∃ T ∈ 𝓝 x, T ⊆ U ∧
    ∀ᶠ a in L, ∀ y ∈ T, dist (F a y) (F a x) ≤ D * dist y x := by p2m_exact_reverting @P2MW.S_YM_EveryPhase_nearby.solution

end

end YM.EveryPhase
