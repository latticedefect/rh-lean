-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: YM.EveryPhase.propagate_limit
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YM_EveryPhase_propagate_limit
import Definitions.Def_U63_VitaliLeeYang
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Notation
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace YM.EveryPhase

noncomputable section
open Function Set Filter Metric
open scoped Topology
variable {α : Type*} {L : Filter α} {F : α → ℂ → ℂ} {U : Set ℂ} {x y : ℂ}

@[blueprint "thm:ym-everyphase-propagate-limit"]
theorem propagate_limit {f : ℂ → ℂ} (h : IsOpen U) (hp : IsPreconnected U)
    (he : ∀ᶠ a in L, DifferentiableOn ℂ (F a) U) (hu : DifferentiableOn ℂ f U)
    (hb : ∀ x∈U, boundedHere F L x) (hx : x∈U)
    (hf : ∃ᶠ z in 𝓝[≠] x, z∈U ∧ Tendsto (fun a => F a z) L (𝓝 (f z))) (hy : y∈U) :
    Tendsto (fun a => F a y) L (𝓝 (f y)) := by p2m_exact_reverting @P2MW.S_YM_EveryPhase_propagate_limit.solution

end

end YM.EveryPhase
