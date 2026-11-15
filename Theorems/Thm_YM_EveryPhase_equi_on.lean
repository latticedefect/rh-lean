-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: YM.EveryPhase.equi_on
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YM_EveryPhase_equi_on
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
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace YM.EveryPhase

noncomputable section
open Function Set Filter Metric
open scoped Topology
variable {α : Type*} {L : Filter α} {F : α → ℂ → ℂ} {U : Set ℂ} {x y : ℂ}

@[blueprint "thm:ym-everyphase-equi-on"]
lemma equi_on [L.NeBot] {g : ℂ → ℂ} (h : IsOpen U)
    (he : ∀ᶠ a in L, DifferentiableOn ℂ (F a) U)
    (hb : ∀ x∈U, boundedHere F L x) (hg : ∀ x∈U, Tendsto (fun a => F a x) L (𝓝 (g x))) :
    TendstoLocallyUniformlyOn F g L U := by p2m_exact_reverting @P2MW.S_YM_EveryPhase_equi_on.solution

end

end YM.EveryPhase
