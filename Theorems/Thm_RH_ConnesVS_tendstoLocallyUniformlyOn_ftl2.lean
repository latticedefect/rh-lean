-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.tendstoLocallyUniformlyOn_ftl2
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_tendstoLocallyUniformlyOn_ftl2
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- If coefficient sequences x_n converge to ξ in ℓ², then the transforms Σ x_n(k) hk(z,k) converge locally uniformly to `ftl2 ξ` on `{Im z ≠ 0}`. -/
@[blueprint "thm:rh-connesvs-tendstolocallyuniformlyon-ftl2"]
theorem tendstoLocallyUniformlyOn_ftl2 (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (x : ℕ → ℤ → ℝ) (hx : ∀ n, Summable fun k => x n k ^ 2)
    (hlim : Tendsto (fun n => ∑' k, (x n k - ξ k) ^ 2) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n z => ∑' k, (x n k : ℂ) * hk z k) (ftl2 ξ) atTop
      {z : ℂ | z.im ≠ 0} := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_tendstoLocallyUniformlyOn_ftl2.solution

end

end RH.ConnesVS
