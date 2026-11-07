-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.tendstoLocallyUniformly_of_L1
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_tendstoLocallyUniformly_of_L1
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

open MeasureTheory in
/-- If continuous functions p_n on [0,1] converge in L1 to g, then their Fourier transforms converge locally uniformly on all of the complex plane to the transform of g. -/
@[blueprint "thm:rh-connesvs-tendstolocallyuniformly-of-l1"]
theorem tendstoLocallyUniformly_of_L1 (p : ℕ → ℝ → ℂ) (hp : ∀ n, Continuous (p n))
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 1)
    (hL1 : Tendsto (fun n => ∫ t in (0:ℝ)..1, ‖p n t - g t‖) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n => ftOn01 (p n)) (ftOn01 g) atTop Set.univ := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_tendstoLocallyUniformly_of_L1.solution

end

end RH.ConnesVS
