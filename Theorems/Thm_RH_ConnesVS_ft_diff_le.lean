-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.ft_diff_le
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_ft_diff_le
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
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
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

open MeasureTheory in
/-- For continuous `p` and interval-integrable `g` on `[0,1]`, `‖ftOn01 p z - ftOn01 g z‖ ≤ exp ‖z‖ * ∫₀¹ ‖p t - g t‖ dt`. -/
@[blueprint "thm:rh-connesvs-ft-diff-le"]
theorem ft_diff_le (p g : ℝ → ℂ) (hp : Continuous p)
    (hg : IntervalIntegrable g volume 0 1) (z : ℂ) :
    ‖ftOn01 p z - ftOn01 g z‖ ≤ Real.exp ‖z‖ * ∫ t in (0:ℝ)..1, ‖p t - g t‖ := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_ft_diff_le.solution

end

end RH.ConnesVS
