-- GENERATED statement from intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean@ccc75e8 (whole file; imports the sealed unit-23 vendored module Vendor.Nov01.Ramanujan167 as it is) :: RicciBrandt167.ricci_flow_tendsto_167
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.Ricci167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_RicciBrandt167_ricci_flow_tendsto_167
import Definitions.Def_RH_Thesis_RicciClip
import Definitions.Def_RH_Thesis_SpectralBridge
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.RicciBrandt167

section
open Matrix
open RH.Thesis.RicciClip RH.Thesis.SpectralBridge
open scoped InnerProductSpace

/-- The convergence form: the flow converges to a point of the photon line, geometrically. -/
@[blueprint "thm:thesis-riccibrandt167-ricci-flow-tendsto-167"]
theorem ricci_flow_tendsto_167 (dt : ℝ) (hdt0 : 0 < dt) (hdt : dt ≤ 1 / 18) (x : Vec 15) :
    ∃ c : ℝ, Filter.Tendsto (fun N => flowIter dt H167 N x) Filter.atTop (nhds (c • photonEuclid)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_RicciBrandt167_ricci_flow_tendsto_167.solution

end

end RH.Thesis.RicciBrandt167
