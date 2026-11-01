-- GENERATED statement from intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean@ccc75e8 (whole file; imports the sealed unit-23 vendored module Vendor.Nov01.Ramanujan167 as it is) :: RicciBrandt167.ricci_flow_gap_167
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.Ricci167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_RicciBrandt167_ricci_flow_gap_167
import Definitions.Def_RH_Thesis_RicciClip
import Definitions.Def_RH_Thesis_SpectralBridge
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.RicciBrandt167

section
open Matrix
open RH.Thesis.RicciClip RH.Thesis.SpectralBridge
open scoped InnerProductSpace

/-- **WIRE (b), the flow. The Ricci flow `x ↦ x - dt · H x` on the Brandt graph at 167 relaxes to the photon line at
rate at least `3 - 2√2`.** For every step `0 ≤ dt ≤ 1/18` and every start `x`, there is a scalar `c` with
`‖x_N - c · photon‖ ≤ (1 - dt (3 - 2√2))^N ‖x‖` for all `N`, where `x_N` is the `N`-fold iterate of the thesis' `RicciClip`
flow of `H = (3I - B) D`. (This is `RicciClip.flowIter_rate_gap` with its mass-gap hypothesis `hgap` discharged by the sealed
Ramanujan certificate, and `RicciClip.H167_ker_eq_span_photon` identifying the limit.) -/
@[blueprint "thm:thesis-riccibrandt167-ricci-flow-gap-167"]
theorem ricci_flow_gap_167 (dt : ℝ) (hdt0 : 0 ≤ dt) (hdt : dt ≤ 1 / 18) (x : Vec 15) :
    ∃ c : ℝ, ∀ N : ℕ,
      ‖flowIter dt H167 N x - c • photonEuclid‖ ≤ (1 - dt * (3 - 2 * Real.sqrt 2)) ^ N * ‖x‖ := by p2m_exact_reverting @P2MW.S_RH_Thesis_RicciBrandt167_ricci_flow_gap_167.solution

end

end RH.Thesis.RicciBrandt167
