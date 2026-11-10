-- GENERATED statement from intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean@9e6d9f73 (whole file; commit 9e6d9f73, the doors of the null-window, rung, photon and band results) :: RH.Connections.Wire.riemannHypothesis_of_xiZeros_re_le
-- (intake copy intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean; laid out at the pin as module Plans.Nov10.RouteDoors = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit60 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_Wire_riemannHypothesis_of_xiZeros_re_le
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Connections.Wire

section

/-- Mathlib's `RiemannHypothesis` if every zero `u` of `ξ` (`XiZeros`) has real part at most `2/4`. Proof path: rungMap_all_iff_rh — the zero-free half-plane `Re s > 2/4` is the rung map at `D = 2` (rungMap_iff_zeroFree). -/
@[blueprint "thm:rh-connections-wire-riemannhypothesis-of-xizeros-re-le"]
theorem riemannHypothesis_of_xiZeros_re_le (h : ∀ u : RH.Thesis.Xi.XiZeros, u.1.re ≤ 2 / 4) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_Wire_riemannHypothesis_of_xiZeros_re_le.solution

end

end RH.Connections.Wire
