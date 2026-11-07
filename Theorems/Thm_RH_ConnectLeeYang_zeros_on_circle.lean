-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and real-zero approximant doors) :: RH.ConnectLeeYang.zeros_on_circle
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean; laid out at the pin as module Plans.Nov01.Ruelle.RealZeroDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_zeros_on_circle
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnectLeeYang

section
open Complex Filter Topology

/-- If `P` has no zero in the open unit disc and `P z = 0` implies `P (1 / conj z) = 0` for `z ≠ 0`, then every zero of `P` has `‖z‖ = 1`. Proof path: rh_of_leeYang_approximants (Lee-Yang self-inversive approximants P_k(e^{i sigma_k t}) converging locally uniformly to xiLine imply RH) — zeros of a polynomial with no zeros in the unit disc and a self-inversive zero set lie on the unit circle. -/
@[blueprint "thm:rh-connectleeyang-zeros-on-circle"]
theorem zeros_on_circle {P : ℂ → ℂ}
    (hLY : ∀ z : ℂ, ‖z‖ < 1 → P z ≠ 0)
    (hSI : ∀ z : ℂ, z ≠ 0 → P z = 0 → P ((starRingEnd ℂ z)⁻¹) = 0)
    {z : ℂ} (hz : P z = 0) : ‖z‖ = 1 := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_zeros_on_circle.solution

end

end RH.ConnectLeeYang
