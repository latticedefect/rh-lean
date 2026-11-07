-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and real-zero approximant doors) :: RH.ConnectLeeYang.siteProd_realZeros
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean; laid out at the pin as module Plans.Nov01.Ruelle.RealZeroDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_siteProd_realZeros
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnectLeeYang

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- For the uncoupled Lee–Yang site product: if `c i ^ 2 ≤ 4` for all `i ∈ F`, `σ > 0` and `siteProd F c (exp (I σ t)) = 0`, then `t.im = 0`. Proof path: rh_of_siteProd_approximants (locally uniform convergence of squeezed site products to xiLine implies RH) — siteProd(e^{i sigma t}) has only real zeros. -/
@[blueprint "thm:rh-connectleeyang-siteprod-realzeros"]
theorem siteProd_realZeros {ι : Type*} [DecidableEq ι] (F : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ F, c i ^ 2 ≤ 4) {σ : ℝ} (hσ : 0 < σ) (t : ℂ)
    (ht : siteProd F c (Complex.exp (I * (σ : ℂ) * t)) = 0) : t.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_siteProd_realZeros.solution

end

end RH.ConnectLeeYang
