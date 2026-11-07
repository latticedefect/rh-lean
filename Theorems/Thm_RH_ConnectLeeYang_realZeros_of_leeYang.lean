-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and real-zero approximant doors) :: RH.ConnectLeeYang.realZeros_of_leeYang
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean; laid out at the pin as module Plans.Nov01.Ruelle.RealZeroDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_realZeros_of_leeYang
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Exponential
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

/-- Lee–Yang parametrisation: if $P$ has no zero in the open unit disc, its zero set is closed under $z\mapsto1/\bar z$, $\sigma>0$ and $c\ne0$, then every zero $t$ of $c\,P(e^{i\sigma t})$ is real. Proof path: rh_of_leeYang_ising_approximants (locally uniform convergence of centered ferromagnetic Ising partition functions to xiLine implies RH) and rh_of_siteProd_approximants (locally uniform convergence of squeezed site products to xiLine implies RH) — a Lee-Yang polynomial evaluated at e^{i sigma t} has only real zeros. -/
@[blueprint "thm:rh-connectleeyang-realzeros-of-leeyang"]
theorem realZeros_of_leeYang {P : ℂ → ℂ} {c : ℂ} {σ : ℝ} (hσ : 0 < σ) (hc : c ≠ 0)
    (hLY : ∀ z : ℂ, ‖z‖ < 1 → P z ≠ 0)
    (hSI : ∀ z : ℂ, z ≠ 0 → P z = 0 → P ((starRingEnd ℂ z)⁻¹) = 0)
    (t : ℂ) (ht : c * P (Complex.exp (I * (σ : ℂ) * t)) = 0) : t.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_realZeros_of_leeYang.solution

end

end RH.ConnectLeeYang
