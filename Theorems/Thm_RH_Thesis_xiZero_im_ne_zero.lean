-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/RealZeros.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/RealZeros.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.xiZero_im_ne_zero
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/RealZeros.lean; laid out at the pin as module Plans.Nov01.RealZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_xiZero_im_ne_zero
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis

section
open Filter Topology Finset

/-- **The `hγ`-killer.** A zero of `ξ` never sits on the real axis: if `ξ(ρ) = 0` then `ρ` is a
nontrivial zero of `ζ` (`Xi.xi_zero_iff`), i.e. `0 < ρ.re < 1` and `ζ(ρ) = 0`; if in addition
`ρ.im = 0` then `ρ = (ρ.re : ℂ)` is real with `ρ.re ∈ (0,1)`, contradicting
`riemannZeta_ne_zero_of_mem_Ioo`. Consumed by `Retirement.lean`'s domination socket. -/
@[blueprint "thm:thesis-xizero-im-ne-zero"]
theorem xiZero_im_ne_zero {ρ : ℂ} (hξ : Xi.xi ρ = 0) : ρ.im ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_xiZero_im_ne_zero.solution

end

end RH.Thesis
