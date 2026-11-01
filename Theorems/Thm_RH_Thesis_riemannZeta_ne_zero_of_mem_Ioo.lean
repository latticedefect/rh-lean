-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/RealZeros.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/RealZeros.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.riemannZeta_ne_zero_of_mem_Ioo
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/RealZeros.lean; laid out at the pin as module Plans.Nov01.RealZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_riemannZeta_ne_zero_of_mem_Ioo
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis

section
open Filter Topology Finset

/-- **The former missing bridge — CLOSED (2026-07-06, paired-series route)**: `ζ` has no zeros
on the real segment `(0,1)`. At `σ ∈ (0,1)`: `pairedEta σ = (1 − 2^{1−σ})·ζ(σ)`
(`pairedEta_eq_mul_zeta_of_mem_Ioo`, Stages 2–4) while `pairedEta σ` is the cast of a strictly
positive real sum (`pairedEta_ofReal` + `real_paired_tsum_pos`, Stage 1), so `ζ(σ) = 0` would
force `pairedEta σ = 0` — contradiction. (Historical note: the first pass staked this with the
eta route blocked on Mathlib's missing eta continuation — see the corpus-search section in the
module docstring; the paired series sidesteps that gap by absolute convergence.) -/
@[blueprint "thm:thesis-riemannzeta-ne-zero-of-mem-ioo"]
theorem riemannZeta_ne_zero_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_riemannZeta_ne_zero_of_mem_Ioo.solution

end

end RH.Thesis
