-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/RealZeros.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/RealZeros.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.exists_tendsto_alternating_harmonic_pos
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/RealZeros.lean; laid out at the pin as module Plans.Nov01.RealZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_exists_tendsto_alternating_harmonic_pos
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis

section
open Filter Topology Finset

/-- **Eta positivity, real and unconditional.** For real `σ > 0`, the alternating harmonic-type
series `Σ (-1)^i (i+1)^{-σ}` (the Dirichlet eta series, indexed from `n = i+1`) converges to a
limit that is strictly positive. This is the "half" of the classical eta-trick proof that
`ζ` has no real zeros in `(0,1)` which is fully reachable inside Mathlib today, via the
alternating-series toolkit `Antitone.tendsto_alternating_series_of_tendsto_zero` /
`Antitone.alternating_series_le_tendsto` (`Mathlib/Analysis/SpecificLimits/Normed.lean`).
The missing half — that this limit equals `(1 - 2^{1-σ}) · ζ(σ)` — is the complex-analytic
continuation gap documented above and staked at `riemannZeta_ne_zero_of_mem_Ioo`. -/
@[blueprint "thm:thesis-exists-tendsto-alternating-harmonic-pos"]
theorem exists_tendsto_alternating_harmonic_pos {σ : ℝ} (hσ : 0 < σ) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ range n, (-1 : ℝ) ^ i * ((i : ℝ) + 1) ^ (-σ))
        atTop (𝓝 l) ∧ 0 < l := by p2m_exact_reverting @P2MW.S_RH_Thesis_exists_tendsto_alternating_harmonic_pos.solution

end

end RH.Thesis
