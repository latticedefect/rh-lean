-- GENERATED statement from intake/raw/plans_2026-11-02/band_hM/BandHM.lean@7231fb1f (whole file; commit 7231fb1f, the band base hM reduction) :: RH.BandHM.sum_blockF_mono
-- (intake copy intake/raw/plans_2026-11-02/band_hM/BandHM.lean; laid out at the pin as module Plans.Nov02.BandHM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BandHM_sum_blockF_mono
import Definitions.Def_RH_BandHM
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis
variable {n : ℕ}

/-- **Minorant monotonicity.** If `ℓ ≤ f` on `(0,T]`, both continuous on `[0,T]`, then the quadratic
form of the pencil with `f` dominates that with `ℓ`. -/
@[blueprint "thm:rh-bandhm-sum-blockf-mono"]
theorem sum_blockF_mono (μ : ℝ) {f ℓ : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    (hℓ : ContinuousOn ℓ (Set.Icc 0 T)) (hle : ∀ τ ∈ Set.Ioc (0 : ℝ) T, ℓ τ ≤ f τ) (a : ℝ)
    (c : Fin n → ℝ) :
    ∑ j : Fin n, ∑ k : Fin n, c j * c k * blockF μ ℓ T a j k
      ≤ ∑ j : Fin n, ∑ k : Fin n, c j * c k * blockF μ f T a j k := by p2m_exact_reverting @P2MW.S_RH_BandHM_sum_blockF_mono.solution

end

end RH.BandHM
