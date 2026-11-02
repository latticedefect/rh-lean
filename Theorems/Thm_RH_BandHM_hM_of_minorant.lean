-- GENERATED statement from intake/raw/plans_2026-11-02/band_hM/BandHM.lean@7231fb1f (whole file; commit 7231fb1f, the band base hM reduction) :: RH.BandHM.hM_of_minorant
-- (intake copy intake/raw/plans_2026-11-02/band_hM/BandHM.lean; laid out at the pin as module Plans.Nov02.BandHM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BandHM_hM_of_minorant
import Definitions.Def_RH_BandHM
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- **`hM` needs only a one-sided, pointwise bound on the digamma.** If `ℓ` is any continuous
minorant of `m − μ` on `(0,T₀]` (`ℓ ≤ collapsedMultiplier x₀ − farFloor x₀ T₀`) and the pencil built
with `ℓ` in place of `m − μ` satisfies the matrix inequality, then `HM`. The digamma enters only through
`ℓ ≤ m − μ` (pointwise, from `k(τ) ≥ …`), never through an integral of `k`. `hk` is the continuity of
`archKernel` (thesis `ArchKernel.archKernel_continuous`; intake, not built here). -/
@[blueprint "thm:rh-bandhm-hm-of-minorant"]
theorem hM_of_minorant (hk : Continuous archKernel) {ℓ : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Set.Icc 0 T₀))
    (hle : ∀ τ ∈ Set.Ioc (0 : ℝ) T₀, ℓ τ ≤ collapsedMultiplier x₀ τ - farFloor x₀ T₀)
    (hpsd : ∀ c : Fin 45 → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gramE a₀ j k)
        ≤ ∑ j : Fin 45, ∑ k : Fin 45, c j * c k * blockF (farFloor x₀ T₀) ℓ T₀ a₀ j k) :
    HM := by p2m_exact_reverting @P2MW.S_RH_BandHM_hM_of_minorant.solution

end

end RH.BandHM
