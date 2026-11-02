-- GENERATED statement from intake/raw/plans_2026-11-02/band_hM/BandHM.lean@7231fb1f (whole file; commit 7231fb1f, the band base hM reduction) :: RH.BandHM.ldl_psd
-- (intake copy intake/raw/plans_2026-11-02/band_hM/BandHM.lean; laid out at the pin as module Plans.Nov02.BandHM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BandHM_ldl_psd
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BandHM

section
open MeasureTheory

/-- **`LDLᵀ` is positive semidefinite.** With `Dₖ ≥ 0`, `∑ᵢⱼ cᵢcⱼ(∑ₖ Dₖ Lᵢₖ Lⱼₖ) = ∑ₖ Dₖ(∑ᵢ cᵢLᵢₖ)² ≥ 0`. -/
@[blueprint "thm:rh-bandhm-ldl-psd"]
theorem ldl_psd {n : ℕ} (L : Fin n → Fin n → ℝ) (D : Fin n → ℝ) (hD : ∀ k, 0 ≤ D k)
    (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * ∑ k, D k * L i k * L j k := by p2m_exact_reverting @P2MW.S_RH_BandHM_ldl_psd.solution

end

end RH.BandHM
