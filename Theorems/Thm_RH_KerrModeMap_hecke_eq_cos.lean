-- GENERATED statement from intake/raw/plans_2026-11-08/kerr_superradiance/ModeMap.lean@b3115e30 (whole file; commit b3115e30, plans 2026-11-08/kerr superradiance: ModeMap) :: RH.KerrModeMap.hecke_eq_cos
-- (intake copy intake/raw/plans_2026-11-08/kerr_superradiance/ModeMap.lean; laid out at the pin as module Plans.Nov08.KerrModeMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_KerrModeMap_hecke_eq_cos
import Definitions.Def_U63_KerrModeMap
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.KerrModeMap

section
open Complex

/-- **The Hecke eigenvalue is `2√ℓ cos(ω log ℓ)`.** For `ℓ > 0`, `ℓ^ρ + ℓ^{1−ρ} = 2√ℓ cos(ω(ρ) log ℓ)`.
Proof path: identifies the Toeplitz angle of the Hecke picture with the Kerr mode frequency times `log ℓ`. -/
@[blueprint "thm:rh-kerrmodemap-hecke-eq-cos"]
theorem hecke_eq_cos {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ : ℂ) :
    (ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ) =
      2 * ((Real.sqrt ℓ : ℝ) : ℂ) * Complex.cos (omega ρ * Real.log ℓ) := by p2m_exact_reverting @P2MW.S_RH_KerrModeMap_hecke_eq_cos.solution

end

end RH.KerrModeMap
