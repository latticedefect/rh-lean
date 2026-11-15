-- GENERATED statement from intake/raw/plans_2026-11-08/kerr_superradiance/ModeMap.lean@b3115e30 (whole file; commit b3115e30, plans 2026-11-08/kerr superradiance: ModeMap) :: RH.KerrModeMap.omega_re
-- (intake copy intake/raw/plans_2026-11-08/kerr_superradiance/ModeMap.lean; laid out at the pin as module Plans.Nov08.KerrModeMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_KerrModeMap_omega_re
import Definitions.Def_U63_KerrModeMap
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.KerrModeMap

section
open Complex

/-- **`Re ω = Im ρ`.**
Proof path: the oscillation frequency of the mode is the height of the zero. -/
@[blueprint "thm:rh-kerrmodemap-omega-re"]
theorem omega_re (ρ : ℂ) : (omega ρ).re = ρ.im := by p2m_exact_reverting @P2MW.S_RH_KerrModeMap_omega_re.solution

end

end RH.KerrModeMap
