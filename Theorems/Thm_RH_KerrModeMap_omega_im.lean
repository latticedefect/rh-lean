-- GENERATED statement from intake/raw/plans_2026-11-08/kerr_superradiance/ModeMap.lean@b3115e30 (whole file; commit b3115e30, plans 2026-11-08/kerr superradiance: ModeMap) :: RH.KerrModeMap.omega_im
-- (intake copy intake/raw/plans_2026-11-08/kerr_superradiance/ModeMap.lean; laid out at the pin as module Plans.Nov08.KerrModeMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_KerrModeMap_omega_im
import Definitions.Def_U63_KerrModeMap
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.KerrModeMap

section
open Complex

/-- **`Im ω = ½ − Re ρ`.**
Proof path: the growth rate of the mode is the distance of the zero from the critical line. -/
@[blueprint "thm:rh-kerrmodemap-omega-im"]
theorem omega_im (ρ : ℂ) : (omega ρ).im = 1 / 2 - ρ.re := by p2m_exact_reverting @P2MW.S_RH_KerrModeMap_omega_im.solution

end

end RH.KerrModeMap
