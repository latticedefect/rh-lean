-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Helicity.lean@1ca0fef8 (whole file; commit 1ca0fef8, plans 2026-11-08/connes quadratic: Helicity) :: RH.Helicity.helicity_one_sub
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Helicity.lean; laid out at the pin as module Plans.Nov08.ConnesQuadHelicity = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Helicity_helicity_one_sub
import Definitions.Def_U63_ConnesQuadHelicity
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Helicity

section
open Complex

/-- **The functional equation keeps the helicity:** `helicity (1 − ρ) = helicity ρ`.
Proof path: the reflected zero has the same chirality, so the orbit is two aligned and two anti-aligned points. -/
@[blueprint "thm:rh-helicity-helicity-one-sub"]
theorem helicity_one_sub (ρ : ℂ) : helicity (1 - ρ) = helicity ρ := by p2m_exact_reverting @P2MW.S_RH_Helicity_helicity_one_sub.solution

end

end RH.Helicity
