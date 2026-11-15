-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Helicity.lean@1ca0fef8 (whole file; commit 1ca0fef8, plans 2026-11-08/connes quadratic: Helicity) :: RH.Helicity.helicity_conj
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Helicity.lean; laid out at the pin as module Plans.Nov08.ConnesQuadHelicity = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Helicity_helicity_conj
import Definitions.Def_U63_ConnesQuadHelicity
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic

namespace RH.Helicity

section
open Complex

/-- **Conjugation flips the helicity:** `helicity ρ̄ = −helicity ρ`.
Proof path: the conjugate of a zero is its partner of opposite chirality. -/
@[blueprint "thm:rh-helicity-helicity-conj"]
theorem helicity_conj (ρ : ℂ) : helicity (starRingEnd ℂ ρ) = -helicity ρ := by p2m_exact_reverting @P2MW.S_RH_Helicity_helicity_conj.solution

end

end RH.Helicity
