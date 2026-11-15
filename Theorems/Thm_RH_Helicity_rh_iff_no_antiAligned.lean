-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Helicity.lean@1ca0fef8 (whole file; commit 1ca0fef8, plans 2026-11-08/connes quadratic: Helicity) :: RH.Helicity.rh_iff_no_antiAligned
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Helicity.lean; laid out at the pin as module Plans.Nov08.ConnesQuadHelicity = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Helicity_rh_iff_no_antiAligned
import Definitions.Def_U63_ConnesQuadHelicity
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Helicity

section
open Complex RH.FoldOrbits

/-- **A preferred chirality is RH:** RH holds exactly when no strip zero is anti-aligned (`helicity ρ ≥ 0`).
Proof path: any mechanism giving the zeros a preferred chirality must prove exactly this; the zero set itself is
conjugation symmetric. -/
@[blueprint "thm:rh-helicity-rh-iff-no-antialigned"]
theorem rh_iff_no_antiAligned :
    RiemannHypothesis ↔ ∀ ρ : ℂ, StripZero ρ → 0 ≤ helicity ρ := by p2m_exact_reverting @P2MW.S_RH_Helicity_rh_iff_no_antiAligned.solution

end

end RH.Helicity
