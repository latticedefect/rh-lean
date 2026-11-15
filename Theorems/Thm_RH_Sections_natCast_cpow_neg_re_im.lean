-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsLevel.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: SectionsLevel) :: RH.Sections.natCast_cpow_neg_re_im
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsLevel.lean; laid out at the pin as module Plans.Nov14.SectionsLevel = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_natCast_cpow_neg_re_im
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic

namespace RH.Sections

noncomputable section

/-- `p^{−s}` for a prime `p`, in polar form: real part `p^{−σ} cos(t log p)`, imaginary part `−p^{−σ} sin(t log p)`. -/
@[blueprint "thm:rh-sections-natcast-cpow-neg-re-im"]
lemma natCast_cpow_neg_re_im {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (((p : ℕ) : ℂ) ^ (-s)).re = Real.exp (-(s.re * Real.log p)) * Real.cos (s.im * Real.log p) ∧
    (((p : ℕ) : ℂ) ^ (-s)).im = -(Real.exp (-(s.re * Real.log p)) * Real.sin (s.im * Real.log p)) := by p2m_exact_reverting @P2MW.S_RH_Sections_natCast_cpow_neg_re_im.solution

end

end RH.Sections
