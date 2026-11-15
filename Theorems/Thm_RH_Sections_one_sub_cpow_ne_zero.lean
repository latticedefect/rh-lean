-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsLevel.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: SectionsLevel) :: RH.Sections.one_sub_cpow_ne_zero
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsLevel.lean; laid out at the pin as module Plans.Nov14.SectionsLevel = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_one_sub_cpow_ne_zero
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic

namespace RH.Sections

noncomputable section

@[blueprint "thm:rh-sections-one-sub-cpow-ne-zero"]
lemma one_sub_cpow_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Sections_one_sub_cpow_ne_zero.solution

end

end RH.Sections
