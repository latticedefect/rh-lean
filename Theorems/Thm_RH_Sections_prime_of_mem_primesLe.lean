-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsLevel.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: SectionsLevel) :: RH.Sections.prime_of_mem_primesLe
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsLevel.lean; laid out at the pin as module Plans.Nov14.SectionsLevel = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_prime_of_mem_primesLe
import Definitions.Def_U63_SectionsLevel
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace RH.Sections

noncomputable section

@[blueprint "thm:rh-sections-prime-of-mem-primesle"]
lemma prime_of_mem_primesLe {x : ℝ} {p : ℕ} (hp : p ∈ primesLe x) : p.Prime := by p2m_exact_reverting @P2MW.S_RH_Sections_prime_of_mem_primesLe.solution

end

end RH.Sections
