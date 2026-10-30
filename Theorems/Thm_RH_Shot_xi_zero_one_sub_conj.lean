-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §12
-- (Lemma R tidy: the converse and the zero symmetry); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_xi_zero_one_sub_conj
import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- **The zeros of ξ are symmetric under `ρ ↦ 1 − conj ρ`** (functional equation and reflection). -/
@[blueprint "thm:shot-xi-zero-one-sub-conj"]
theorem xi_zero_one_sub_conj {ρ : ℂ} (h : xi ρ = 0) : xi (1 - starRingEnd ℂ ρ) = 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_xi_zero_one_sub_conj.solution

end RH.Shot
