-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §13
-- (direct lean-lsp attack; Tom: "okay lets close please attach"); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_hsym_of_symm
import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- The symmetry hypothesis of `weil_rect` holds for every rectangle symmetric about `Re s = 1/2`. -/
@[blueprint "thm:shot-hsym-of-symm"]
theorem hsym_of_symm {z w : ℂ} (hzw : z.re + w.re = 1) :
    ∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_hsym_of_symm.solution

end RH.Shot
