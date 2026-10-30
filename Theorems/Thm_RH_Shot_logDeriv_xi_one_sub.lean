-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §13
-- (direct lean-lsp attack; Tom: "okay lets close please attach"); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_logDeriv_xi_one_sub
import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- **Left edge**: `ξ'/ξ(1 − s) = −ξ'/ξ(s)`. -/
@[blueprint "thm:shot-logderiv-xi-one-sub"]
theorem logDeriv_xi_one_sub (s : ℂ) : logDeriv xi (1 - s) = - logDeriv xi s := by p2m_exact_reverting @P2MW.S_RH_Shot_logDeriv_xi_one_sub.solution

end RH.Shot
