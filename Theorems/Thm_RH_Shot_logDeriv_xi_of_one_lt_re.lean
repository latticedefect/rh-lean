-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §13
-- (direct lean-lsp attack; Tom: "okay lets close please attach"); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_logDeriv_xi_of_one_lt_re
import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- **Right edge**: for `Re s > 1`, `ξ'/ξ = 1/s + 1/(s−1) + Γℝ'/Γℝ − Σ Λ(n) n^{−s}`. -/
@[blueprint "thm:shot-logderiv-xi-of-one-lt-re"]
theorem logDeriv_xi_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    logDeriv xi s = 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s
      - LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by p2m_exact_reverting @P2MW.S_RH_Shot_logDeriv_xi_of_one_lt_re.solution

end RH.Shot
