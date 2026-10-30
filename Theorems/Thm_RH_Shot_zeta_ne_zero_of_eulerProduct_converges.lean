-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md §4
-- (Tom: "what do you think should be there in the supply and try it in lean"); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_zeta_ne_zero_of_eulerProduct_converges
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Filter

namespace RH.Shot

/-- **The Euler-product door.** If the partial Euler products `∏_{p < N} (1 − p^{−s})` (over the primes below `N`)
converge locally uniformly on `Re s > 1/2` to some function `g`, then `riemannZeta s ≠ 0` for every `Re s > 1/2`
(the statement of the root's open leaf). -/
@[blueprint "thm:shot-zeta-ne-zero-of-eulerproduct-converges"]
theorem zeta_ne_zero_of_eulerProduct_converges {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun (N : ℕ) (s : ℂ) => ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s)))
      g atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_zeta_ne_zero_of_eulerProduct_converges.solution

end RH.Shot
