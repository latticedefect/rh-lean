-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md §5
-- (Tom: "so based on that take a shot at RH in lean", after the icosian level-167 result); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_zeta_ne_zero_of_goldenEulerProduct
import Definitions.Def_RH_Golden_Chi5
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Filter

namespace RH.Shot

/-- **And the root's leaf**: under the same convergence, `riemannZeta s ≠ 0` for `Re s > 1/2`. -/
@[blueprint "thm:shot-zeta-ne-zero-of-goldeneulerproduct"]
theorem zeta_ne_zero_of_goldenEulerProduct {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun (N : ℕ) (s : ℂ) => ∏ p ∈ N.primesBelow,
      ((1 - (p : ℂ) ^ (-s)) * (1 - RH.Golden.chi5 p * (p : ℂ) ^ (-s)))) g atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_zeta_ne_zero_of_goldenEulerProduct.solution

end RH.Shot
