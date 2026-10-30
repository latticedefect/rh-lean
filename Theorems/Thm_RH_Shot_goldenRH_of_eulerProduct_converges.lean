-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_closing_shot.md §5
-- (Tom: "so based on that take a shot at RH in lean", after the icosian level-167 result); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_goldenRH_of_eulerProduct_converges
import Definitions.Def_RH_Golden_Chi5
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Filter

namespace RH.Shot

/-- **The golden Euler-product door.** If the golden partial Euler products `∏_{p<N}(1 − p^{−s})(1 − χ₅(p) p^{−s})`
(the product of `1 − N𝔭^{−s}` over the prime ideals of `ℤ[φ]` above `p < N`) converge locally uniformly on `Re s > 1/2`,
then `GoldenRH`: `ζ · L(χ₅)` has no zero with `Re s > 1/2`. -/
@[blueprint "thm:shot-goldenrh-of-eulerproduct-converges"]
theorem goldenRH_of_eulerProduct_converges {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun (N : ℕ) (s : ℂ) => ∏ p ∈ N.primesBelow,
      ((1 - (p : ℂ) ^ (-s)) * (1 - RH.Golden.chi5 p * (p : ℂ) ^ (-s)))) g atTop {s : ℂ | 1 / 2 < s.re}) :
    RH.Golden.GoldenRH := by p2m_exact_reverting @P2MW.S_RH_Shot_goldenRH_of_eulerProduct_converges.solution

end RH.Shot
