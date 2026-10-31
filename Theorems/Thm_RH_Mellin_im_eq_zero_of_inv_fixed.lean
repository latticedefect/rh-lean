-- NEW statement (no source): written 2026-10-26 for Gate A from dag/plans/2026-10-26_lean_candidates.md item 1;
-- mathematics fixed by compute/receipts/2026-10-26_front_law/RESULTS.md (addendum) and THESIS_READ.md §5(b).4;
-- statement only, by sorry. Not generated: there is no source declaration; a solution will need one.
import Architect
import P2M.Util
import Solutions.S_RH_Mellin_im_eq_zero_of_inv_fixed
import Mathlib.Analysis.MellinTransform

open Complex

namespace RH.Mellin

/-- **An `ι`-fixed real edge has no imaginary part on `Re s = 1`.** Let `g : ℝ → ℝ` be fixed by the involution
`(ι g)(u) = u⁻² · g(1/u)` on `(0, ∞)`. Then for every real `t` the Mellin transform of `g` (as a complex function,
Mathlib's `mellin`) at `s = 1 + i t` is real. Reason: `ι` is `s ↦ 2 − s` on the Mellin side (`inv_eq`), `2 − s = s̄` on
`Re s = 1`, and the transform of a real function satisfies `M(s̄) = conj M(s)`. No integrability hypothesis (a divergent
transform is `0`). This is the "one shell has no `Λ⁻` front" parity fact of the front-law receipt. -/
@[blueprint "thm:mellin-im-eq-zero-of-inv-fixed"]
theorem im_eq_zero_of_inv_fixed (g : ℝ → ℝ) (hg : ∀ u : ℝ, 0 < u → u⁻¹ ^ 2 * g u⁻¹ = g u) (t : ℝ) :
    (mellin (fun u : ℝ => (g u : ℂ)) (1 + t * I)).im = 0 := by p2m_exact_reverting @P2MW.S_RH_Mellin_im_eq_zero_of_inv_fixed.solution

end RH.Mellin
