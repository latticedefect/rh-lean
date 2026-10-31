-- NEW statement (no source): written 2026-10-26 for Gate A from dag/plans/2026-10-26_lean_candidates.md item 1;
-- mathematics fixed by compute/receipts/2026-10-26_front_law/RESULTS.md (addendum) and THESIS_READ.md §5(b).4;
-- statement only, by sorry. Not generated: there is no source declaration; a solution will need one.
import Architect
import P2M.Util
import Solutions.S_RH_Mellin_inv_eq
import Mathlib.Analysis.MellinTransform

open Complex

namespace RH.Mellin

/-- **The involution `ι` is `s ↦ 2 − s` on the Mellin side.** For any `g : ℝ → ℂ` and any `s : ℂ`, the Mellin
transform (Mathlib's `mellin`, `∫_{(0,∞)} u^{s−1} f(u) du`) of `(ι g)(u) = u⁻² · g(1/u)` at `s` equals the Mellin
transform of `g` at `2 − s`. No integrability hypothesis: both sides are the same Bochner integral after the change of
variables `u ↦ 1/u` (Mathlib's `mellin_comp_inv`, `mellin_cpow_smul`), and are `0` together when it does not converge.
The value of `ι g` at `u ≤ 0` does not enter `mellin`. -/
@[blueprint "thm:mellin-inv-eq"]
theorem inv_eq (g : ℝ → ℂ) (s : ℂ) :
    mellin (fun u : ℝ => (u : ℂ)⁻¹ ^ 2 * g u⁻¹) s = mellin g (2 - s) := by p2m_exact_reverting @P2MW.S_RH_Mellin_inv_eq.solution

end RH.Mellin
