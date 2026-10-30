-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §13
-- (direct lean-lsp attack; Tom: "okay lets close please attach"); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_hpos_iff_onLine
import Definitions.Def_RH_Shot_Xi
import Definitions.Def_RH_Shot_TestH
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- **The positivity input is exactly local RH.** For a rectangle symmetric about `Re s = 1/2` with zero-free boundary:
the pairing is `≥ 0` for every polynomial iff every zero of ξ in the rectangle is on the line. -/
@[blueprint "thm:shot-hpos-iff-online"]
theorem hpos_iff_onLine {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hzw : z.re + w.re = 1)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) :
    (∀ p : Polynomial ℂ,
      0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re) ↔
    (∀ ρ ∈ rect z w, xi ρ = 0 → ρ.re = 1 / 2) := by p2m_exact_reverting @P2MW.S_RH_Shot_hpos_iff_onLine.solution

end RH.Shot
