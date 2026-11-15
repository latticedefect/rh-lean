-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.euler_error_le
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_euler_error_le
import Definitions.Def_U63_Sections
import Definitions.Def_U63_SectionsGrassmann
import Definitions.Def_RH_BerryKeating_Theta
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- **The Euler product's error is bounded by the sections' distance.** For `0 < a < Re s < b < 1` and a finite set
`S` of primes: `|(2^{1/4}/2) Γℝ(s)|² · |ζ(s) ∏_{p ∈ S}(1 − p^{−s}) − 1|² ≤ (1/(2(σ−a)) + 1/(2(b−σ))) · ‖grass S P − ξ‖²`.
Proof path: an unconditional inequality between the Grassmann product's error at a point and the door's distance. -/
@[blueprint "thm:rh-sections-euler-error-le"]
theorem euler_error_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {a b : ℝ} {s : ℂ} (ha0 : 0 < a) (ha : a < s.re)
    (hb : s.re < b) (hb1 : b < 1) :
    ‖(((2 : ℝ) ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * Complex.Gammaℝ s
        * (riemannZeta s * (∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s))) - 1)‖ ^ 2
      ≤ mass a b s.re * normSq a b (fun u => grass S periodizedReg u - xi u) := by p2m_exact_reverting @P2MW.S_RH_Sections_euler_error_le.solution

end

end RH.Sections
