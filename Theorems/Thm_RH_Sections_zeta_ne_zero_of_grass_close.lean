-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.zeta_ne_zero_of_grass_close
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_zeta_ne_zero_of_grass_close
import Definitions.Def_U63_Sections
import Definitions.Def_U63_SectionsGrassmann
import Definitions.Def_RH_BerryKeating_Theta
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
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

/-- **The certificate with the determinant.** For `0 < a < Re s < b < 1`: a finite set `S` of primes with
`mass · ‖grass S P − ξ‖² < |2^{1/4} Γℝ(s)/2|²` proves `ζ(s) ≠ 0`.
Proof path: the sections door's finite test with the Grassmann determinant as the section. -/
@[blueprint "thm:rh-sections-zeta-ne-zero-of-grass-close"]
theorem zeta_ne_zero_of_grass_close (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {a b : ℝ} {s : ℂ} (ha0 : 0 < a)
    (ha : a < s.re) (hb : s.re < b) (hb1 : b < 1)
    (hlt : mass a b s.re * normSq a b (fun u => grass S periodizedReg u - xi u)
      < ‖((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s / 2)‖ ^ 2) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Sections_zeta_ne_zero_of_grass_close.solution

end

end RH.Sections
