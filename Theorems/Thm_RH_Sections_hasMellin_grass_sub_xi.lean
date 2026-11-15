-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.hasMellin_grass_sub_xi
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_hasMellin_grass_sub_xi
import Definitions.Def_U63_SectionsGrassmann
import Definitions.Def_RH_BerryKeating_Theta
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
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

/-- **The section's distance to the ground state, on Mellin transforms.** For `0 < Re s < 1` and a finite set `S` of
primes, `grass S P − ξ` has Mellin transform `(2^{1/4}/2) Γℝ(s) (ζ(s) ∏_{p ∈ S}(1 − p^{−s}) − 1)`.
Proof path: the sections door's distance is the distance of `ζ` times the Grassmann product from `1`. -/
@[blueprint "thm:rh-sections-hasmellin-grass-sub-xi"]
theorem hasMellin_grass_sub_xi (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    HasMellin (fun u => ((grass S periodizedReg u - xi u : ℝ) : ℂ)) s
      ((((2 : ℝ) ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * Complex.Gammaℝ s
        * (riemannZeta s * (∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s))) - 1)) := by p2m_exact_reverting @P2MW.S_RH_Sections_hasMellin_grass_sub_xi.solution

end

end RH.Sections
