-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.hasMellin_dilate_periodizedReg
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_hasMellin_dilate_periodizedReg
import Definitions.Def_RH_BerryKeating_Theta
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- On the critical strip the dilate by `x` of the periodized ground state has Mellin transform
`e^{x(1/2 − s)} · (2^{1/4}/2) · Λ(s)`.
Proof path: every section's Mellin transform is a multiple of the completed zeta function. -/
@[blueprint "thm:rh-sections-hasmellin-dilate-periodizedreg"]
theorem hasMellin_dilate_periodizedReg (x : ℝ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    HasMellin (fun u => ((dilate x periodizedReg u : ℝ) : ℂ)) s
      (Complex.exp (x * (1 / 2 - s)) * ((((2 : ℝ) ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * completedRiemannZeta s)) := by p2m_exact_reverting @P2MW.S_RH_Sections_hasMellin_dilate_periodizedReg.solution

end

end RH.Sections
