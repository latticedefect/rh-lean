-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsLevel.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: SectionsLevel) :: RH.Sections.riemannHypothesis_of_grass_completions
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsLevel.lean; laid out at the pin as module Plans.Nov14.SectionsLevel = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_riemannHypothesis_of_grass_completions
import Definitions.Def_U63_SectionsLevel
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Sections

noncomputable section
open RH.Thesis RH.Hammer.WeilCohnElkies

/-- **Every level from the determinant.** If at every level `x > 2` the kernel
`archKernel τ − 2 Re (eulerDet'/eulerDet)(1/2 + iτ)` of the Grassmann determinant over the primes `≤ x` becomes
nonnegative after adding frequencies beyond `log x` and a multiple of the photon kernel, the Riemann hypothesis holds.
Proof path: the door `riemannHypothesis_of_magicP`; its one input at each level is a completion of the
determinant's kernel. -/
@[blueprint "thm:rh-sections-riemannhypothesis-of-grass-completions"]
theorem riemannHypothesis_of_grass_completions
    (H : ∀ x : ℝ, 2 < x → ∃ (M : ℕ) (d s : Fin M → ℝ) (c : ℝ), (∀ j, Real.log x < s j) ∧
      ∀ τ : ℝ, 0 < τ → 0 ≤ archKernel τ - 2 * (logDeriv (eulerDet (primesLe x)) ((1 / 2 : ℂ) + τ * Complex.I)).re
        + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Sections_riemannHypothesis_of_grass_completions.solution

end

end RH.Sections
