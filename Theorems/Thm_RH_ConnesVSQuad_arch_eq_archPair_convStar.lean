-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.arch_eq_archPair_convStar
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_arch_eq_archPair_convStar
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVSQuad

section
open MeasureTheory Filter Topology RH.Thesis RH.Thesis.LevyEnergy

/-- **The archimedean term as the paper's form**: for a window at level `x > 1` and `G = g`,
`(1/π)∫₀^∞ ĝ² k = archPair (log x) (y ↦ Re((G* ∗ G)(y) + (G* ∗ G)(−y)))`: the archimedean term of `weilForm` is the
functional `archPair (log x)` on the point kernel, the same functional that on the basis functions `U_m, U_n` gives the
archimedean matrix entry. -/
@[blueprint "thm:rh-connesvsquad-arch-eq-archpair-convstar"]
theorem arch_eq_archPair_convStar {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archPair (Real.log x) (fun y => (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
          + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)).re) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_arch_eq_archPair_convStar.solution

end

end RH.ConnesVSQuad
