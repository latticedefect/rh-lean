-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.convStar_add_neg_ofReal
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_convStar_add_neg_ofReal
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVSQuad

section
open MeasureTheory Filter Topology RH.Thesis RH.Thesis.LevyEnergy

/-- For a real function `g` and `G = g` as a complex function, `(G* ∗ G)(y) + (G* ∗ G)(−y) = 2A_g(y)`: the point
kernel of the paper's form `(7)` at `f = g = G` is the test function `2A_g` that `archPair` pairs. -/
@[blueprint "thm:rh-connesvsquad-convstar-add-neg-ofreal"]
theorem convStar_add_neg_ofReal (g : ℝ → ℝ) (y : ℝ) :
    convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
        + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)
      = ((2 * autocorr g y : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_convStar_add_neg_ofReal.solution

end

end RH.ConnesVSQuad
