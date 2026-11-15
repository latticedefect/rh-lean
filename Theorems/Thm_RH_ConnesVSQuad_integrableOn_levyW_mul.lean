-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.integrableOn_levyW_mul
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_integrableOn_levyW_mul
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Filter Topology RH.Thesis RH.Thesis.LevyEnergy

/-- `w(u)(‖g‖² − A_g(u))` is integrable on `(0, ∞)`: the singularity `w(u) ~ 1/u` at `0` is absorbed by
`‖g‖² − A_g(u)`, so `½ ∫₀ᴸ w(y)(φ(0) − φ(y)) dy` is a genuine Lebesgue integral for `φ = 2A_g`. -/
@[blueprint "thm:rh-connesvsquad-integrableon-levyw-mul"]
theorem integrableOn_levyW_mul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun u => levyW u * ((∫ w, g w ^ 2) - autocorr g u)) (Set.Ioi 0) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_integrableOn_levyW_mul.solution

end

end RH.ConnesVSQuad
