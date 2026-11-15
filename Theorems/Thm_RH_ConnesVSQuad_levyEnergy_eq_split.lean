-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.levyEnergy_eq_split
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_levyEnergy_eq_split
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVSQuad

section
open MeasureTheory Filter Topology RH.Thesis RH.Thesis.LevyEnergy

/-- **The split at `L = log x`**: `levyEnergy g = ∫₀ᴸ w(u)(‖g‖² − A_g(u)) du + ‖g‖² ∫_L^∞ w`, since `A_g = 0`
beyond `L`; the second term is the tail mass of `w` that the distribution `D_arch` carries as part of the Dirac
mass at `0`. -/
@[blueprint "thm:rh-connesvsquad-levyenergy-eq-split"]
theorem levyEnergy_eq_split {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    levyEnergy g = (∫ u in (0:ℝ)..Real.log x, levyW u * ((∫ w, g w ^ 2) - autocorr g u))
      + (∫ w, g w ^ 2) * ∫ u in Set.Ioi (Real.log x), levyW u := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_levyEnergy_eq_split.solution

end

end RH.ConnesVSQuad
