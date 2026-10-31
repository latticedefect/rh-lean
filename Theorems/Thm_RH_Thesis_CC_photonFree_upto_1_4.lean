-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.photonFree_upto_1_4
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_photonFree_upto_1_4
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Thesis.CC

open RH.Thesis
open MeasureTheory Set
open RH.Thesis MeasureTheory Real
variable {g : ℝ → ℝ} {a : ℝ}
variable {x : ℝ}
open RH.Thesis MeasureTheory Real
open RH.Thesis
open RH.Thesis MeasureTheory Real Set
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

/-- **Photon-free positivity at every level `1 < x` with `log x ≤ 0.337` (so `x ≤ 1.4`).**
No `ĝ(0) = 0` hypothesis, no prolate/Sonin input: `g = Q h`, then the Fourier-side bathtub. -/
@[blueprint "thm:thesis-cc-photonfree-upto-1-4"]
theorem photonFree_upto_1_4 {x : ℝ} (hx : 1 < x) (hlog : Real.log x ≤ 0.337) {g : ℝ → ℝ}
    (hg : IsWindow x g) (hM : poleMoment g = 0) : 0 ≤ weilForm x g := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_photonFree_upto_1_4.solution

end RH.Thesis.CC
