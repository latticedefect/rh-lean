-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean@fec890b (namespace RH.Thesis.CC.Skel) :: RH.Thesis.CC.Skel.cc_inequality5
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean; laid out at the pin as module Plans.Oct31.Skeleton = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_cc_inequality5
import Definitions.Def_RH_Thesis_CC_Skel
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Thesis.CC.Skel

open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

/-- **CC inequality (5), translated**: `weilForm x g ≥ Tr(ϑ(g) S ϑ(g)*) − 17 ĝ(0)²` on photon-free windows, `x ≤ 2`.
Proved from the two open statements `sonin_trace_identity` (N1) and `eps_form_bound` (N2). -/
@[blueprint "thm:thesis-cc-skel-cc-inequality5"]
theorem cc_inequality5 : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    (sonTr g).toReal - 17 * (∫ w, g w) ^ 2 ≤ weilForm x g := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_cc_inequality5.solution

end RH.Thesis.CC.Skel
