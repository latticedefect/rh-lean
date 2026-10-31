-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean@fec890b (namespace RH.Thesis.CC.Skel) :: RH.Thesis.CC.Skel.cc_theorem1_translated
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean; laid out at the pin as module Plans.Oct31.Skeleton = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_cc_theorem1_translated
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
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

/-- **Connes–Consani, Theorem 1, translated.**  PROVED from `sonin_trace_identity` and `eps_form_bound`, which are
Connes–Consani's published Theorems 7 and 11, not yet formalized (open statements N1 and N2).  It covers only the
hyperplane `∫ g = 0` (that is `ĝ(0) = 0`) of the photon-free windows of level `x ≤ 2`, not every photon-free window. -/
@[blueprint "thm:thesis-cc-skel-cc-theorem1-translated"]
theorem cc_theorem1_translated : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g →
    poleMoment g = 0 → (∫ w, g w) = 0 → 0 ≤ weilForm x g := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_cc_theorem1_translated.solution

end RH.Thesis.CC.Skel
