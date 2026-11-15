-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.weilFormE_two_ge
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_weilFormE_two_ge
import Definitions.Def_U63_EisensteinChain
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- **The level-2 bound.** On a pole-free level-2 window, `2 weilForm 2 g + log 3 · ‖g‖² ≤ weilFormE 2 g`. Proof path: the base of
the `ℚ(√−3)` ladder, from the kernel identity `k_χ − k = π sech(πτ) + log 3` and Plancherel. -/
@[blueprint "thm:rh-eischain-weilforme-two-ge"]
theorem weilFormE_two_ge {g : ℝ → ℝ} (hg : IsWindow 2 g) (hM : poleMoment g = 0) :
    2 * weilForm 2 g + Real.log 3 * ∫ w, g w ^ 2 ≤ weilFormE 2 g := by p2m_exact_reverting @P2MW.S_RH_EisChain_weilFormE_two_ge.solution

end

end RH.EisChain
