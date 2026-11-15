-- GENERATED statement from intake/raw/plans_2026-11-11/qi_chain/QiChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi chain: QiChain) :: RH.QiChain.weilFormK_three_ge
-- (intake copy intake/raw/plans_2026-11-11/qi_chain/QiChain.lean; laid out at the pin as module Plans.Nov11.QiChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiChain_weilFormK_three_ge
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- **The level-3 bound.** On a pole-free level-3 window, `2 weilForm 3 g + (2 − √2) log 2 · ‖g‖² ≤ weilFormK 3 g`.
Proof path: the base of the `ℚ(i)` ladder, from the kernel identity `k_χ − k = π sech(πτ) + log 4`, Plancherel and
`|A_g(log 2)| ≤ ‖g‖²`. -/
@[blueprint "thm:rh-qichain-weilformk-three-ge"]
theorem weilFormK_three_ge {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    2 * weilForm 3 g + (2 - Real.sqrt 2) * Real.log 2 * ∫ w, g w ^ 2 ≤ weilFormK 3 g := by p2m_exact_reverting @P2MW.S_RH_QiChain_weilFormK_three_ge.solution

end

end RH.QiChain
