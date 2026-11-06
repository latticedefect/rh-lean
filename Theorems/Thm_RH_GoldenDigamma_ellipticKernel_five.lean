-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.ellipticKernel_five
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_ellipticKernel_five
import Definitions.Def_RH_Lattice_GoldenDigamma
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- The order-5 elliptic kernel equals $(\cosh(3\pi r/5)+\varphi^{-1}\cosh(\pi r/5))/(5\sin(\pi/5)\cosh\pi r)$. -/
@[blueprint "thm:rh-goldendigamma-elliptickernel-five"]
theorem ellipticKernel_five (r : ℝ) :
    ellipticKernel 5 r = (Real.cosh (3 * π * r / 5) + φ⁻¹ * Real.cosh (π * r / 5))
      / (5 * Real.sin (π / 5) * Real.cosh (π * r)) := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_ellipticKernel_five.solution

end

end RH.GoldenDigamma
