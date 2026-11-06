-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.digamma_one_fifth_of_gauss
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_digamma_one_fifth_of_gauss
import Definitions.Def_RH_Lattice_GoldenDigamma
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- If Gauss's digamma formula holds at 1/5, then $\psi(1/5)=\mathrm{gaussMain}(5,1)-\log\sin(\pi/5)-\varphi\log\varphi$. -/
@[blueprint "thm:rh-goldendigamma-digamma-one-fifth-of-gauss"]
theorem digamma_one_fifth_of_gauss (h : GaussDigamma 5 1) :
    Complex.digamma ((1:ℕ) / (5:ℕ) : ℂ) =
      ((gaussMain 5 1 + (-Real.log (Real.sin (π / 5)) - φ * Real.log φ) : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_digamma_one_fifth_of_gauss.solution

end

end RH.GoldenDigamma
