-- GENERATED statement from intake/raw/plans_2026-11-01/ccfill/CCFill.lean@a3b53375 (whole file; commit a3b53375, Connes-Consani skeleton fill) :: RH.Thesis.CC.Skel.Fill.sonTr_eq_zero_of_no_sonin
-- (intake copy intake/raw/plans_2026-11-01/ccfill/CCFill.lean; laid out at the pin as module Plans.Nov01.CCFill = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fill_sonTr_eq_zero_of_no_sonin
import Definitions.Def_RH_Thesis_CC_Skel
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.CC.Skel.Fill

section
open RH.Thesis MeasureTheory Real Set
open scoped FourierTransform

/-- If the only Schwartz Sonin function is $0$, then $\mathrm{sonTr}(g)=0$ for every $g$. Proof path: open statements RH.Thesis.CC.Skel.sonin_trace_identity (N1) / eps_form_bound (N2); CC base-case route photonFree_le_two_of_dominates (NOT live: base case sealed by RH.Stitch.B2.photonFree_le_two) — if the Schwartz Sonin space is {0} then sonTr=0 -/
@[blueprint "thm:thesis-cc-skel-fill-sontr-eq-zero-of-no-sonin"]
theorem sonTr_eq_zero_of_no_sonin (h : ∀ ξ : SchwartzMap ℝ ℂ, IsSonin 1 ξ → ξ = 0) (g : ℝ → ℝ) :
    sonTr g = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fill_sonTr_eq_zero_of_no_sonin.solution

end

end RH.Thesis.CC.Skel.Fill
