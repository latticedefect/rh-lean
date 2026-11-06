-- GENERATED statement from intake/raw/plans_2026-11-01/ccfill/CCFill.lean@a3b53375 (whole file; commit a3b53375, Connes-Consani skeleton fill) :: RH.Thesis.CC.Skel.Fill.N2_of_U
-- (intake copy intake/raw/plans_2026-11-01/ccfill/CCFill.lean; laid out at the pin as module Plans.Nov01.CCFill = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fill_N2_of_U
import Definitions.Def_RH_Widen_CCFill
import Definitions.Def_RH_Thesis_CC_Skel
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Fourier.Notation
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
import Mathlib.Order.Notation

namespace RH.Thesis.CC.Skel.Fill

section
open RH.Thesis MeasureTheory Real Set
open scoped FourierTransform

/-- From `SonTrUpper` and the identity `sonTr g = archPart g + epsForm ε g`, conclude `epsForm ε g ≤ 17 (∫g)²` on photon-free windows of level `x ∈ (1,2]`. Proof path: open statements RH.Thesis.CC.Skel.sonin_trace_identity (N1) / eps_form_bound (N2); CC base-case route photonFree_le_two_of_dominates (NOT live: base case sealed by RH.Stitch.B2.photonFree_le_two) — sealed Skel.eps_form_bound follows from SonTrUpper -/
@[blueprint "thm:thesis-cc-skel-fill-n2-of-u"]
theorem N2_of_U (hU : SonTrUpper) (ε : ℝ → ℝ)
    (hid : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g) :
    ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      epsForm ε g ≤ 17 * (∫ w, g w) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fill_N2_of_U.solution

end

end RH.Thesis.CC.Skel.Fill
