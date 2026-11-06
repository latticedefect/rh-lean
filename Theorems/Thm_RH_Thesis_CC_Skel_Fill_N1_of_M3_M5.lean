-- GENERATED statement from intake/raw/plans_2026-11-01/ccfill/CCFill.lean@a3b53375 (whole file; commit a3b53375, Connes-Consani skeleton fill) :: RH.Thesis.CC.Skel.Fill.N1_of_M3_M5
-- (intake copy intake/raw/plans_2026-11-01/ccfill/CCFill.lean; laid out at the pin as module Plans.Nov01.CCFill = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fill_N1_of_M3_M5
import Definitions.Def_RH_Widen_CCFill
import Definitions.Def_RH_Thesis_CC_Skel
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Notation
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CC.Skel.Fill

section
open RH.Thesis MeasureTheory Real Set
open scoped FourierTransform

/-- From `SonTrFinite` and `SonTrIdentity` there is a continuous even `ε` with `sonTr g` finite and `sonTr g = archPart g + epsForm ε g` for all photon-free windows `g` of level `x ∈ (1,2]`. Proof path: open statements RH.Thesis.CC.Skel.sonin_trace_identity (N1) / eps_form_bound (N2); CC base-case route photonFree_le_two_of_dominates (NOT live: base case sealed by RH.Stitch.B2.photonFree_le_two) — N1 is exactly SonTrFinite /\ SonTrIdentity -/
@[blueprint "thm:thesis-cc-skel-fill-n1-of-m3-m5"]
theorem N1_of_M3_M5 (h3 : SonTrFinite) (h5 : SonTrIdentity) :
    ∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ t, ε (-t) = ε t) ∧
      ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fill_N1_of_M3_M5.solution

end

end RH.Thesis.CC.Skel.Fill
