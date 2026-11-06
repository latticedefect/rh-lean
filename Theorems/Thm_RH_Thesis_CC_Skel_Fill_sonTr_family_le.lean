-- GENERATED statement from intake/raw/plans_2026-11-01/ccfill/CCFill.lean@a3b53375 (whole file; commit a3b53375, Connes-Consani skeleton fill) :: RH.Thesis.CC.Skel.Fill.sonTr_family_le
-- (intake copy intake/raw/plans_2026-11-01/ccfill/CCFill.lean; laid out at the pin as module Plans.Nov01.CCFill = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fill_sonTr_family_le
import Definitions.Def_RH_Thesis_CC_Skel
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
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
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.CC.Skel.Fill

section
open RH.Thesis MeasureTheory Real Set
open scoped FourierTransform

/-- For any finite orthonormal family of Schwartz Sonin functions $\xi_i$, $\sum_i\|\vartheta(g)\xi_i\|^2\le\mathrm{sonTr}(g)$. Proof path: open statements RH.Thesis.CC.Skel.sonin_trace_identity (N1) / eps_form_bound (N2); CC base-case route photonFree_le_two_of_dominates (NOT live: base case sealed by RH.Stitch.B2.photonFree_le_two) — every finite orthonormal Schwartz Sonin family lower-bounds sonTr -/
@[blueprint "thm:thesis-cc-skel-fill-sontr-family-le"]
theorem sonTr_family_le (g : ℝ → ℝ) {n : ℕ} (ξ : Fin n → SchwartzMap ℝ ℂ)
    (h1 : ∀ i, IsSonin 1 (ξ i))
    (h2 : ∀ i j, ∫ x, ξ i x * (starRingEnd ℂ) (ξ j x) = if i = j then 1 else 0) :
    ∑ i, ENNReal.ofReal (∫ x, ‖theta g (ξ i) x‖ ^ 2) ≤ sonTr g := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fill_sonTr_family_le.solution

end

end RH.Thesis.CC.Skel.Fill
