-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean@fd8c500b (whole file; commit fd8c500b, the Fourier transform splits Sonin space into its +1 and -1 parts) :: RH.Thesis.CC.Skel.Fourier.isSonin_pm_split
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean; laid out at the pin as module Plans.Nov07.SoninFourier = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fourier_isSonin_pm_split
import Definitions.Def_RH_Thesis_CC_Skel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace RH.Thesis.CC.Skel.Fourier

section
open RH.Thesis.CC.Skel
open scoped FourierTransform

/-- Every Sonin function is the sum of a Sonin function fixed by the Fourier transform and a Sonin function the Fourier transform negates: `ξ = ξ₊ + ξ₋` with `𝓕 ξ₊ = ξ₊`, `𝓕 ξ₋ = -ξ₋`, both in Sonin's space at cutoff `l`. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — the Fourier ±1 split of Sonin's space, behind the split of the Sonin trace by Fourier sign. -/
@[blueprint "thm:thesis-cc-skel-fourier-issonin-pm-split"]
theorem isSonin_pm_split {l : ℝ} {ξ : SchwartzMap ℝ ℂ} (h : IsSonin l ξ) :
    ∃ ξp ξm : SchwartzMap ℝ ℂ, IsSonin l ξp ∧ IsSonin l ξm ∧ 𝓕 ξp = ξp ∧ 𝓕 ξm = -ξm ∧
      ξ = ξp + ξm := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fourier_isSonin_pm_split.solution

end

end RH.Thesis.CC.Skel.Fourier
