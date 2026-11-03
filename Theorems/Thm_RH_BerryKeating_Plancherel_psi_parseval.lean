-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKPlancherel.lean@ae5c0c8c (whole file except the chunks of the pasted duplicates (config spans); commit ae5c0c8c, the throat spectral side by Mellin-Plancherel) :: RH.Plans.BerryKeating.Plancherel.psi_parseval
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKPlancherel.lean; laid out at the pin as module Plans.Nov02.BKPlancherel = config preamble + lines 1-37, 56-56, 64-496 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Plancherel_psi_parseval
import Definitions.Def_RH_BerryKeating_Plancherel
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating.Plancherel

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis.Throat
open scoped FourierTransform

/-- **Parseval for `ψ`.** `∫ ψ(u+y) ψ(u) du = ∫ e^{2πiyw} 𝓕ψ(w) 𝓕ψ(−w) dw`. -/
@[blueprint "thm:rh-berrykeating-plancherel-psi-parseval"]
theorem psi_parseval (y : ℝ) :
    ∫ u, psi (u + y) * psi u =
      ∫ w, Complex.exp (((2 * π * y * w : ℝ) : ℂ) * Complex.I) * (𝓕 psi w * 𝓕 psi (-w)) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Plancherel_psi_parseval.solution

end

end RH.BerryKeating.Plancherel
