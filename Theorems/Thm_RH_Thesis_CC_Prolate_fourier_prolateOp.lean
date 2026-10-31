-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.fourier_prolateOp
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean; laid out at the pin as module Plans.Oct31.Prolate = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Prolate_fourier_prolateOp
import Definitions.Def_RH_Thesis_CC_Prolate
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.CC.Prolate

open MeasureTheory Real Complex
open scoped FourierTransform

/-- **Slepian: `W_λ` commutes with the Fourier transform**, for smooth compactly supported `f`:
`𝓕 (W f) = W (𝓕 f)`.  (Hence it commutes with `P̂_λ = 𝔽 P_λ 𝔽⁻¹` on these functions, given `prolateOp_sym_interval`.) -/
@[blueprint "thm:thesis-cc-prolate-fourier-prolateop"]
theorem fourier_prolateOp (l : ℝ) {f : ℝ → ℂ} (hf : CS f) (y : ℝ) :
    𝓕 (prolateOp l f) y = prolateOp l (𝓕 f) y := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Prolate_fourier_prolateOp.solution

end RH.Thesis.CC.Prolate
