-- GENERATED definitions from intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean@59d54587 (whole file except the chunks of the pasted duplicates (config spans); commit 59d54587, the Heisenberg logarithmic uncertainty operator and the Tate multiplier) :: RH.Plans.BerryKeating.Heisenberg.tate, RH.Plans.BerryKeating.Heisenberg.gaussC, RH.Plans.BerryKeating.Heisenberg.lnMoment, RH.Plans.BerryKeating.Heisenberg.fhat, RH.Plans.BerryKeating.Heisenberg.heis, RH.Plans.BerryKeating.Heisenberg.specQuad
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean; laid out at the pin as module Plans.Nov02.BKHeisenberg = config preamble + lines 1-207, 226-284, 298-343, 351-351, 354-354, 371-371, 375-375, 381-381, 385-385, 394-394, 402-402, 405-405, 408-408, 412-412, 421-421, 433-433, 443-443, 471-471, 486-486, 505-505, 508-508, 513-513, 521-522, 529-530, 533-534, 543-544, 547-548, 551-551, 558-1082, 1097-1127 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis
open scoped FourierTransform

/-- The Tate multiplier `γ(s) = Γℝ(s)/Γℝ(1−s)`: `𝓜(ĝ)(s) = γ(s) 𝓜(g)(1−s)`. -/
noncomputable def tate (s : ℂ) : ℂ := Complex.Gammaℝ s / Complex.Gammaℝ (1 - s)

end

end RH.BerryKeating.Heisenberg

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis
open scoped FourierTransform

/-- The dilated Gaussian `u ↦ e^{−π c² u²}` (`c > 0`; `c = 1` is the self-dual Gaussian, `c² = a` of the
brief), as a complex valued function. -/
noncomputable def gaussC (c : ℝ) (u : ℝ) : ℂ := ((Real.exp (-π * (c * u) ^ 2) : ℝ) : ℂ)

end

end RH.BerryKeating.Heisenberg

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis
open scoped FourierTransform

/-- `ln|u|`-moment of `f²`: `∫ ln|u| f(u)² du`. -/
noncomputable def lnMoment (f : ℝ → ℝ) : ℝ := ∫ u, Real.log |u| * f u ^ 2

end

end RH.BerryKeating.Heisenberg

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis
open scoped FourierTransform

/-- `|𝓕f|` for real `f`, the Fourier amplitude (`e^{−2πiuw}` convention, Planck's `h = 1`). -/
noncomputable def fhat (f : ℝ → ℝ) (w : ℝ) : ℝ := ‖𝓕 (fun u => ((f u : ℝ) : ℂ)) w‖

end

end RH.BerryKeating.Heisenberg

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis
open scoped FourierTransform

/-- **Heisenberg's logarithmic uncertainty functional** `⟨ln|x|⟩ + ⟨ln|p|⟩` (unnormalised:
`∫ ln|u| f² + ∫ ln|w| (𝓕f)²`). -/
noncomputable def heis (f : ℝ → ℝ) : ℝ := lnMoment f + lnMoment (fhat f)

end

end RH.BerryKeating.Heisenberg

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis
open scoped FourierTransform

/-- The Mellin quadratic form of the multiplier `archKernel` on a real function `f`:
`Q(f) = (1/π) ∫ archKernel(t) ‖𝓜f(½+it)‖² dt`. -/
noncomputable def specQuad (f : ℝ → ℝ) : ℝ :=
  (1 / π) * ∫ t : ℝ, archKernel t * ‖mellin (fun u => ((f u : ℝ) : ℂ)) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2

end

end RH.BerryKeating.Heisenberg
