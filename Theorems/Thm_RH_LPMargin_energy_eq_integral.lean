-- GENERATED statement from intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean@4cba156e (whole file; commit 4cba156e, the Lax-Phillips margin: a negative result) :: RH.Plans.LPMargin.energy_eq_integral
-- (intake copy intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean; laid out at the pin as module Plans.Nov02.LPMargin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LPMargin_energy_eq_integral
import Definitions.Def_RH_LPMargin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs

namespace RH.LPMargin

section
open Complex
variable {ι : Type*} [Fintype ι]

/-- **Observability: the LP energy of a resonance state is the energy of its cusp output signal.**
For `f = Σ c_i k_i` the outgoing signal is `y(u) = Σ_i c_i e^{−conj(w_i) u}` and
`‖f‖² = ∫₀^∞ |y(u)|² du`.  (For `w_j = ¼ + iγ_j/2` the signal is `e^{−u/4} Σ c_j e^{−iγ_j u/2}`: the
Weil explicit-formula trace at the translate `u/2`, times `e^{−u/4}`.) -/
@[blueprint "thm:rh-lpmargin-energy-eq-integral"]
theorem energy_eq_integral (w c : ι → ℂ) (hw : ∀ i, 0 < (w i).re) :
    energy w c = ∫ u in Set.Ioi (0 : ℝ),
      (((‖∑ i, c i * Complex.exp (-(starRingEnd ℂ (w i)) * (u : ℂ))‖ ^ 2 : ℝ)) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_LPMargin_energy_eq_integral.solution

end

end RH.LPMargin
