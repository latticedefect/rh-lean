-- GENERATED statement from intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean@fbd7fb5 (namespace RH.Thesis.Kerr) :: RH.Thesis.Kerr.gammaFactor_polar
-- (intake copy intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean; laid out at the pin as module Plans.Oct31.KerrThroat = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Kerr_gammaFactor_polar
import Definitions.Def_RH_Thesis_Kerr
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Kerr

open Complex

/-- **Modulus and phase of the throat's Γ-factor**: `Γ(¼ + it/2) = √(throat t) · e^{i(θ(t) + (t/2) log π)}`. -/
@[blueprint "thm:thesis-kerr-gammafactor-polar"]
theorem gammaFactor_polar (t : ℝ) :
    gammaFactor t = (Real.sqrt (throat t) : ℂ) *
      Complex.exp (((rsTheta t + t / 2 * Real.log Real.pi : ℝ) : ℂ) * I) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Kerr_gammaFactor_polar.solution

end RH.Thesis.Kerr
