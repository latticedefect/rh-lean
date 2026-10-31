-- GENERATED definitions from intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean@fbd7fb5 (namespace RH.Thesis.Kerr) :: RH.Thesis.Kerr.gammaFactor, RH.Thesis.Kerr.throat, RH.Thesis.Kerr.rsTheta
-- (intake copy intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean; laid out at the pin as module Plans.Oct31.KerrThroat = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Kerr

open Complex

/-- The archimedean Γ-factor on the critical line, `Γ(¼ + iτ/2)`. -/
noncomputable def gammaFactor (t : ℝ) : ℂ := Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)

/-- The throat measure `|Γ(¼ + iτ/2)|²` (CCM 2024's archimedean measure). -/
noncomputable def throat (t : ℝ) : ℝ := Complex.normSq (gammaFactor t)

/-- The Riemann–Siegel phase `θ(t) = arg Γ(¼ + it/2) − (t/2) log π`. -/
noncomputable def rsTheta (t : ℝ) : ℝ := Complex.arg (gammaFactor t) - t / 2 * Real.log Real.pi

end RH.Thesis.Kerr
