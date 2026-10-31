-- GENERATED definitions from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.termK, RH.Thesis.CC.t0, RH.Thesis.CC.Aint, RH.Thesis.CC.Bint, RH.Thesis.CC.hsol, RH.Thesis.CC.kappa, RH.Thesis.CC.phis, RH.Thesis.CC.kappa2, RH.Thesis.CC.phi2, RH.Thesis.CC.theta2
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Thesis.CC

open RH.Thesis

/-- The `n`-th Lorentzian tail `1/(n+¼) − (n+¼)/((n+¼)² + (τ/2)²)`. -/
noncomputable def termK (n : ℕ) (τ : ℝ) : ℝ :=
  1 / ((n : ℝ) + 1 / 4) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2)

/-- The terms of the series for `k(0)`. -/
noncomputable def t0 (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 / 4)

open MeasureTheory Set
open RH.Thesis MeasureTheory Real

/-- `A(w) = ∫_{-a}^{w} e^{s/2} g(s) ds`. -/
noncomputable def Aint (g : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ s in (-a)..w, Real.exp (s / 2) * g s

/-- `B(w) = ∫_{w}^{a} e^{-s/2} g(s) ds`. -/
noncomputable def Bint (g : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ s in w..a, Real.exp (-s / 2) * g s

/-- The compactly supported solution of `-h'' + h/4 = g`. -/
noncomputable def hsol (g : ℝ → ℝ) (a w : ℝ) : ℝ :=
  Real.exp (-w / 2) * Aint g a w + Real.exp (w / 2) * Bint g a w

variable {g : ℝ → ℝ} {a : ℝ}
variable {x : ℝ}
open RH.Thesis MeasureTheory Real
open RH.Thesis

/-- Rounded-down lower bounds for `k(j/2)`, `j = 0..18`. -/
noncomputable def kappa : ℕ → ℝ
  | 0 => -5.49 | 1 => -3.45 | 2 => -2.144 | 3 => -1.6 | 4 => -1.28 | 5 => -1.049
  | 6 => -0.864 | 7 => -0.709 | 8 => -0.575 | 9 => -0.457 | 10 => -0.352 | 11 => -0.257
  | 12 => -0.171 | 13 => -0.091 | 14 => -0.018 | 15 => 0.05 | 16 => 0.114 | 17 => 0.173
  | 18 => 0.229
  | _ => 0

/-- The step values. -/
noncomputable def phis (j : ℕ) : ℝ :=
  if kappa j < 0 then ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 * kappa j
  else (((j : ℝ) / 2) ^ 2 + 1 / 4) ^ 2 * kappa j

open RH.Thesis MeasureTheory Real Set
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction
open RH.Thesis
open MeasureTheory Set
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

/-- Rounded-down lower bounds for `k(j)`, `j = 0..12` (from `k(0) > −5.39` and 100 terms of the series). -/
noncomputable def kappa2 : ℕ → ℝ
  | 0 => -5.39 | 1 => -2.043 | 2 => -1.18 | 3 => -0.763 | 4 => -0.473 | 5 => -0.249
  | 6 => -0.066 | 7 => 0.088 | 8 => 0.222 | 9 => 0.339 | 10 => 0.445 | 11 => 0.54
  | 12 => 0.627
  | _ => 0

noncomputable def phi2 (j : ℕ) : ℝ :=
  if kappa2 j < 0 then ((((j : ℝ) + 1)) ^ 2 + 1 / 4) ^ 2 * kappa2 j
  else (((j : ℝ)) ^ 2 + 1 / 4) ^ 2 * kappa2 j

/-- The band-concentration constants (rounded-up top prolate eigenvalues `λ₀(½ log(17/10) · j)` plus `10⁻³`). -/
noncomputable def theta2 : ℕ → ℝ
  | 1 => 0.169 | 2 => 0.329 | 3 => 0.475 | 4 => 0.602 | 5 => 0.707 | 6 => 0.791
  | 7 => 0.855 | 8 => 0.902 | 9 => 0.935 | 10 => 0.958 | 11 => 0.974 | 12 => 0.984
  | _ => 1

end RH.Thesis.CC
