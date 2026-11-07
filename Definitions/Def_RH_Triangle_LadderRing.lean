-- GENERATED definitions from intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean@31bb9dd9 (whole file; commit 31bb9dd9, the E8 ladder ring: Delta from Theta_E8 and E6) :: RH.LadderRing.portE4, RH.LadderRing.portE6, RH.LadderRing.portDelta, RH.LadderRing.sig, RH.LadderRing.e4c, RH.LadderRing.e6c, RH.LadderRing.cauchy, RH.LadderRing.cube4, RH.LadderRing.sq6, RH.LadderRing.tauc, RH.LadderRing.leechc, RH.LadderRing.lst, RH.LadderRing.E4Z, RH.LadderRing.E6Z, RH.LadderRing.deltaForm, RH.LadderRing.leechForm, RH.LadderRing.dq, RH.LadderRing.p24, RH.LadderRing.jm, RH.LadderRing.monoForm
-- (intake copy intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean; laid out at the pin as module Plans.Nov03.LadderRing = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_DLadder
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic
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
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- The port's `E₄` (`SpherePacking/ModularForms/EisensteinBase.lean`), copied. Its congruence-condition argument
`standardcongruencecondition` is the zero vector of `Fin 2 → ZMod 1`. -/
def portE4 : ModularForm (CongruenceSubgroup.Gamma (1 : ℕ)) 4 :=
  (1 / 2 : ℂ) • eisensteinSeriesMF (by decide) 0

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- The port's `E₆`, copied. -/
def portE6 : ModularForm (CongruenceSubgroup.Gamma (1 : ℕ)) 6 :=
  (1 / 2 : ℂ) • eisensteinSeriesMF (by decide) 0

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- The port's `Δ` (`SpherePacking/ModularForms/Delta/Basic.lean`, `Δ`), copied. -/
def portDelta (z : ℍ) : ℂ := Complex.exp (2 * π * Complex.I * z) * ∏' (n : ℕ),
    (1 - Complex.exp (2 * π * Complex.I * (n + 1) * z)) ^ 24

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `σ_k(n) = Σ_{d ∣ n} d^k`, as an integer. -/
def sig (k n : ℕ) : ℤ := ∑ d ∈ Nat.divisors n, (d : ℤ) ^ k

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `q`-coefficients of `E₄`: `1, 240 σ₃(1), 240 σ₃(2), …`. -/
def e4c (n : ℕ) : ℤ := if n = 0 then 1 else 240 * sig 3 n

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `q`-coefficients of `E₆`: `1, −504 σ₅(1), −504 σ₅(2), …`. -/
def e6c (n : ℕ) : ℤ := if n = 0 then 1 else -504 * sig 5 n

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- Cauchy product of two coefficient sequences. -/
def cauchy (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ p ∈ antidiagonal n, a p.1 * b p.2

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `q`-coefficients of `E₄³`. -/
def cube4 : ℕ → ℤ := cauchy (cauchy e4c e4c) e4c

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `q`-coefficients of `E₆²`. -/
def sq6 : ℕ → ℤ := cauchy e6c e6c

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `τ(n) = (E₄³ − E₆²)_n / 1728` (integer division; exactness is checked for the indices used, and for all `n` the
analytic theorem `qExpansion_discriminant_coeff` has the real division). -/
def tauc (n : ℕ) : ℤ := (cube4 n - sq6 n) / 1728

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `q`-coefficients of `E₄³ − 720 Δ`. -/
def leechc (n : ℕ) : ℤ := cube4 n - 720 * tauc n

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- The first `N` terms of a sequence. -/
def lst (f : ℕ → ℤ) (N : ℕ) : List ℤ := (List.range N).map f

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- The `ℤ`-power series with coefficients `e4c`. -/
def E4Z : PowerSeries ℤ := PowerSeries.mk e4c

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- The `ℤ`-power series with coefficients `e6c`. -/
def E6Z : PowerSeries ℤ := PowerSeries.mk e6c

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `(E₄³ − E₆²)/1728` as a level-one modular form of weight 12. -/
def deltaForm : ModularForm 𝒮ℒ 12 :=
  (1 / 1728 : ℂ) • (ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
    ModularForm.mcast (by decide) (ModularForm.E₆.pow 2))

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

open RH.DLadder in
/-- `Θ_{E₈}³ − 720 Δ` as a level-one modular form of weight 12 (the Leech theta series is, classically, this form; that
classical statement is not proved here, only the coefficient match with `Thermo47.leech_shells`). -/
def leechForm : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (thetaE8MF.pow 3) - (720 : ℂ) • deltaForm

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `Δ / q = Σ τ(m+1) qᵐ = 1 − 24 q + 252 q² − …`. -/
def dq (m : ℕ) : ℤ := tauc (m + 1)

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `q · (1/Δ) = Σ p₂₄(m) qᵐ = 1 + 24 q + 324 q² + 3200 q³ + …` (coefficients of `∏ (1 − qⁿ)⁻²⁴`). So
`1/Δ = q⁻¹ + 24 + 324 q + 3200 q² + …`; `p24 2 = 324` is the coefficient of `q¹` in `1/Δ`. -/
def p24 (m : ℕ) : ℤ :=
  [1, 24, 324, 3200, 25650, 176256, 1073720, 5930496, 30178575, 143184000, 639249300].getD m 0

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- `q · (j − 720) = Σ jm(m) qᵐ = 1 + 24 q + 196884 q² + 21493760 q³ + …`; so
`j − 720 = q⁻¹ + 24 + 196884 q + 21493760 q² + …` (`jm m` is the coefficient of `q^(m-1)` in `j − 720`). -/
def jm (m : ℕ) : ℤ :=
  [1, 24, 196884, 21493760, 864299970, 20245856256, 333202640600, 4252023300096, 44656994071935,
    401490886656000, 3176440229784420].getD m 0

end

end RH.LadderRing

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real
open RH.DLadder

/-- The monomial `Θ_{E₈}^a E₆^b`, as a level-one modular form of weight `4a + 6b`. -/
def monoForm (a b : ℕ) (k : ℤ) (h : (a : ℤ) * 4 + (b : ℤ) * 6 = k) : ModularForm 𝒮ℒ k :=
  ModularForm.mcast h ((thetaE8MF.pow a).mul (ModularForm.E₆.pow b))

end

end RH.LadderRing
