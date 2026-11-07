-- GENERATED definitions from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.LambdaT, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.StripAt, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.DeBruijnStrip, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.DeBruijnContraction, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.lambdaBound, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.stripRadius, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.IsReal, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.cosStep, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.Good, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.cosOp, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.Adm, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.ft, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.psiT, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.aSeq, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.errInt, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.zOf, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xi_zero_one_sub, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xi_zero_conj, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.hasDerivAt_conj_comp_conj, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.analyticAt_conj_comp_conj, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xi_reflect, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xiDivisor_conj, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.zerosBall, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xi_one_sub, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.analyticOrderAt_xi_one_sub, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xiDivisor_eq_of_analyticOrderAt_eq, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xiDivisor_one_sub, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.sigmaZeroMap, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.sigmaZeroMap_involutive, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.sigmaZeroEquiv, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.sigmaZeroEquiv_val, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.sigmaZeroMap_zOf, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.sigmaZeroMap_preserves_ball, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xiDivisor_sigmaZeroMap, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.instDecidableEqXiZeros_plans, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.zerosBall_sigma_invariant, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.exists_real_zeroPoly, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.zStripP, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.PosOnImagAxis, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.Qn, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.StripAt, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.StripApprox, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.DeBruijnStrip, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.DeBruijnContraction, RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.HadamardStripApprox
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Polya
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.RingTheory.SimpleRing.Basic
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
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Theorems.Thm_RH_Thesis_Xi_xi_conj
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_Thesis_Xi_xi_zero_conj
import Vendor.Nov01.Hadamard

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-- The thesis-normalisation de Bruijn–Newman constant: the infimum of the real-rooted times of `H`. -/
noncomputable def LambdaT : ℝ := sInf {t : ℝ | RealRooted t}

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-- The zero strip of the flow at time `t`: every zero of `H t` has `|Im z| ≤ δ`. -/
def StripAt (t δ : ℝ) : Prop := ∀ z : ℂ, H t z = 0 → |z.im| ≤ δ

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-- **De Bruijn's theorem (1950, Thm 13), thesis normalisation, as a named hypothesis.**
If every zero of `H t₀` lies in the strip `|Im z| ≤ δ`, then `H t` is real-rooted for all `t ≥ t₀ + δ²/2`.

The constant is forced by the equation `∂_t H = −∂_z² H` of this normalisation (the model `e^{−s∂²}((z−x)²+y²) =
(z−x)²+y²−2s`); it equals the classical `b²/2` under `t_cl = 4t`, `b = 2δ` (`H_eq_two_mul_cnv`).  NOT proved here: the standard
proof needs the Laguerre–Pólya class and its closure under `e^{−s∂²}` (Hadamard product of the order-1 entire function `H t₀`,
Hurwitz for the limit of the finite-section polynomials), none of which is in Mathlib at the pin.  See `NOTES_M13.md`. -/
def DeBruijnStrip : Prop :=
  ∀ t₀ δ : ℝ, 0 ≤ δ → StripAt t₀ δ → ∀ t : ℝ, t₀ + δ ^ 2 / 2 ≤ t → RealRooted t

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-- **De Bruijn's contraction (strong form), as a named hypothesis.**  The strip shrinks along the flow:
`StripAt t₀ δ ⇒ StripAt t √(δ² − 2(t − t₀))` for `t ≥ t₀` (`Real.sqrt` of a negative number is `0`, so this is real-rooted from
`t₀ + δ²/2` on).  Polymath15 states this as `√(max(y₀² − 2(t − t₀), 0))` in the classical normalisation, where the evolution
equation `∂_t H = −∂_x² H` is the same. -/
def DeBruijnContraction : Prop :=
  ∀ t₀ δ : ℝ, 0 ≤ δ → StripAt t₀ δ → ∀ t : ℝ, t₀ ≤ t → StripAt t (Real.sqrt (δ ^ 2 - 2 * (t - t₀)))

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-- The de Bruijn time of a zero-free half-plane `Re s > θ` (thesis normalisation). -/
noncomputable def lambdaBound (θ : ℝ) : ℝ := (θ - 1 / 2) ^ 2 / 2

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-- The strip radius at time `t` for a start strip `δ` at time `0`: `√(δ² − 2t)`. -/
noncomputable def stripRadius (δ t : ℝ) : ℝ := Real.sqrt (δ ^ 2 - 2 * t)

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex

/-- A complex polynomial with real coefficients. -/
def IsReal (Q : ℂ[X]) : Prop := Q.map (starRingEnd ℂ) = Q

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex

/-- The cosine step `cos(aD) Q (z) = (Q(z + ia) + Q(z - ia)) / 2`. -/
noncomputable def cosStep (a : ℝ) (Q : ℂ[X]) : ℂ[X] :=
  C (1 / 2 : ℂ) * (Q.comp (X + C ((a : ℂ) * I)) + Q.comp (X - C ((a : ℂ) * I)))

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex

/-- The invariant of the iteration: a nonzero real polynomial with all roots in `|Im| ≤ b`. -/
structure Good (Q : ℂ[X]) (b : ℝ) : Prop where
  real : IsReal Q
  ne : Q ≠ 0
  roots : ∀ z, Q.eval z = 0 → |z.im| ≤ b

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology

/-- The cosine operator `cos(aD) F (z) = (F (z + ia) + F (z - ia)) / 2` on functions `ℂ → ℂ`. -/
noncomputable def cosOp (a : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := (F (z + a * I) + F (z - a * I)) / 2

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology

/-- Admissible weights on `(0, ∞)`: measurable, with `|ψ u| e^{L u}` integrable for every `L`. -/
def Adm (ψ : ℝ → ℝ) : Prop :=
  Measurable ψ ∧ ∀ L : ℝ, IntegrableOn (fun u => |ψ u| * Real.exp (L * u)) (Ioi 0)

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology

/-- The cosine transform of a weight on `(0, ∞)`. -/
noncomputable def ft (ψ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((ψ u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology

/-- The Pólya weight at time `t`. -/
noncomputable def psiT (t : ℝ) (u : ℝ) : ℝ := Real.exp (t * u ^ 2) * RH.Thesis.Polya.Phi u

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology

/-- The step size for `k+1` steps of total variance `2s`. -/
noncomputable def aSeq (s : ℝ) (k : ℕ) : ℝ := Real.sqrt (2 * s / ((k : ℝ) + 1))

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology

/-- The error integral of the `k`-th Trotter weight against the limit weight, for `‖z‖ ≤ R`. -/
noncomputable def errInt (t s R : ℝ) (k : ℕ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), |psiT t u| * |Real.cosh (aSeq s k * u) ^ (k + 1) - Real.exp (s * u ^ 2)| * Real.exp (R * u)

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The `z`-coordinate of a point `u` of the `s`-plane: `zOf u = −i(u − ½)`, so `½ + (zOf u)·i = u`. -/
noncomputable def zOf (u : ℂ) : ℂ := -I * (u - 1 / 2)

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- Zeros of `ξ` are closed under `u ↦ 1 − u` (functional equation) and under conjugation (`xi_conj`). -/
theorem xi_zero_one_sub {u : ℂ} (h : xi u = 0) : xi (1 - u) = 0 := by
  have hone_sub : xi (1 - u) = xi u := by
    unfold xi
    rw [completedRiemannZeta₀_one_sub]
    ring
  rw [hone_sub, h]

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

theorem xi_zero_conj {u : ℂ} (h : xi u = 0) : xi ((starRingEnd ℂ) u) = 0 :=
  RH.Thesis.Xi.xi_zero_conj h

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- **A holomorphic function's conj-conj reflection is holomorphic**, with conjugated derivative:
if `f` has derivative `f'` at `z`, then `w ↦ conj (f (conj w))` has derivative `conj f'` at `conj z`
(the slope of the reflected function at `conj z` is the conjugate of the slope of `f` at `z`,
pulled back along the homeomorphism `conj`). -/
theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasDerivAt (fun w => (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) ((starRingEnd ℂ) f')
      ((starRingEnd ℂ) z) := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have htendsto : Tendsto (fun w : ℂ => (starRingEnd ℂ) w) (𝓝[≠] ((starRingEnd ℂ) z)) (𝓝[≠] z) := by
    have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
    have h1 : ContinuousAt (starRingEnd ℂ) ((starRingEnd ℂ) z) := hcont.continuousAt
    have h2 := h1.tendsto
    rw [Complex.conj_conj] at h2
    apply Tendsto.inf h2
    rw [tendsto_principal_principal]
    intro w hw
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
    intro hc
    apply hw
    have := congrArg (starRingEnd ℂ) hc
    simpa using this
  have hcomp : Tendsto ((starRingEnd ℂ) ∘ slope f z ∘ (starRingEnd ℂ))
      (𝓝[≠] ((starRingEnd ℂ) z)) (𝓝 ((starRingEnd ℂ) f')) :=
    (Complex.continuous_conj.continuousAt (x := f')).tendsto.comp (h.comp htendsto)
  apply hcomp.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
  have hwz : (starRingEnd ℂ) w ≠ z := by
    intro hc
    apply hw
    have := congrArg (starRingEnd ℂ) hc
    simpa using this
  have hne1 : w - (starRingEnd ℂ) z ≠ 0 := by
    intro hc
    apply hw
    linear_combination hc
  simp only [Function.comp_apply, slope_def_field]
  rw [map_div₀]
  have hconjden : (starRingEnd ℂ) ((starRingEnd ℂ) w - z) = w - (starRingEnd ℂ) z := by
    simp
  rw [hconjden, map_sub, Complex.conj_conj]

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- **The conj-conj reflection of an analytic function is analytic** at the reflected point. -/
theorem analyticAt_conj_comp_conj {A : ℂ → ℂ} {z₀ : ℂ} (hA : AnalyticAt ℂ A z₀) :
    AnalyticAt ℂ (fun t => (starRingEnd ℂ) (A ((starRingEnd ℂ) t))) ((starRingEnd ℂ) z₀) := by
  have hevA : ∀ᶠ y in nhds z₀, DifferentiableAt ℂ A y :=
    hA.eventually_analyticAt.mono (fun y hy => hy.differentiableAt)
  rw [Metric.eventually_nhds_iff] at hevA
  obtain ⟨ε, hεpos, hballA⟩ := hevA
  have hballB : DifferentiableOn ℂ (fun t => (starRingEnd ℂ) (A ((starRingEnd ℂ) t)))
      (Metric.ball ((starRingEnd ℂ) z₀) ε) := by
    intro t ht
    apply DifferentiableAt.differentiableWithinAt
    have hdA : DifferentiableAt ℂ A ((starRingEnd ℂ) t) := by
      apply hballA
      rw [Metric.mem_ball] at ht
      rw [dist_eq_norm] at ht ⊢
      have heq : (starRingEnd ℂ) t - z₀ = (starRingEnd ℂ) (t - (starRingEnd ℂ) z₀) := by simp
      rw [heq, Complex.norm_conj]
      exact ht
    have hres := (hasDerivAt_conj_comp_conj hdA.hasDerivAt).differentiableAt
    rwa [Complex.conj_conj] at hres
  exact (hballB.analyticOnNhd Metric.isOpen_ball) _ (Metric.mem_ball_self hεpos)

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- `ξ` reflected through conjugation twice is itself (unwinding `xi_conj`). -/
theorem xi_reflect (t : ℂ) : xi t = (starRingEnd ℂ) (xi ((starRingEnd ℂ) t)) := by
  have h := RH.Thesis.Xi.xi_conj ((starRingEnd ℂ) t)
  rwa [Complex.conj_conj] at h

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- **Multiplicities are conjugation-invariant**: a zero `u` of `ξ` and its conjugate `ū` carry the
same order (transport the local factorization at `u` through `xi_reflect`). -/
theorem xiDivisor_conj (u₀ : XiZeros) :
    xiDivisor ((starRingEnd ℂ) u₀.val) = xiDivisor u₀.val := by
  obtain ⟨A, hAan, hA0, hev⟩ := xi_locally_eq_pow_smul u₀
  set m : ℕ := (xiDivisor u₀.val).toNat with hmdef
  set B : ℂ → ℂ := fun t => (starRingEnd ℂ) (A ((starRingEnd ℂ) t)) with hBdef
  have hBan : AnalyticAt ℂ B ((starRingEnd ℂ) u₀.val) := analyticAt_conj_comp_conj hAan
  have hB0 : B ((starRingEnd ℂ) u₀.val) ≠ 0 := by
    rw [hBdef]
    simp only [Complex.conj_conj]
    intro hc
    exact hA0 ((starRingEnd ℂ).injective (by simpa using hc))
  have htendsto : Tendsto (fun t : ℂ => (starRingEnd ℂ) t) (nhds ((starRingEnd ℂ) u₀.val)) (nhds u₀.val) := by
    have := (Complex.continuous_conj.continuousAt (x := (starRingEnd ℂ) u₀.val)).tendsto
    simpa using this
  have hpull := htendsto.eventually hev
  have heqxi : ∀ᶠ t in nhds ((starRingEnd ℂ) u₀.val), xi t = (t - (starRingEnd ℂ) u₀.val) ^ m • B t := by
    filter_upwards [hpull] with t ht
    have hr := xi_reflect t
    rw [ht] at hr
    rw [hr]
    simp only [smul_eq_mul, map_mul, map_pow]
    rw [hBdef]
    congr 2
    simp
  have hordereq : analyticOrderAt xi ((starRingEnd ℂ) u₀.val) = (m : ℕ∞) :=
    (xi_differentiable.analyticAt _).analyticOrderAt_eq_natCast.mpr ⟨B, hBan, hB0, heqxi⟩
  have hmeroU : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  have hdiv2 : xiDivisor ((starRingEnd ℂ) u₀.val) = (m : ℤ) := by
    rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
      (xi_differentiable.analyticAt _).meromorphicOrderAt_eq, hordereq]
    rfl
  have hZnn : (0 : ℤ) ≤ xiDivisor u₀.val := by exact_mod_cast xiDivisor_nonneg u₀.val
  have hdiv1 : xiDivisor u₀.val = (m : ℤ) := by rw [hmdef]; exact (Int.toNat_of_nonneg hZnn).symm
  rw [hdiv2, hdiv1]

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The zeros with `|u − ½| ≤ n`, as a `Finset` of `XiZeros` (finite by `xiZeros_finite_norm_le`; closed under `u ↦ 1 − u`
and conjugation). -/
noncomputable def zerosBall (n : ℕ) : Finset XiZeros := by
  classical
  exact (Set.Finite.toFinset (s := {u : XiZeros | ‖u.val - 1 / 2‖ ≤ n})
    (Set.Finite.subset (RH.Thesis.Xi.xiZeros_finite_norm_le (n + 1)) (by
      intro u hu
      simp only [Set.mem_ofPred_eq] at hu ⊢
      have h1 : ‖u.val‖ = ‖(u.val - 1 / 2) + 1 / 2‖ := by ring_nf
      have h2 : ‖u.val‖ ≤ ‖u.val - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := by rw [h1]; exact norm_add_le _ _
      have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have h4 : ((n : ℝ) + 1 / 2) ≤ (n : ℝ) + 1 := by linarith
      linarith [hu])))

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The functional equation `ξ(1−s) = ξ(s)`. -/
theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- **The analytic order of `ξ` is invariant under `s ↦ 1 − s`** (the functional equation composed
with the degree-1 map `s ↦ 1 − s`, via `AnalyticAt.analyticOrderAt_comp`). -/
theorem analyticOrderAt_xi_one_sub (w : ℂ) :
    analyticOrderAt xi (1 - w) = analyticOrderAt xi w := by
  have hcomp : xi ∘ (fun s : ℂ => 1 - s) = xi := funext (fun s => xi_one_sub s)
  have hg : AnalyticAt ℂ (fun s : ℂ => 1 - s) w := by fun_prop
  have hf' : AnalyticAt ℂ xi ((fun s : ℂ => 1 - s) w) := xi_differentiable.analyticAt _
  have hoc := hf'.analyticOrderAt_comp hg
  rw [hcomp] at hoc
  have hbase : analyticOrderAt (fun s : ℂ => s - w) w = (1 : ℕ) := by
    have hAn : AnalyticAt ℂ (fun s : ℂ => s - w) w := by fun_prop
    exact hAn.analyticOrderAt_eq_natCast.mpr
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall (fun z => by simp)⟩
  have hlin : analyticOrderAt (fun s : ℂ => (fun s : ℂ => 1 - s) s - (fun s : ℂ => 1 - s) w) w = 1 := by
    have heq : (fun s : ℂ => (1 : ℂ) - s - (1 - w)) = -(fun s : ℂ => s - w) := by
      funext s; simp
    show analyticOrderAt (fun s : ℂ => (1 : ℂ) - s - (1 - w)) w = 1
    rw [heq, analyticOrderAt_neg]
    exact hbase
  rw [hlin, mul_one] at hoc
  exact hoc.symm

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The `xiDivisor` of any point is the `toNat`-cast of `xi`'s analytic order there (general
bridge, reused for both the conjugation and the `1 − s` reflection). -/
theorem xiDivisor_eq_of_analyticOrderAt_eq {z : ℂ} {m : ℕ}
    (horder : analyticOrderAt xi z = (m : ℕ∞)) : xiDivisor z = (m : ℤ) := by
  have hmeroU : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
    (xi_differentiable.analyticAt _).meromorphicOrderAt_eq, horder]
  rfl

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- **Multiplicities are invariant under `u ↦ 1 − u`.** -/
theorem xiDivisor_one_sub (u₀ : XiZeros) :
    xiDivisor (1 - u₀.val) = xiDivisor u₀.val := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (xi_analyticOrderAt_ne_top u₀.val)
  rw [xiDivisor_eq_of_analyticOrderAt_eq ((analyticOrderAt_xi_one_sub u₀.val).trans hm.symm),
    xiDivisor_eq_of_analyticOrderAt_eq hm.symm]

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The reflection `u ↦ 1 − ū` as a self-map of `XiZeros` (functional equation + conjugation). -/
def sigmaZeroMap (u : XiZeros) : XiZeros :=
  ⟨1 - (starRingEnd ℂ) u.val, xi_zero_one_sub (xi_zero_conj u.property)⟩

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

theorem sigmaZeroMap_involutive : Function.Involutive sigmaZeroMap := by
  intro u
  apply Subtype.ext
  show (1 : ℂ) - (starRingEnd ℂ) (1 - (starRingEnd ℂ) u.val) = u.val
  simp

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The reflection `u ↦ 1 − ū` as a bijection of `XiZeros`. -/
def sigmaZeroEquiv : XiZeros ≃ XiZeros :=
  Function.Involutive.toPerm sigmaZeroMap sigmaZeroMap_involutive

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

theorem sigmaZeroEquiv_val (u : XiZeros) :
    (sigmaZeroEquiv u).val = 1 - (starRingEnd ℂ) u.val := rfl

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The `z`-coordinate of the reflected zero is the conjugate of the original's. -/
theorem sigmaZeroMap_zOf (u : XiZeros) :
    zOf (sigmaZeroEquiv u).val = (starRingEnd ℂ) (zOf u.val) := by
  rw [sigmaZeroEquiv_val]
  unfold zOf
  have h1 : (1 : ℂ) - (starRingEnd ℂ) u.val - 1 / 2 = (starRingEnd ℂ) (1 / 2 - u.val) := by
    simp only [map_sub, map_one, map_div₀, map_ofNat]
    ring
  rw [h1]
  simp only [map_mul, map_neg, Complex.conj_I, map_sub]
  ring

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The reflection preserves the ball `‖u − ½‖ ≤ n`. -/
theorem sigmaZeroMap_preserves_ball (u : XiZeros) :
    ‖(sigmaZeroEquiv u).val - 1 / 2‖ = ‖u.val - 1 / 2‖ := by
  rw [sigmaZeroEquiv_val]
  have h1 : (1 : ℂ) - (starRingEnd ℂ) u.val - 1 / 2 = (starRingEnd ℂ) (1 / 2 - u.val) := by
    simp only [map_sub, map_one, map_div₀, map_ofNat]
    ring
  rw [h1, Complex.norm_conj, ← norm_neg (1 / 2 - u.val)]
  congr 1
  ring

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The reflection preserves multiplicity. -/
theorem xiDivisor_sigmaZeroMap (u : XiZeros) :
    xiDivisor (sigmaZeroEquiv u).val = xiDivisor u.val := by
  rw [sigmaZeroEquiv_val,
    xiDivisor_one_sub ⟨(starRingEnd ℂ) u.val, RH.Thesis.Xi.xi_zero_conj u.property⟩]
  exact xiDivisor_conj u

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

noncomputable instance : DecidableEq XiZeros := Classical.decEq _

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The reflection preserves each `zerosBall n` as a set. -/
theorem zerosBall_sigma_invariant (n : ℕ) :
    (zerosBall n).image sigmaZeroEquiv = zerosBall n := by
  have hmem : ∀ u : XiZeros, u ∈ zerosBall n → sigmaZeroEquiv u ∈ zerosBall n := by
    intro u hu
    unfold zerosBall at hu ⊢
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu ⊢
    rwa [sigmaZeroMap_preserves_ball]
  apply Finset.Subset.antisymm
  · intro v hv
    simp only [Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact hmem u hu
  · intro u hu
    refine Finset.mem_image.mpr ⟨sigmaZeroEquiv u, hmem u hu, ?_⟩
    exact sigmaZeroMap_involutive u

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The polynomial `∏_{u ∈ S_n} (X − zOf u)^{mult}` over `ℂ` is the image of a REAL polynomial (its root multiset is closed
under conjugation because `S_n` and the zero set are). -/
theorem exists_real_zeroPoly (n : ℕ) :
    ∃ P : ℝ[X], P.map (algebraMap ℝ ℂ) =
      ∏ u ∈ zerosBall n, (X - C (zOf u.val)) ^ (xiDivisor u.val).toNat := by
  classical
  set Q : ℂ[X] := ∏ u ∈ zerosBall n, (X - C (zOf u.val)) ^ (xiDivisor u.val).toNat with hQdef
  have hterm : ∀ u : XiZeros, ((X - C (zOf u.val)) ^ (xiDivisor u.val).toNat).map (starRingEnd ℂ)
      = (X - C (zOf (sigmaZeroEquiv u).val)) ^ (xiDivisor (sigmaZeroEquiv u).val).toNat := by
    intro u
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      xiDivisor_sigmaZeroMap, sigmaZeroMap_zOf]
  have hQconj : Q.map (starRingEnd ℂ) = Q := by
    calc Q.map (starRingEnd ℂ)
        = ∏ u ∈ zerosBall n, ((X - C (zOf u.val)) ^ (xiDivisor u.val).toNat).map (starRingEnd ℂ) := by
          rw [hQdef, Polynomial.map_prod]
      _ = ∏ u ∈ zerosBall n,
            (X - C (zOf (sigmaZeroEquiv u).val)) ^ (xiDivisor (sigmaZeroEquiv u).val).toNat :=
          Finset.prod_congr rfl (fun u _ => hterm u)
      _ = ∏ v ∈ (zerosBall n).image sigmaZeroEquiv, (X - C (zOf v.val)) ^ (xiDivisor v.val).toNat :=
          (Finset.prod_image (f := fun v : XiZeros => (X - C (zOf v.val)) ^ (xiDivisor v.val).toNat)
            (s := zerosBall n) (g := sigmaZeroEquiv) sigmaZeroEquiv.injective.injOn).symm
      _ = ∏ v ∈ zerosBall n, (X - C (zOf v.val)) ^ (xiDivisor v.val).toNat := by
          rw [zerosBall_sigma_invariant]
      _ = Q := hQdef.symm
  set P : ℝ[X] := ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff k).re * Polynomial.X ^ k
    with hPdef
  refine ⟨P, ?_⟩
  apply Polynomial.ext
  intro j
  have hPcoeff : P.coeff j = (Q.coeff j).re := by
    rw [hPdef, Polynomial.finsetSum_coeff]
    by_cases hj : j ∈ Finset.range (Q.natDegree + 1)
    · rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro k _ hkj
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
      · intro hnj
        exact absurd hj hnj
    · have hjdeg : Q.natDegree < j := by
        simp only [Finset.mem_range, not_lt] at hj
        omega
      have hzero : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hjdeg
      rw [hzero]
      simp only [Complex.zero_re]
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : k ≠ j := by
        intro hkj'
        rw [hkj'] at hk
        exact hj hk
      have hjk : j ≠ k := Ne.symm hkj
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk]
  rw [Polynomial.coeff_map, hPcoeff, Complex.coe_algebraMap]
  have hconjcoeff : (starRingEnd ℂ) (Q.coeff j) = Q.coeff j := by
    have h := congrArg (fun p : ℂ[X] => p.coeff j) hQconj
    simp only [Polynomial.coeff_map] at h
    exact h
  exact Complex.conj_eq_iff_re.mp hconjcoeff

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The real polynomial with roots `zOf u`, `u ∈ zerosBall n` (a fixed choice from `exists_real_zeroPoly`). -/
noncomputable def zStripP (n : ℕ) : ℝ[X] := (exists_real_zeroPoly n).choose

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- Real positivity on the imaginary axis is preserved by `cosOp`. -/
def PosOnImagAxis (g : ℂ → ℂ) : Prop := ∀ y : ℝ, 0 < (g (I * y)).re ∧ (g (I * y)).im = 0

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The complex polynomial `∏_{u ∈ S_n} (X - zOf u)^{m_u}`, as the image of the real one. -/
noncomputable def Qn (n : ℕ) : ℂ[X] := (zStripP n).map (algebraMap ℝ ℂ)

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The zero strip of the flow at time `t` (as in `FillM13`): every zero of `H t` has `|Im z| ≤ δ`. -/
def StripAt (t δ : ℝ) : Prop := ∀ z : ℂ, RH.Thesis.Polya.H t z = 0 → |z.im| ≤ δ

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- `F` is a locally uniform limit of nonzero complex multiples of nonzero real polynomials with all roots in `|Im| ≤ δ`. -/
def StripApprox (F : ℂ → ℂ) (δ : ℝ) : Prop :=
  ∃ (Q : ℕ → ℂ[X]) (κ : ℕ → ℂ), (∀ n, IsReal (Q n) ∧ Q n ≠ 0 ∧ κ n ≠ 0 ∧ ∀ z, (Q n).eval z = 0 → |z.im| ≤ δ) ∧
    TendstoLocallyUniformly (fun n z => κ n * (Q n).eval z) F atTop

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- **De Bruijn's theorem (1950, Thm 13), thesis normalisation** — exactly `FillM13.DeBruijnStrip`. -/
def DeBruijnStrip : Prop :=
  ∀ t₀ δ : ℝ, 0 ≤ δ → StripAt t₀ δ → ∀ t : ℝ, t₀ + δ ^ 2 / 2 ≤ t → RH.Thesis.Polya.RealRooted t

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- **De Bruijn's contraction (strong form)** — exactly `FillM13.DeBruijnContraction`. -/
def DeBruijnContraction : Prop :=
  ∀ t₀ δ : ℝ, 0 ≤ δ → StripAt t₀ δ → ∀ t : ℝ, t₀ ≤ t → StripAt t (Real.sqrt (δ ^ 2 - 2 * (t - t₀)))

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- **The one remaining lemma (the limit passage for `t₀ ≠ 0`): the Hadamard approximation of `H t₀`.**
If every zero of `H t₀` lies in `|Im z| ≤ δ`, then `H t₀` is a locally uniform limit of complex multiples of real polynomials
with all roots in `|Im z| ≤ δ` (truncations of its genus-≤1 Hadamard product).  Proved below for `t₀ = 0`
(`stripApprox_zero`, from the repo's Hadamard factorisation of `ξ`).  For `t₀ ≠ 0` it needs the Hadamard factorisation of
`H t₀` itself (order-1 growth `|H t₀ (z)| ≤ exp (C |z| log |z|)`, real-symmetric zeros, genus ≤ 1, reality of the exponent);
the repo's Hadamard (`xi_eq_exp_mul_xiProduct`) is `ξ`-specific. -/
def HadamardStripApprox : Prop :=
  ∀ t₀ δ : ℝ, 0 ≤ δ → StripAt t₀ δ → StripApprox (RH.Thesis.Polya.H t₀) δ

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
