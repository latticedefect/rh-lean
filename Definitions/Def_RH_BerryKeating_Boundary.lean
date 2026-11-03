-- GENERATED definitions from intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean@989381c4 (whole file except the chunks of the pasted duplicates (config spans); commit 989381c4, the Berry-Keating boundary conditions: Fricke, Dirichlet and Neumann, deficiency) :: RH.Plans.BerryKeating.Boundary.fricke, RH.Plans.BerryKeating.Boundary.IsEven, RH.Plans.BerryKeating.Boundary.IsOdd, RH.Plans.BerryKeating.Boundary.logChart, RH.Plans.BerryKeating.Boundary.testFns, RH.Plans.BerryKeating.Boundary.dTest, RH.Plans.BerryKeating.Boundary.testFns_continuous, RH.Plans.BerryKeating.Boundary.testFns_zero_off, RH.Plans.BerryKeating.Boundary.memLp_test, RH.Plans.BerryKeating.Boundary.toL2, RH.Plans.BerryKeating.Boundary.toL2_ae, RH.Plans.BerryKeating.Boundary.toL2_injective, RH.Plans.BerryKeating.Boundary.Top, RH.Plans.BerryKeating.Boundary.expC, RH.Plans.BerryKeating.Boundary.expC_contDiff, RH.Plans.BerryKeating.Boundary.norm_expC, RH.Plans.BerryKeating.Boundary.memLp_expC_neg_one, RH.Plans.BerryKeating.Boundary.Thalf, RH.Plans.BerryKeating.Boundary.Tfull, RH.Plans.BerryKeating.Boundary.psiPlus
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean; laid out at the pin as module Plans.Nov02.BKBoundary = config preamble + lines 1-78, 81-943, 955-979 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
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
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Bases
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology

/-- The Fricke reflection `(R f)(u) = u⁻¹ f(u⁻¹)`: the inversion `u ↦ 1/u` of the throat, with the Jacobian
weight `u⁻¹` that makes it an isometry for the plain pairing `∫₀^∞ f g du`. Its fixed point is `u = 1`. -/
noncomputable def fricke (f : ℝ → ℝ) (u : ℝ) : ℝ := u⁻¹ * f u⁻¹

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology

/-- The even sector: `R f = f` on `(0, ∞)` (the image charge has the same sign). -/
def IsEven (f : ℝ → ℝ) : Prop := ∀ u : ℝ, 0 < u → fricke f u = f u

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology

/-- The odd sector: `R f = −f` on `(0, ∞)`. -/
def IsOdd (f : ℝ → ℝ) : Prop := ∀ u : ℝ, 0 < u → fricke f u = -f u

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology

/-- The log chart `φ_f(v) = e^{v/2} f(eᵛ)`; this is the dilation orbit `v ↦ (U_v f)(1)`. -/
noncomputable def logChart (f : ℝ → ℝ) (v : ℝ) : ℝ := exp (v / 2) * f (exp v)

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

/-- Complex test functions on `U`: smooth, compactly supported, with topological support inside `U`. -/
def testFns (U : Set ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}
  add_mem' := fun {a b} ha hb =>
    ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, (tsupport_add a b).trans (union_subset ha.2.2 hb.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' := fun c φ hφ =>
    ⟨contDiff_const.smul hφ.1, hφ.2.1.comp_left (g := fun z : ℂ => c • z) (smul_zero c),
      (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.2.2⟩

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

/-- The derivative of a test function is a test function. -/
noncomputable def dTest (U : Set ℝ) : testFns U →ₗ[ℂ] testFns U where
  toFun φ := ⟨deriv (φ : ℝ → ℂ), (contDiff_infty_iff_deriv.mp φ.2.1).2, φ.2.2.1.deriv,
    tsupport_deriv_subset.trans φ.2.2.2⟩
  map_add' φ ψ := by
    apply Subtype.ext; funext x
    exact deriv_add ((contDiff_infty_iff_deriv.mp φ.2.1).1 x) ((contDiff_infty_iff_deriv.mp ψ.2.1).1 x)
  map_smul' c φ := by
    apply Subtype.ext; funext x
    exact deriv_const_smul c ((contDiff_infty_iff_deriv.mp φ.2.1).1 x)

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

theorem testFns_continuous {U : Set ℝ} (φ : testFns U) : Continuous (φ : ℝ → ℂ) := φ.2.1.continuous

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

theorem testFns_zero_off {U : Set ℝ} (φ : testFns U) {x : ℝ} (hx : x ∉ U) : (φ : ℝ → ℂ) x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (φ.2.2.2 h))

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

theorem memLp_test {U : Set ℝ} (φ : testFns U) : MemLp (φ : ℝ → ℂ) 2 (volume.restrict U) :=
  (testFns_continuous φ).memLp_of_hasCompactSupport φ.2.2.1

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

/-- A test function as an element of `L²(U)`. -/
noncomputable def toL2 (U : Set ℝ) : testFns U →ₗ[ℂ] Lp ℂ 2 (volume.restrict U) where
  toFun φ := (memLp_test φ).toLp φ
  map_add' φ ψ := (MemLp.toLp_add (memLp_test φ) (memLp_test ψ)).symm
  map_smul' c φ := (MemLp.toLp_const_smul c (memLp_test φ)).symm

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

theorem toL2_ae {U : Set ℝ} (φ : testFns U) : (toL2 U φ : ℝ → ℂ) =ᵐ[volume.restrict U] φ :=
  MemLp.coeFn_toLp (memLp_test φ)

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

theorem toL2_injective {U : Set ℝ} (hU : IsOpen U) : Function.Injective (toL2 U) := by
  intro φ ψ h
  have hae : (φ : ℝ → ℂ) =ᵐ[volume.restrict U] ψ := by
    have h1 : (toL2 U φ : ℝ → ℂ) =ᵐ[volume.restrict U] (toL2 U ψ : ℝ → ℂ) := by rw [h]
    exact (toL2_ae φ).symm.trans (h1.trans (toL2_ae ψ))
  have := Measure.eqOn_open_of_ae_eq hae hU (testFns_continuous φ).continuousOn
    (testFns_continuous ψ).continuousOn
  apply Subtype.ext; funext x
  by_cases hx : x ∈ U
  · exact this hx
  · rw [testFns_zero_off φ hx, testFns_zero_off ψ hx]

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

/-- **The operator `T = −i d/dv` with domain `C_c^∞(U)`**, as a partially defined operator on `L²(U)`
(Mathlib's `LinearPMap`). -/
noncomputable def Top {U : Set ℝ} (hU : IsOpen U) : Lp ℂ 2 (volume.restrict U) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict U) where
  domain := LinearMap.range (toL2 U)
  toFun := ((toL2 U).comp ((-Complex.I) • dTest U)).comp
    (LinearEquiv.ofInjective (toL2 U) (toL2_injective hU)).symm.toLinearMap

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap
variable {U : Set ℝ}

/-- The real exponential `x ↦ e^{a x}`, as a complex-valued function. -/
noncomputable def expC (a x : ℝ) : ℂ := ((Real.exp (a * x) : ℝ) : ℂ)

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap
variable {U : Set ℝ}

theorem expC_contDiff (a : ℝ) : ContDiff ℝ ∞ (expC a) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap
variable {U : Set ℝ}

theorem norm_expC (a x : ℝ) : ‖expC a x‖ = Real.exp (a * x) := by
  rw [expC, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap
variable {U : Set ℝ}

/-- `e^{−v}` is in `L²(0, ∞)`. -/
theorem memLp_expC_neg_one : MemLp (expC (-1)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  rw [memLp_two_iff_integrable_sq_norm (expC_contDiff (-1)).continuous.aestronglyMeasurable]
  have := exp_neg_integrableOn_Ioi (0 : ℝ) (b := 2) (by norm_num)
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [norm_expC]
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

/-- The half-line operator `T = −i d/dv` on `C_c^∞(0, ∞) ⊂ L²(0, ∞)`. -/
noncomputable abbrev Thalf : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  Top isOpen_Ioi

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

/-- The full-line operator `T = −i d/dv` on `C_c^∞(ℝ) ⊂ L²(ℝ)`. -/
noncomputable abbrev Tfull : Lp ℂ 2 (volume.restrict (univ : Set ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict (univ : Set ℝ)) :=
  Top isOpen_univ

end

end RH.BerryKeating.Boundary

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

/-- The `L²` class of `e^{−v}` on the half-line. -/
noncomputable def psiPlus : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  memLp_expC_neg_one.toLp (expC (-1))

end

end RH.BerryKeating.Boundary
