-- GENERATED definitions from intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean@eb441684 (whole file except the chunks of the pasted duplicates (config spans); commit eb441684, Theta_E8 = E4, Z_E8 = 240 2^-s zeta(s) zeta(s-3) and the E8 lines) :: RH.Plans.DLadder.Qi, RH.Plans.DLadder.Qi_even, RH.Plans.DLadder.Qi_nonneg, RH.Plans.DLadder.Qz_eq_Qi, RH.Plans.DLadder.summable_Qi, RH.Plans.DLadder.ThetaE8c, RH.Plans.DLadder.norm_theta_term, RH.Plans.DLadder.differentiableOn_ThetaE8c, RH.Plans.DLadder.thetaR, RH.Plans.DLadder.thetaR_eq, RH.Plans.DLadder.ThetaE8c_imag, RH.Plans.DLadder.thetaR_inv, RH.Plans.DLadder.neg_inv_im_pos, RH.Plans.DLadder.ThetaE8c_S_imag, RH.Plans.DLadder.ThetaE8c_S, RH.Plans.DLadder.ThetaE8c_add_one, RH.Plans.DLadder.ThetaH, RH.Plans.DLadder.ThetaH_T, RH.Plans.DLadder.ThetaH_S, RH.Plans.DLadder.norm_ThetaE8c_le, RH.Plans.DLadder.ThetaH_bdd, RH.Plans.DLadder.thetaE8MF, RH.Plans.DLadder.rE8, RH.Plans.DLadder.Qh, RH.Plans.DLadder.ZE8cont, RH.Plans.DLadder.Zfun
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean; laid out at the pin as module Plans.Nov02.DLadder = config preamble + lines 1-63, 94-94, 100-100, 118-118, 135-135, 164-168, 192-198, 201-201, 209-209, 214-214, 227-227, 254-254, 260-260, 268-268, 272-272, 286-292, 297-297, 299-299, 302-302, 305-305, 308-308, 315-315, 324-324, 330-330, 339-339, 348-348, 351-351, 355-355, 359-359, 364-364, 368-368, 373-373, 376-376, 380-380, 384-384, 401-401, 424-424, 448-448, 458-464, 472-472, 479-479, 484-484, 488-488, 495-495, 500-506, 509-509, 517-519, 521-521, 533-533, 544-544, 557-557, 591-591, 598-598, 613-613, 645-645, 649-649, 668-668, 675-675, 680-680, 685-685, 695-695, 698-698, 701-701, 709-709, 715-715, 729-729, 740-740, 745-745, 755-759, 762-762, 785-785, 791-791, 795-795, 810-810, 821-827, 830-830, 833-833, 835-835, 837-837, 847-847, 852-852, 859-859, 866-866, 873-873, 876-876, 879-879, 882-882, 886-886, 889-889, 892-892, 902-902, 907-907, 912-912, 917-917, 922-922, 930-930, 933-933, 941-941, 947-947, 954-1612 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_E8Absorption
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.NumberTheory.ModularForms.SlashInvariantForms
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.SetTheory.Cardinal.Finite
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
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- The E8 quadratic form `Q(v) = vᵀ E₈ v` on all of `ℤ⁸` (an even nonnegative integer). -/
def Qi (v : Fin 8 → ℤ) : ℤ := v ⬝ᵥ (E₈ *ᵥ v)

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma Qi_even (v : Fin 8 → ℤ) : Qi v = 2 * (Qi v / 2) := by
  obtain ⟨m, hm⟩ := Qz_even v
  have : Qi v = 2 * m := hm
  omega

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma Qi_nonneg (v : Fin 8 → ℤ) : 0 ≤ Qi v := by
  by_cases h : v = 0
  · simp [Qi, h]
  · have : 2 ≤ v ⬝ᵥ (E₈ *ᵥ v) := two_le_Qz ⟨v, h⟩
    unfold Qi
    omega

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma Qz_eq_Qi (v : ZNz) : Qz v = ((Qi v.1 : ℤ) : ℝ) := rfl

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- Summability of the real theta series over all of `ℤ⁸` (the zero vector added back). -/
lemma summable_Qi {t : ℝ} (ht : 0 < t) :
    Summable fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * t) := by
  have h := e8Z_thetaData.summable t ht
  simp only [Qz_eq_Qi] at h
  refine summable_subtype_and_compl (s := {v : Fin 8 → ℤ | v ≠ 0}) |>.mp ⟨h, ?_⟩
  have hfin : ({v : Fin 8 → ℤ | v ≠ 0}ᶜ : Set (Fin 8 → ℤ)).Finite :=
    (Set.finite_singleton (0 : Fin 8 → ℤ)).subset (fun x hx => by simpa using hx)
  have := hfin.to_subtype
  exact Summable.of_finite

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- **The E8 theta function on `ℍ`**: `Θ(τ) = ∑_{v ∈ ℤ⁸} exp(π i τ Q(v))`, `Q(v) = vᵀ E₈ v` (as a function on `ℂ`,
meaningful for `Im τ > 0`; in `q = e^{2πiτ}` it is `∑ r(n) qⁿ`, `r(n) = #{Q = 2n}`). -/
noncomputable def ThetaE8c (τ : ℂ) : ℂ := ∑' v : Fin 8 → ℤ, cexp (π * I * (Qi v : ℂ) * τ)

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma norm_theta_term (v : Fin 8 → ℤ) (τ : ℂ) :
    ‖cexp (π * I * (Qi v : ℂ) * τ)‖ = rexp (-π * (Qi v : ℝ) * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- `Θ` is holomorphic on the upper half plane. -/
theorem differentiableOn_ThetaE8c : DifferentiableOn ℂ ThetaE8c {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hε : 0 < τ.im / 2 := by linarith
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h := differentiableOn_tsum_of_summable_norm
    (u := fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * (τ.im / 2)))
    (F := fun v w => cexp (π * I * (Qi v : ℂ) * w)) (U := {w : ℂ | τ.im / 2 < w.im})
    (summable_Qi hε) (fun v => by fun_prop) hU (fun v w hw => by
      rw [norm_theta_term]
      apply Real.exp_le_exp.mpr
      have h0 : (0 : ℝ) ≤ Qi v := by exact_mod_cast Qi_nonneg v
      have : (τ.im / 2 : ℝ) < w.im := hw
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0])
  exact (h.differentiableAt (hU.mem_nhds (by show τ.im / 2 < τ.im; linarith))).differentiableWithinAt

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- The real theta series `Θ(t) = ∑_{v ∈ ℤ⁸} e^{-π t Q(v)}`. -/
noncomputable def thetaR (t : ℝ) : ℝ := ∑' v : Fin 8 → ℤ, rexp (-π * (Qi v : ℝ) * t)

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma thetaR_eq {t : ℝ} (ht : 0 < t) : thetaR t = 1 + thetaP Qz t := by
  have h := (summable_Qi ht).tsum_eq_add_tsum_ite (0 : Fin 8 → ℤ)
  have h0 : rexp (-π * (Qi 0 : ℝ) * t) = 1 := by simp [Qi]
  unfold thetaR
  rw [h, h0]
  congr 1
  have e : (fun v : Fin 8 → ℤ => if v = 0 then 0 else rexp (-π * (Qi v : ℝ) * t)) =
      {v : Fin 8 → ℤ | v ≠ 0}.indicator (fun v => rexp (-π * (Qi v : ℝ) * t)) := by
    funext v; by_cases hv : v = 0 <;> simp [Set.indicator, hv]
  rw [e, ← tsum_subtype]
  rfl

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma ThetaE8c_imag {t : ℝ} (ht : 0 < t) : ThetaE8c (I * t) = (thetaR t : ℂ) := by
  unfold ThetaE8c thetaR
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun v => ?_
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma thetaR_inv {t : ℝ} (ht : 0 < t) : thetaR (1 / t) = t ^ 4 * thetaR t := by
  rw [thetaR_eq ht, thetaR_eq (one_div_pos.mpr ht)]
  exact theta_E8_inversion ht

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma neg_inv_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hn : 0 < Complex.normSq τ := Complex.normSq_pos.mpr (fun h => by simp [h] at hτ)
  have : (-1 / τ).im = τ.im / Complex.normSq τ := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]; ring
  rw [this]; positivity

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma ThetaE8c_S_imag {t : ℝ} (ht : 0 < t) :
    ThetaE8c (-1 / (I * t)) = (I * t) ^ 4 * ThetaE8c (I * t) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : -1 / (I * (t : ℂ)) = I * ((1 / t : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [Complex.I_sq]
  rw [e, ThetaE8c_imag (one_div_pos.mpr ht), ThetaE8c_imag ht, thetaR_inv ht]
  have : (I * (t : ℂ)) ^ 4 = (t : ℂ) ^ 4 := by
    rw [mul_pow]
    have : I ^ 4 = (1 : ℂ) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    rw [this, one_mul]
  rw [this]
  push_cast
  ring

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- **The S-law**: `Θ(−1/τ) = τ⁴ Θ(τ)` for all `τ` in the upper half plane, from the inversion on the
imaginary axis by the identity theorem. -/
theorem ThetaE8c_S {τ : ℂ} (hτ : 0 < τ.im) : ThetaE8c (-1 / τ) = τ ^ 4 * ThetaE8c τ := by
  set U : Set ℂ := {τ : ℂ | 0 < τ.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hne : ∀ z ∈ U, z ≠ 0 := fun z hz h => by
    have : 0 < z.im := hz
    simp [h] at this
  have h1 : DifferentiableOn ℂ (fun z : ℂ => -1 / z) U :=
    (differentiableOn_const _).div differentiableOn_id hne
  have h2 : DifferentiableOn ℂ (fun z : ℂ => ThetaE8c (-1 / z)) U :=
    differentiableOn_ThetaE8c.comp h1 (fun z hz => neg_inv_im_pos hz)
  have h3 : DifferentiableOn ℂ (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) U :=
    h2.sub ((differentiableOn_id.pow 4).mul differentiableOn_ThetaE8c)
  have hA := h3.analyticOnNhd hUo
  have hI : (I : ℂ) ∈ U := by show 0 < (I : ℂ).im; simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (I : ℂ), (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) z = 0 := by
    have hT : Filter.Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (I : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => I * (t : ℂ) := by fun_prop
        have := hc.tendsto 1
        simp only [Complex.ofReal_one, mul_one] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · refine eventually_nhdsWithin_of_forall fun t ht => ?_
        intro h
        simp only [Set.mem_singleton_iff] at h ⊢
        have : (t : ℂ) = 1 := by
          have := mul_left_cancel₀ Complex.I_ne_zero (h.trans (mul_one I).symm)
          exact this
        exact ht (by exact_mod_cast this)
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ),
        (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) (I * (t : ℂ)) = 0 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), 0 < t :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hpos] with t ht
      simp only [ThetaE8c_S_imag ht, sub_self]
    exact hT.frequently hev.frequently
  have hP : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hP hI hfreq
  have h := this (show τ ∈ U from hτ)
  simp only [Pi.zero_apply] at h
  exact sub_eq_zero.mp h

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- **The T-law**: `Θ(τ + 1) = Θ(τ)` (termwise, because `Q(v)` is even). -/
theorem ThetaE8c_add_one (τ : ℂ) : ThetaE8c (τ + 1) = ThetaE8c τ := by
  unfold ThetaE8c
  refine tsum_congr fun v => ?_
  have h : (π : ℂ) * I * (Qi v : ℂ) * (τ + 1) =
      π * I * (Qi v : ℂ) * τ + ((Qi v / 2 : ℤ) : ℂ) * (2 * π * I) := by
    have h2 : (Qi v : ℂ) = 2 * ((Qi v / 2 : ℤ) : ℂ) := by exact_mod_cast Qi_even v
    rw [h2]; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- `Θ` as a function on `ℍ`. -/
noncomputable def ThetaH : UpperHalfPlane → ℂ := fun τ => ThetaE8c τ

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

set_option backward.isDefEq.respectTransparency.types false in
open ModularForm UpperHalfPlane in
lemma ThetaH_T : ThetaH ∣[(4 : ℤ)] ModularGroup.T = ThetaH := by
  ext z
  rw [SL_slash_apply, denom, modular_T_smul, ModularGroup.T]
  simp [ThetaH]
  rw [add_comm, ThetaE8c_add_one]

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

set_option backward.isDefEq.respectTransparency.types false in
open ModularForm UpperHalfPlane in
lemma ThetaH_S : ThetaH ∣[(4 : ℤ)] ModularGroup.S = ThetaH := by
  ext z
  rw [SL_slash_apply, modular_S_smul]
  simp [ThetaH, denom, ModularGroup.S]
  have h := ThetaE8c_S z.im_pos
  rw [neg_div, one_div] at h
  rw [h]
  have : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma norm_ThetaE8c_le {τ : ℂ} (h1 : 1 ≤ τ.im) : ‖ThetaE8c τ‖ ≤ thetaR 1 := by
  have hpos : 0 < τ.im := lt_of_lt_of_le one_pos h1
  have hs : Summable fun v : Fin 8 → ℤ => ‖cexp (π * I * (Qi v : ℂ) * τ)‖ := by
    simpa only [norm_theta_term] using summable_Qi hpos
  unfold ThetaE8c thetaR
  refine (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum (fun v => ?_) hs (by
    simpa using summable_Qi (one_pos : (0 : ℝ) < 1)))
  rw [norm_theta_term]
  apply Real.exp_le_exp.mpr
  have h0 : (0 : ℝ) ≤ Qi v := by exact_mod_cast Qi_nonneg v
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0]

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma ThetaH_bdd : UpperHalfPlane.IsBoundedAtImInfty ThetaH := by
  rw [UpperHalfPlane.IsBoundedAtImInfty, Filter.BoundedAtFilter]
  refine Asymptotics.IsBigO.of_bound (thetaR 1) ?_
  rw [Filter.Eventually, UpperHalfPlane.atImInfty_mem]
  refine ⟨1, fun z hz => ?_⟩
  simpa [ThetaH] using norm_ThetaE8c_le (τ := z) hz

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

open ModularForm UpperHalfPlane in
/-- **`Θ_{E8}` is a modular form of weight 4 for `SL₂(ℤ)`**, with `Θ(τ) = ∑_{v ∈ ℤ⁸} exp(π i τ vᵀE₈v)`:
holomorphic on `ℍ` (locally uniform convergence), bounded at `i∞`, invariant under `T` (the form is even) and under
`S` with factor `τ⁴` (the inversion `Θ(1/t) = t⁴Θ(t)` of `theta_E8_inversion`, extended off the imaginary axis
by the identity theorem). -/
noncomputable def thetaE8MF : ModularForm 𝒮ℒ 4 where
  toFun := ThetaH
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z ThetaH_S ThetaH_T A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine differentiableOn_ThetaE8c.congr (fun z hz => ?_)
    simp [ThetaH, ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z ThetaH_S ThetaH_T]
    exact ThetaH_bdd

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- `r(m) = #{v ∈ ℤ⁸ : vᵀ E₈ v = 2m}`, the number of lattice vectors of norm `2m`. -/
noncomputable def rE8 (m : ℕ) : ℕ := Nat.card {v : Fin 8 → ℤ // Qi v = 2 * (m : ℤ)}

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- The half-norm `m = Q(v)/2` as a natural number. -/
def Qh (v : Fin 8 → ℤ) : ℕ := (Qi v / 2).toNat

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- The continued E8 Epstein zeta function `π^w Λ_{E8}(w) / Γ(w)`. -/
noncomputable def ZE8cont (w : ℂ) : ℂ := (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ * E8FE.Λ w

end

end RH.DLadder

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- The closed form `240 · 2^{-w} · ζ(w) · ζ(w − 3)`. -/
noncomputable def Zfun (w : ℂ) : ℂ := 240 * (2 : ℂ) ^ (-w) * (riemannZeta w * riemannZeta (w - 3))

end

end RH.DLadder
