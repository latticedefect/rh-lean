-- GENERATED definitions from intake/raw/plans_2026-11-02/e8_hodge/DLadderLow.lean@c1198115 (whole file except the chunks of the pasted duplicates (config spans); commit c1198115, the D = 2 rung) :: RH.Plans.DLadder.Low.ThetaData, RH.Plans.DLadder.Low.ThetaData.mk, RH.Plans.DLadder.Low.ThetaData.one_le, RH.Plans.DLadder.Low.ThetaData.summable, RH.Plans.DLadder.Low.ThetaData.feq, RH.Plans.DLadder.Low.thetaP_le, RH.Plans.DLadder.Low.thetaP_isBigO, RH.Plans.DLadder.Low.continuousOn_thetaP, RH.Plans.DLadder.Low.thetaFE, RH.Plans.DLadder.Low.periodizedReg, RH.Plans.DLadder.Low.Z2_inversion, RH.Plans.DLadder.Low.N2, RH.Plans.DLadder.Low.hasSum_Z2, RH.Plans.DLadder.Low.Z2Nz, RH.Plans.DLadder.Low.Q2, RH.Plans.DLadder.Low.hasSum_Z2Nz, RH.Plans.DLadder.Low.one_le_N2, RH.Plans.DLadder.Low.z2_thetaData, RH.Plans.DLadder.Low.Z2FE, RH.Plans.DLadder.Low.ZZ2, RH.Plans.DLadder.Low.P2reg, RH.Plans.DLadder.Low.Λ2, RH.Plans.DLadder.Low.chiC
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadderLow.lean; laid out at the pin as module Plans.Nov02.DLadderLow = config preamble + lines 1-618, 649-649, 655-655, 673-673, 690-690, 719-725, 728-738, 740-864, 868-894, 899-899, 904-904, 914-914, 917-967, 975-975, 978-978, 984-1405 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_E8Absorption
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Logic.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Order.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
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
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]

/-- Hypotheses on a family of norms `q` of the nonzero vectors of a lattice: every norm is `≥ 1`, the theta series
converges for every `t > 0`, and `Θ(1/t) = t Θ(t)` where `Θ = 1 + thetaP`. -/
structure ThetaData (q : ι → ℝ) : Prop where
  one_le : ∀ x, 1 ≤ q x
  summable : ∀ t : ℝ, 0 < t → Summable fun x => rexp (-π * q x * t)
  feq : ∀ t : ℝ, 0 < t →
    1 + ∑' x, rexp (-π * q x * (1 / t)) = t * (1 + ∑' x, rexp (-π * q x * t))

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

lemma thetaP_le (hd : ThetaData q) {t : ℝ} (ht : 1 ≤ t) :
    thetaP q t ≤ rexp (-π * (t - 1)) * thetaP q 1 := by
  unfold thetaP
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x => ?_) (hd.summable t (by linarith))
    ((hd.summable 1 one_pos).mul_left _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := hd.one_le x
  nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht),
    mul_nonneg Real.pi_pos.le (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht))]

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

lemma thetaP_isBigO (hd : ThetaData q) (r : ℝ) :
    (fun t => thetaP q t) =O[atTop] (fun t : ℝ => t ^ r) := by
  have h1 : (fun t => thetaP q t) =O[atTop] (fun t : ℝ => rexp (-π * t)) := by
    refine Asymptotics.IsBigO.of_bound (rexp π * thetaP q 1) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (thetaP_nonneg t), Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (thetaP_le hd ht).trans (le_of_eq ?_)
    rw [show -π * (t - 1) = π + -π * t by ring, Real.exp_add]
    ring
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

lemma continuousOn_thetaP (hd : ThetaData q) : ContinuousOn (thetaP q) (Set.Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun t₀ ht₀ => ?_
  have ha : (0 : ℝ) < t₀ / 2 := by have := Set.mem_Ioi.mp ht₀; linarith
  have hc : ContinuousOn (thetaP q) (Set.Ici (t₀ / 2)) := by
    refine continuousOn_tsum (u := fun x => rexp (-π * q x * (t₀ / 2))) (fun x => ?_)
      (hd.summable _ ha) (fun x t ht => ?_)
    · exact (by fun_prop : Continuous fun t : ℝ => rexp (-π * q x * t)).continuousOn
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have h0 : 0 ≤ π * q x := mul_nonneg Real.pi_pos.le (by linarith [hd.one_le x])
      nlinarith [Set.mem_Ici.mp ht]
  exact hc.continuousAt (Ici_mem_nhds (by have := Set.mem_Ioi.mp ht₀; linarith))

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- **The weak FE-pair of a lattice theta series**: `f = g = Θ = 1 + thetaP`, weight `k = 1`, root number `ε = 1`,
constant terms `f₀ = g₀ = 1`. -/
noncomputable def thetaFE (hd : ThetaData q) : WeakFEPair ℂ where
  f := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  g := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (Complex.continuous_ofReal.comp_continuousOn (continuousOn_thetaP hd |>.const_add 1)).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn (continuousOn_thetaP hd |>.const_add 1)).locallyIntegrableOn
    measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq := by
    intro x hx
    have hx' : 0 < x := hx
    have h := hd.feq x hx'
    have : (1 + thetaP q (1 / x) : ℝ) = x ^ (1 : ℝ) * (1 + thetaP q x) := by
      rw [Real.rpow_one]; simpa [thetaP] using h
    simp only [one_mul, smul_eq_mul]
    rw [← Complex.ofReal_mul, this]
  hf_top := fun r => by
    have h : (fun t : ℝ => ((1 + thetaP q t : ℝ) : ℂ) - 1) = fun t => ((thetaP q t : ℝ) : ℂ) := by
      funext t; push_cast; ring
    simp only [h]
    exact Complex.isBigO_ofReal_left.mpr (thetaP_isBigO hd r)
  hg_top := fun r => by
    have h : (fun t : ℝ => ((1 + thetaP q t : ℝ) : ℂ) - 1) = fun t => ((thetaP q t : ℝ) : ℂ) := by
      funext t; push_cast; ring
    simp only [h]
    exact Complex.isBigO_ofReal_left.mpr (thetaP_isBigO hd r)

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- The regularised periodized ground state: subtract the pole `u^{-2}` at `0`. -/
noncomputable def periodizedReg (q : ι → ℝ) (u : ℝ) : ℝ := periodized q u - (u ^ 2)⁻¹

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- `D = 2`: `Θ_{ℤ²}(1/t) = t Θ_{ℤ²}(t)`, weight 1, with `Θ_{ℤ²} = θ₃²`. -/
theorem Z2_inversion {t : ℝ} (ht : 0 < t) : evenKernel 0 (1 / t) ^ 2 = t * evenKernel 0 t ^ 2 := by
  have h3 := even_fe 0 ht
  rw [← evenKernel_eq_cosKernel_of_zero] at h3
  rw [h3, mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The norm `a² + b²` of a point of `ℤ²`, as a real number. -/
def N2 (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- **`Θ_{ℤ²} = θ₃²`**: `∑_{(a,b) ∈ ℤ²} e^{-π t (a² + b²)} = θ₃(t)²`. -/
theorem hasSum_Z2 {t : ℝ} (ht : 0 < t) :
    HasSum (fun v : ℤ × ℤ => rexp (-π * N2 v * t)) (evenKernel 0 t ^ 2) := by
  have h := (hasSum_th3 ht).mul (hasSum_th3 ht)
    (summable_mul_of_summable_norm (summ3 ht) (summ3 ht))
  rw [← sq] at h
  refine h.congr_fun fun v => ?_
  simp only [N2, ← Real.exp_add]
  congr 1; ring

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- Nonzero points of `ℤ²`. -/
abbrev Z2Nz : Type := {v : ℤ × ℤ // v ≠ 0}

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The norm on nonzero points. -/
def Q2 (v : Z2Nz) : ℝ := N2 v.1

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma hasSum_Z2Nz {t : ℝ} (ht : 0 < t) :
    HasSum (fun v : Z2Nz => rexp (-π * Q2 v * t)) (evenKernel 0 t ^ 2 - 1) := by
  have h := hasSum_ite_sub_hasSum (hasSum_Z2 ht) 0
  have h0 : rexp (-π * N2 0 * t) = 1 := by simp [N2]
  rw [h0] at h
  have hS : (fun y : ℤ × ℤ => if y = 0 then 0 else rexp (-π * N2 y * t)) =
      {y : ℤ × ℤ | y ≠ 0}.indicator (fun y => rexp (-π * N2 y * t)) := by
    funext y
    by_cases hy : y = 0 <;> simp [Set.indicator, hy]
  rw [hS] at h
  exact (hasSum_subtype_iff_indicator (f := fun y : ℤ × ℤ => rexp (-π * N2 y * t))
    (s := {y : ℤ × ℤ | y ≠ 0})).mpr h

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma one_le_N2 {v : ℤ × ℤ} (hv : v ≠ 0) : 1 ≤ N2 v := by
  have : (1 : ℤ) ≤ v.1 ^ 2 + v.2 ^ 2 := by
    by_contra hc
    have h1 : v.1 ^ 2 + v.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv (Prod.ext ‹v.1 = 0› this)
  unfold N2
  exact_mod_cast this

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- **Theta data for `ℤ²`**: `Q ≥ 1` on nonzero points, convergent theta series, and `Θ(1/t) = t Θ(t)`. -/
theorem z2_thetaData : ThetaData Q2 where
  one_le := fun v => one_le_N2 v.2
  summable := fun t ht => (hasSum_Z2Nz ht).summable
  feq := fun t ht => by
    have h1 := (hasSum_Z2Nz (one_div_pos.mpr ht)).tsum_eq
    have h2 := (hasSum_Z2Nz ht).tsum_eq
    rw [h1, h2, Z2_inversion ht]
    ring

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- The `ℤ²` weak FE-pair. -/
noncomputable def Z2FE : WeakFEPair ℂ := thetaFE z2_thetaData

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- **The Epstein zeta function of `ℤ²`**: `Z_{ℤ²}(w) = ∑_{(a,b) ≠ 0} (a² + b²)^{-w}` (for `Re w > 1`). -/
noncomputable def ZZ2 (w : ℂ) : ℂ := epstein Q2 w

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- The regularised `D = 2` absorption state `P₂(u) − u^{-2}`. -/
noncomputable def P2reg (u : ℝ) : ℝ := periodizedReg Q2 u

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- **The `D = 2` absorption-spectrum functional** `Λ₂(s) = ½ Λ_{ℤ²}(s/2)`. -/
noncomputable def Λ2 (s : ℂ) : ℂ := (1 / 2 : ℂ) * Z2FE.Λ (s / 2)

end

end RH.DLadder.Low

namespace RH.DLadder.Low

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- The nontrivial Dirichlet character mod 4, `ℂ`-valued. -/
noncomputable def chiC : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

end

end RH.DLadder.Low
