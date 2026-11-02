-- GENERATED definitions from intake/raw/plans_2026-11-02/e8_hodge/E8Absorption.lean@8931fbe1 (whole file; commit 8931fbe1, the E8 absorption spectrum; the one owner of the weight-generic theta/Mellin machinery) :: RH.Plans.E8Absorption.hasSum_pi_prod, RH.Plans.E8Absorption.half, RH.Plans.E8Absorption.hasSum_th3, RH.Plans.E8Absorption.hasSum_th2, RH.Plans.E8Absorption.hasSum_th4, RH.Plans.E8Absorption.hasSum_th2_alt, RH.Plans.E8Absorption.even_fe, RH.Plans.E8Absorption.cos_fe, RH.Plans.E8Absorption.thetaE8, RH.Plans.E8Absorption.thetaE8_inversion, RH.Plans.E8Absorption.IsE8, RH.Plans.E8Absorption.instDecidablePredForallFinOfNatNatIntIsE8, RH.Plans.E8Absorption.nrm, RH.Plans.E8Absorption.Qe, RH.Plans.E8Absorption.gau, RH.Plans.E8Absorption.prod_negOne_zpow, RH.Plans.E8Absorption.negOne_zpow_eq, RH.Plans.E8Absorption.exp_sum_form, RH.Plans.E8Absorption.gau_even, RH.Plans.E8Absorption.gau_odd, RH.Plans.E8Absorption.sum_even, RH.Plans.E8Absorption.sum_odd, RH.Plans.E8Absorption.summ3, RH.Plans.E8Absorption.summ4, RH.Plans.E8Absorption.summ2, RH.Plans.E8Absorption.summ2', RH.Plans.E8Absorption.E8ind, RH.Plans.E8Absorption.Ev, RH.Plans.E8Absorption.Od, RH.Plans.E8Absorption.E8ind_eq, RH.Plans.E8Absorption.hasSum_Ev, RH.Plans.E8Absorption.hasSum_Od, RH.Plans.E8Absorption.hasSum_E8ind, RH.Plans.E8Absorption.Φ, RH.Plans.E8Absorption.Ψ, RH.Plans.E8Absorption.Φ_isE8, RH.Plans.E8Absorption.Ψ_Φ, RH.Plans.E8Absorption.Φ_Ψ, RH.Plans.E8Absorption.nrm_Φ, RH.Plans.E8Absorption.thetaP, RH.Plans.E8Absorption.ThetaData, RH.Plans.E8Absorption.ThetaData.mk, RH.Plans.E8Absorption.ThetaData.one_le, RH.Plans.E8Absorption.ThetaData.summable, RH.Plans.E8Absorption.ThetaData.feq, RH.Plans.E8Absorption.thetaP_nonneg, RH.Plans.E8Absorption.thetaP_le, RH.Plans.E8Absorption.thetaP_isBigO, RH.Plans.E8Absorption.continuousOn_thetaP, RH.Plans.E8Absorption.thetaFE, RH.Plans.E8Absorption.epstein, RH.Plans.E8Absorption.periodized, RH.Plans.E8Absorption.periodizedReg, RH.Plans.E8Absorption.ThetaData.comp_equiv, RH.Plans.E8Absorption.E8Nz, RH.Plans.E8Absorption.four_le_nrm, RH.Plans.E8Absorption.one_le_Qe, RH.Plans.E8Absorption.E8ind_zero, RH.Plans.E8Absorption.hasSum_E8Nz, RH.Plans.E8Absorption.e8_thetaData, RH.Plans.E8Absorption.ZNz, RH.Plans.E8Absorption.Qz, RH.Plans.E8Absorption.Φ_zero, RH.Plans.E8Absorption.Ψ_zero, RH.Plans.E8Absorption.eZ, RH.Plans.E8Absorption.Qe_eZ, RH.Plans.E8Absorption.e8Z_thetaData, RH.Plans.E8Absorption.Qz_even, RH.Plans.E8Absorption.two_le_Qz, RH.Plans.E8Absorption.E8FE, RH.Plans.E8Absorption.ZE8, RH.Plans.E8Absorption.P8, RH.Plans.E8Absorption.P8reg, RH.Plans.E8Absorption.theta_E8_eq_jacobi, RH.Plans.E8Absorption.theta_E8_inversion, RH.Plans.E8Absorption.Λ8
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Absorption.lean; laid out at the pin as module Plans.Nov02.E8Absorption = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Quotient
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.IsEmpty.Defs
import Mathlib.Logic.Unique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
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
import Mathlib.Topology.Defs.Basic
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

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics

/-- `∑_{y ∈ ℤⁿ} ∏ᵢ g(yᵢ) = (∑_k g k)ⁿ` for absolutely summable `g`. -/
lemma hasSum_pi_prod (n : ℕ) : ∀ (g : ℤ → ℝ), (Summable fun k => ‖g k‖) →
    HasSum (fun y : Fin n → ℤ => ∏ i, g (y i)) ((∑' k, g k) ^ n) := by
  induction n with
  | zero =>
    intro g hg
    simp
  | succ n ih =>
    intro g hg
    have ih1 := ih g hg
    have ihn := ih (fun k => ‖g k‖) (by simp only [norm_norm]; exact hg)
    have hn : Summable fun y : Fin n → ℤ => ‖∏ i, g (y i)‖ := by
      refine ihn.summable.congr fun y => ?_
      exact (norm_prod Finset.univ fun i => g (y i)).symm
    have hsumm : Summable (fun p : ℤ × (Fin n → ℤ) => g p.1 * ∏ i, g (p.2 i)) :=
      summable_mul_of_summable_norm (f := g) (g := fun y : Fin n → ℤ => ∏ i, g (y i)) hg hn
    have hG := HasSum.mul hg.of_norm.hasSum ih1 hsumm
    have h2 : HasSum (fun y : Fin (n + 1) → ℤ => ∏ i, g (y i)) ((∑' k, g k) * (∑' k, g k) ^ n) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).hasSum_iff]
      refine hG.congr_fun ?_
      intro p
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rwa [← pow_succ'] at h2

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The shift `1/2` in `UnitAddCircle = ℝ/ℤ`. -/
noncomputable abbrev half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- `θ₃(t) = ∑_{n ∈ ℤ} e^{-π n² t}` is Mathlib's `evenKernel 0`. -/
lemma hasSum_th3 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => rexp (-π * (n : ℝ) ^ 2 * t)) (evenKernel 0 t) := by
  have h := hasSum_int_evenKernel 0 ht
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [h0] at h
  simpa using h

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- `θ₂(t) = ∑_{n ∈ ℤ} e^{-π (n+1/2)² t}` is `evenKernel (1/2)`. -/
lemma hasSum_th2 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t)) (evenKernel half t) :=
  hasSum_int_evenKernel (1 / 2) ht

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- `θ₄(t) = ∑_{n ∈ ℤ} (-1)ⁿ e^{-π n² t}` is `cosKernel (1/2)`. -/
lemma hasSum_th4 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n * rexp (-π * (n : ℝ) ^ 2 * t)) (cosKernel half t) := by
  have h := hasSum_int_cosKernel (1 / 2) ht
  rw [← Complex.hasSum_ofReal]
  refine h.congr_fun fun n => ?_
  have : Complex.exp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * n) = (-1 : ℂ) ^ n := by
    rw [show 2 * (π : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * n = n * (π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [this]
  push_cast
  rfl

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The alternating half-shifted sum vanishes: `∑ₙ (-1)ⁿ e^{-π (n+1/2)² t} = 0` (the involution `n ↦ -1-n`
swaps the sign and fixes the Gaussian). -/
lemma hasSum_th2_alt {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n * rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t)) 0 := by
  set f : ℤ → ℝ := fun n => (-1 : ℝ) ^ n * rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) with hf
  have hs : Summable f := by
    refine Summable.of_norm ((hasSum_th2 ht).summable.congr fun n => ?_)
    simp only [hf, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Real.norm_eq_abs,
      Real.abs_exp]
  let e : ℤ ≃ ℤ := ⟨fun n => -1 - n, fun n => -1 - n, fun n => by ring, fun n => by ring⟩
  have h1 : ∀ n, f (e n) = - f n := by
    intro n
    have hsq : (((-1 - n : ℤ) : ℝ) + 1 / 2) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 := by push_cast; ring
    have hsg : (-1 : ℝ) ^ (-1 - n) = - (-1 : ℝ) ^ n := by
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · rw [Odd.neg_one_zpow ⟨-k - 1, by ring⟩, Even.neg_one_zpow ⟨k, by ring⟩]
      · rw [Even.neg_one_zpow ⟨-k - 1, by ring⟩, Odd.neg_one_zpow ⟨k, rfl⟩]
        ring
    simp only [hf, e, Equiv.coe_fn_mk, hsq, hsg]
    ring
  have h0 : ∑' n, f n = 0 := by
    have h := e.tsum_eq f
    simp only [h1, tsum_neg] at h
    linarith
  rw [← h0]
  exact hs.hasSum

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- Jacobi inversion for the even kernel: `ϑ_a(1/t) = √t · ϑ^{cos}_a(t)`. -/
lemma even_fe (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    evenKernel a (1 / t) = t ^ (1 / 2 : ℝ) * cosKernel a t := by
  rw [evenKernel_functional_equation, one_div_one_div, Real.div_rpow zero_le_one ht.le, Real.one_rpow,
    one_div_one_div]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- Jacobi inversion for the cosine kernel: `ϑ^{cos}_a(1/t) = √t · ϑ_a(t)`. -/
lemma cos_fe (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    cosKernel a (1 / t) = t ^ (1 / 2 : ℝ) * evenKernel a t := by
  have h := evenKernel_functional_equation a t
  have hp : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  rw [h]
  field_simp

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The E8 theta function in Jacobi form: `Θ_{E8}(t) = ½ (θ₃(t)⁸ + θ₄(t)⁸ + θ₂(t)⁸)`. -/
noncomputable def thetaE8 (t : ℝ) : ℝ :=
  (1 / 2) * (evenKernel 0 t ^ 8 + cosKernel half t ^ 8 + evenKernel half t ^ 8)

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- **The weight-4 inversion `Θ_{E8}(1/t) = t⁴ Θ_{E8}(t)`**, from the three one-variable Jacobi inversions
`θ₃(1/t) = √t θ₃(t)`, `θ₂(1/t) = √t θ₄(t)`, `θ₄(1/t) = √t θ₂(t)`. -/
theorem thetaE8_inversion {t : ℝ} (ht : 0 < t) : thetaE8 (1 / t) = t ^ 4 * thetaE8 t := by
  have h3 := even_fe 0 ht
  have h2 := even_fe half ht
  have h4 := cos_fe half ht
  rw [← evenKernel_eq_cosKernel_of_zero] at h3
  have h8 : (t ^ (1 / 2 : ℝ)) ^ 8 = t ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast]; norm_num
  unfold thetaE8
  rw [h3, h2, h4]
  simp only [mul_pow, h8]
  ring

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- **The E8 lattice in doubled coordinates `y = 2x`.** The standard coordinate model of `E₈` is
`{x ∈ ℤ⁸ ∪ (ℤ+½)⁸ : ∑ xᵢ ∈ 2ℤ}` with norm `|x|²`; in `y = 2x` this is: all `yᵢ` of the same parity and
`∑ yᵢ ≡ 0 (mod 4)`. -/
def IsE8 (y : Fin 8 → ℤ) : Prop := (∀ i, y i % 2 = y 0 % 2) ∧ (∑ i, y i) % 4 = 0

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

instance : DecidablePred IsE8 := fun y => by unfold IsE8; infer_instance

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- `4|x|² = |y|²` in doubled coordinates (an integer). -/
def nrm (y : Fin 8 → ℤ) : ℤ := ∑ i, y i ^ 2

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The E8 norm `|x|² = |y|²/4` of the lattice vector with doubled coordinates `y`. -/
noncomputable def Qe (y : Fin 8 → ℤ) : ℝ := (nrm y : ℝ) / 4

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The Gaussian `e^{-π t |x|²}`. -/
noncomputable def gau (t : ℝ) (y : Fin 8 → ℤ) : ℝ := rexp (-π * Qe y * t)

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma prod_negOne_zpow {α : Type*} (s : Finset α) (n : α → ℤ) :
    ∏ i ∈ s, (-1 : ℝ) ^ (n i) = (-1 : ℝ) ^ (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num)]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma negOne_zpow_eq (m : ℤ) : (-1 : ℝ) ^ m = if m % 2 = 0 then 1 else -1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · rw [Even.neg_one_zpow ⟨k, by ring⟩]
    have : (2 * k) % 2 = 0 := by omega
    simp [this]
  · rw [Odd.neg_one_zpow ⟨k, rfl⟩]
    have : (2 * k + 1) % 2 = 1 := by omega
    simp [this]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma exp_sum_form {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    rexp (-π * (∑ i, a i) * t) = ∏ i, rexp (-π * a i * t) := by
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma gau_even (t : ℝ) (n : Fin 8 → ℤ) :
    gau t (fun i => 2 * n i) = ∏ i, rexp (-π * ((n i : ℤ) : ℝ) ^ 2 * t) := by
  have h : Qe (fun i => 2 * n i) = ∑ i, ((n i : ℤ) : ℝ) ^ 2 := by
    simp only [Qe, nrm]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [gau, h, exp_sum_form]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma gau_odd (t : ℝ) (n : Fin 8 → ℤ) :
    gau t (fun i => 2 * n i + 1) = ∏ i, rexp (-π * (((n i : ℤ) : ℝ) + 1 / 2) ^ 2 * t) := by
  have h : Qe (fun i => 2 * n i + 1) = ∑ i, (((n i : ℤ) : ℝ) + 1 / 2) ^ 2 := by
    simp only [Qe, nrm]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [gau, h, exp_sum_form]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma sum_even (n : Fin 8 → ℤ) : ∑ i, 2 * n i = 2 * ∑ i, n i := by
  rw [Finset.mul_sum]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma sum_odd (n : Fin 8 → ℤ) : ∑ i, (2 * n i + 1) = 2 * ∑ i, n i + 8 := by
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- Absolute summability of the four one-variable theta series. -/
lemma summ3 {t : ℝ} (ht : 0 < t) : Summable fun k : ℤ => ‖rexp (-π * (k : ℝ) ^ 2 * t)‖ := by
  simpa only [Real.norm_eq_abs] using (hasSum_th3 ht).summable.abs

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma summ4 {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ => ‖(-1 : ℝ) ^ k * rexp (-π * (k : ℝ) ^ 2 * t)‖ := by
  refine (summ3 ht).congr fun k => ?_
  simp [norm_mul, norm_zpow]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma summ2 {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ => ‖rexp (-π * ((k : ℝ) + 1 / 2) ^ 2 * t)‖ := by
  simpa only [Real.norm_eq_abs] using (hasSum_th2 ht).summable.abs

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma summ2' {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ => ‖(-1 : ℝ) ^ k * rexp (-π * ((k : ℝ) + 1 / 2) ^ 2 * t)‖ := by
  refine (summ2 ht).congr fun k => ?_
  simp [norm_mul, norm_zpow]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The E8 summand: `e^{-π t |x|²}` on lattice vectors, `0` off the lattice. -/
noncomputable def E8ind (t : ℝ) (y : Fin 8 → ℤ) : ℝ := if IsE8 y then gau t y else 0

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The all-even half (`y = 2n`, `∑ n` even). -/
noncomputable def Ev (t : ℝ) (y : Fin 8 → ℤ) : ℝ :=
  if (∀ i, y i % 2 = 0) ∧ (∑ i, y i) % 4 = 0 then gau t y else 0

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The all-odd half (`y = 2n+1`, `∑ n` even). -/
noncomputable def Od (t : ℝ) (y : Fin 8 → ℤ) : ℝ :=
  if (∀ i, y i % 2 = 1) ∧ (∑ i, y i) % 4 = 0 then gau t y else 0

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma E8ind_eq (t : ℝ) (y : Fin 8 → ℤ) : E8ind t y = Ev t y + Od t y := by
  unfold E8ind Ev Od
  by_cases hE : (∀ i, y i % 2 = 0) ∧ (∑ i, y i) % 4 = 0
  · have h8 : IsE8 y := ⟨fun i => by rw [hE.1 i, hE.1 0], hE.2⟩
    have hO : ¬ ((∀ i, y i % 2 = 1) ∧ (∑ i, y i) % 4 = 0) := fun h => by
      have := hE.1 0; have := h.1 0; omega
    rw [if_pos h8, if_pos hE, if_neg hO, add_zero]
  · by_cases hO : (∀ i, y i % 2 = 1) ∧ (∑ i, y i) % 4 = 0
    · have h8 : IsE8 y := ⟨fun i => by rw [hO.1 i, hO.1 0], hO.2⟩
      rw [if_pos h8, if_neg hE, if_pos hO, zero_add]
    · have h8 : ¬ IsE8 y := by
        rintro ⟨h1, h2⟩
        rcases Int.emod_two_eq_zero_or_one (y 0) with h | h
        · exact hE ⟨fun i => by rw [h1 i, h], h2⟩
        · exact hO ⟨fun i => by rw [h1 i, h], h2⟩
      rw [if_neg h8, if_neg hE, if_neg hO, add_zero]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma hasSum_Ev {t : ℝ} (ht : 0 < t) :
    HasSum (Ev t) ((1 / 2) * (evenKernel 0 t ^ 8 + cosKernel half t ^ 8)) := by
  have hinj : Function.Injective (fun (n : Fin 8 → ℤ) i => 2 * n i) := by
    intro a b h; funext i; have := congrFun h i; simp only at this; omega
  rw [← hinj.hasSum_iff (fun y hy => ?_)]
  · have hA := hasSum_pi_prod 8 _ (summ3 ht)
    have hA' := hasSum_pi_prod 8 _ (summ4 ht)
    rw [(hasSum_th3 ht).tsum_eq] at hA
    rw [(hasSum_th4 ht).tsum_eq] at hA'
    refine ((hA.add hA').mul_left (1 / 2)).congr_fun fun n => ?_
    simp only [Function.comp, Ev, gau_even, Finset.prod_mul_distrib, prod_negOne_zpow, sum_even]
    rw [negOne_zpow_eq]
    by_cases h : (∑ i, n i) % 2 = 0
    · have : (2 * ∑ i, n i) % 4 = 0 := by omega
      simp [h, this]
      ring
    · have : ¬ (2 * ∑ i, n i) % 4 = 0 := by omega
      simp [h, this]
  · unfold Ev
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hy ⟨fun i => y i / 2, by funext i; have := h1 i; simp only; omega⟩

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma hasSum_Od {t : ℝ} (ht : 0 < t) :
    HasSum (Od t) ((1 / 2) * (evenKernel half t ^ 8 + 0 ^ 8)) := by
  have hinj : Function.Injective (fun (n : Fin 8 → ℤ) i => 2 * n i + 1) := by
    intro a b h; funext i; have := congrFun h i; simp only at this; omega
  rw [← hinj.hasSum_iff (fun y hy => ?_)]
  · have hB := hasSum_pi_prod 8 _ (summ2 ht)
    have hB' := hasSum_pi_prod 8 _ (summ2' ht)
    rw [(hasSum_th2 ht).tsum_eq] at hB
    rw [(hasSum_th2_alt ht).tsum_eq] at hB'
    refine ((hB.add hB').mul_left (1 / 2)).congr_fun fun n => ?_
    simp only [Function.comp, Od, gau_odd, Finset.prod_mul_distrib, prod_negOne_zpow, sum_odd]
    rw [negOne_zpow_eq]
    by_cases h : (∑ i, n i) % 2 = 0
    · have : (2 * ∑ i, n i + 8) % 4 = 0 := by omega
      have h1 : ∀ i, (2 * n i + 1) % 2 = 1 := fun i => by omega
      simp [h, this, h1]
      ring
    · have : ¬ (2 * ∑ i, n i + 8) % 4 = 0 := by omega
      simp [h, this]
  · unfold Od
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hy ⟨fun i => y i / 2, by funext i; have := h1 i; simp only; omega⟩

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- **The E8 lattice sum is the Jacobi expression.** For `t > 0`,
`∑_{x ∈ E8} e^{-π t |x|²} = Θ_{E8}(t) = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(t)`. -/
theorem hasSum_E8ind {t : ℝ} (ht : 0 < t) : HasSum (E8ind t) (thetaE8 t) := by
  have h := (hasSum_Ev ht).add (hasSum_Od ht)
  have e : E8ind t = fun y => Ev t y + Od t y := funext (E8ind_eq t)
  rw [e]
  convert h using 1
  unfold thetaE8
  ring

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **The Bourbaki basis of E8 in doubled coordinates.** `Φ v = ∑ⱼ vⱼ · (2αⱼ)` where `αⱼ` are the simple roots,
labelled so that the Dynkin diagram is Mathlib's `CartanMatrix.E₈` (edges `0–2, 1–3, 2–3, 3–4, 4–5, 5–6, 6–7`):
`α₀ = ½(e₁−e₂−⋯−e₇+e₈)`, `α₁ = e₁+e₂`, `α₂ = e₂−e₁`, `α₃ = e₃−e₂`, `α₄ = e₄−e₃`, `α₅ = e₅−e₄`, `α₆ = e₆−e₅`,
`α₇ = e₇−e₆`. -/
def Φ (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![v 0 + 2 * v 1 - 2 * v 2, -v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3, -v 0 + 2 * v 3 - 2 * v 4,
    -v 0 + 2 * v 4 - 2 * v 5, -v 0 + 2 * v 5 - 2 * v 6, -v 0 + 2 * v 6 - 2 * v 7, -v 0 + 2 * v 7, v 0]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- The integral inverse of `Φ` on the lattice (the divisions are exact on `IsE8` vectors). -/
def Ψ (y : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![y 7, (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + 5 * y 7) / 4,
    (-y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + 7 * y 7) / 4,
    (y 2 + y 3 + y 4 + y 5 + y 6 + 5 * y 7) / 2, (y 3 + y 4 + y 5 + y 6 + 4 * y 7) / 2,
    (y 4 + y 5 + y 6 + 3 * y 7) / 2, (y 5 + y 6 + 2 * y 7) / 2, (y 6 + y 7) / 2]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

lemma Φ_isE8 (v : Fin 8 → ℤ) : IsE8 (Φ v) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [Φ]
  · simp [Φ, Fin.sum_univ_eight]; omega

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

lemma Ψ_Φ (v : Fin 8 → ℤ) : Ψ (Φ v) = v := by
  funext i
  fin_cases i <;> simp [Φ, Ψ] <;> omega

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

lemma Φ_Ψ {y : Fin 8 → ℤ} (h : IsE8 y) : Φ (Ψ y) = y := by
  have h1 := h.1 1; have h2 := h.1 2; have h3 := h.1 3; have h4 := h.1 4; have h5 := h.1 5
  have h6 := h.1 6; have h7 := h.1 7; have hs := h.2
  simp only [Fin.sum_univ_eight] at hs
  funext i
  fin_cases i <;> simp [Φ, Ψ] <;> omega

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- The doubled-coordinate norm `|Φ v|²` is `4 vᵀ E₈ v`: the lattice `Φ(ℤ⁸)` has Gram matrix the E₈ Cartan matrix. -/
lemma nrm_Φ (v : Fin 8 → ℤ) : nrm (Φ v) = 4 * (v ⬝ᵥ (E₈ *ᵥ v)) := by
  simp [nrm, Φ, dotProduct, mulVec, E₈, Fin.sum_univ_succ]
  ring

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]

/-- The nonzero part of the theta series of a family of norms `q`: `∑ₓ e^{-π q(x) t}`. -/
noncomputable def thetaP (q : ι → ℝ) (t : ℝ) : ℝ := ∑' x, rexp (-π * q x * t)

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]

/-- Hypotheses on a family of norms `q` of the nonzero vectors of a lattice: every norm is `≥ 1`, the theta series
converges for every `t > 0`, and `Θ(1/t) = t^4 Θ(t)` where `Θ = 1 + thetaP`. -/
structure ThetaData (q : ι → ℝ) : Prop where
  one_le : ∀ x, 1 ≤ q x
  summable : ∀ t : ℝ, 0 < t → Summable fun x => rexp (-π * q x * t)
  feq : ∀ t : ℝ, 0 < t →
    1 + ∑' x, rexp (-π * q x * (1 / t)) = t ^ 4 * (1 + ∑' x, rexp (-π * q x * t))

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

lemma thetaP_nonneg (t : ℝ) : 0 ≤ thetaP q t := tsum_nonneg fun _ => (Real.exp_pos _).le

end

end RH.E8Absorption

namespace RH.E8Absorption

section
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

end RH.E8Absorption

namespace RH.E8Absorption

section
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

end RH.E8Absorption

namespace RH.E8Absorption

section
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

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- **The weak FE-pair of a lattice theta series**: `f = g = Θ = 1 + thetaP`, weight `k = 4`, root number `ε = 1`,
constant terms `f₀ = g₀ = 1`. -/
noncomputable def thetaFE (hd : ThetaData q) : WeakFEPair ℂ where
  f := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  g := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  k := 4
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
    have : (1 + thetaP q (1 / x) : ℝ) = x ^ (4 : ℝ) * (1 + thetaP q x) := by
      simpa [thetaP, Real.rpow_natCast] using h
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

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- The Epstein zeta function of the family `q`: `Z(w) = ∑ₓ q(x)^{-w}` (absolutely convergent for `Re w > 4`
under `ThetaData`, `summable_rpow`). -/
noncomputable def epstein (q : ι → ℝ) (w : ℂ) : ℂ := ∑' x, ((q x : ℝ) : ℂ) ^ (-w)

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- The periodized ground state `P(u) = ∑ₓ e^{-π u² q(x)}` (the sum over the nonzero vectors). -/
noncomputable def periodized (q : ι → ℝ) (u : ℝ) : ℝ := thetaP q (u ^ 2)

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- The regularised periodized ground state: subtract the pole `u^{-8}` at `0`. -/
noncomputable def periodizedReg (q : ι → ℝ) (u : ℝ) : ℝ := periodized q u - (u ^ 8)⁻¹

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- `ThetaData` transports along a relabelling of the index set. -/
theorem ThetaData.comp_equiv {κ : Type*} [Countable κ] (e : κ ≃ ι) (hd : ThetaData q) :
    ThetaData (fun k => q (e k)) where
  one_le k := hd.one_le _
  summable t ht := (e.summable_iff (f := fun x => rexp (-π * q x * t))).mpr (hd.summable t ht)
  feq t ht := by
    have h := hd.feq t ht
    rwa [← e.tsum_eq (fun x => rexp (-π * q x * (1 / t))),
      ← e.tsum_eq (fun x => rexp (-π * q x * t))] at h

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics

/-- The nonzero vectors of the E8 lattice (doubled coordinates). -/
abbrev E8Nz : Type := {y : Fin 8 → ℤ // IsE8 y ∧ y ≠ 0}

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics

/-- Every nonzero E8 vector has norm `|x|² ≥ 1` (in fact `≥ 2`): `|y|² ≥ 4` in doubled coordinates. -/
lemma four_le_nrm {y : Fin 8 → ℤ} (h : IsE8 y) (hy : y ≠ 0) : 4 ≤ nrm y := by
  have hsq : ∀ i, 0 ≤ y i ^ 2 := fun i => sq_nonneg _
  rcases Int.emod_two_eq_zero_or_one (y 0) with h0 | h0
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy (funext hcon)
    have hev : y i % 2 = 0 := by rw [h.1 i, h0]
    have h4 : 4 ≤ y i ^ 2 := by
      obtain ⟨k, hk⟩ : ∃ k, y i = 2 * k := ⟨y i / 2, by omega⟩
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hi hk
      have : 0 < k ^ 2 := by positivity
      rw [hk]; nlinarith
    exact h4.trans (Finset.single_le_sum (fun j _ => hsq j) (Finset.mem_univ i))
  · have h1 : ∀ i, 1 ≤ y i ^ 2 := fun i => by
      have hi : y i ≠ 0 := fun h' => by have := h.1 i; omega
      have : 0 < y i ^ 2 := by positivity
      omega
    have : ∑ _i : Fin 8, (1 : ℤ) ≤ nrm y := Finset.sum_le_sum fun i _ => h1 i
    simp at this
    omega

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics

lemma one_le_Qe {y : Fin 8 → ℤ} (h : IsE8 y) (hy : y ≠ 0) : 1 ≤ Qe y := by
  have := four_le_nrm h hy
  unfold Qe
  have : (4 : ℝ) ≤ (nrm y : ℝ) := by exact_mod_cast this
  linarith

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics

lemma E8ind_zero (t : ℝ) : E8ind t 0 = 1 := by
  have : IsE8 (0 : Fin 8 → ℤ) := ⟨fun i => by simp, by simp⟩
  simp [E8ind, this, gau, Qe, nrm]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics

/-- The sum over the nonzero E8 vectors is `Θ_{E8}(t) − 1`. -/
lemma hasSum_E8Nz {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : E8Nz => rexp (-π * Qe x.1 * t)) (thetaE8 t - 1) := by
  have h := hasSum_ite_sub_hasSum (hasSum_E8ind ht) 0
  rw [E8ind_zero] at h
  have hS : (fun y : Fin 8 → ℤ => if y = 0 then 0 else E8ind t y) =
      {y : Fin 8 → ℤ | IsE8 y ∧ y ≠ 0}.indicator (gau t) := by
    funext y
    by_cases h0 : y = 0
    · simp [h0]
    · by_cases h8 : IsE8 y <;> simp [h0, h8, E8ind, Set.indicator]
  rw [hS] at h
  exact (hasSum_subtype_iff_indicator (f := gau t)
    (s := {y : Fin 8 → ℤ | IsE8 y ∧ y ≠ 0})).mpr h

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics

/-- **Step 2 package.** The nonzero E8 vectors with their norms `|x|²` satisfy `ThetaData`: norms `≥ 1`, convergent
theta series, and the weight-4 inversion `Θ(1/t) = t⁴ Θ(t)`. -/
theorem e8_thetaData : ThetaData (fun x : E8Nz => Qe x.1) where
  one_le := fun x => one_le_Qe x.2.1 x.2.2
  summable := fun t ht => (hasSum_E8Nz ht).summable
  feq := fun t ht => by
    have h1 := (hasSum_E8Nz (one_div_pos.mpr ht)).tsum_eq
    have h2 := (hasSum_E8Nz ht).tsum_eq
    rw [h1, h2, thetaE8_inversion ht]
    ring

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- The nonzero vectors of `ℤ⁸`, the index set of the E8 Epstein series in Cartan coordinates. -/
abbrev ZNz : Type := {v : Fin 8 → ℤ // v ≠ 0}

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **The E8 quadratic form** `Q(v) = vᵀ E₈ v`, `E₈ = CartanMatrix.E₈` (even, unimodular, positive definite). -/
noncomputable def Qz (v : ZNz) : ℝ := ((v.1 ⬝ᵥ (E₈ *ᵥ v.1) : ℤ) : ℝ)

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

lemma Φ_zero : Φ (0 : Fin 8 → ℤ) = 0 := by funext i; fin_cases i <;> simp [Φ]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

lemma Ψ_zero : Ψ (0 : Fin 8 → ℤ) = 0 := by funext i; fin_cases i <;> simp [Ψ]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **The Gram equivalence.** `v ↦ Φ v` identifies the nonzero vectors of `ℤ⁸` with the nonzero vectors of the
coordinate model of E8, and `Qe (Φ v) = vᵀ E₈ v`. -/
def eZ : ZNz ≃ E8Nz where
  toFun v := ⟨Φ v.1, Φ_isE8 _, fun h => v.2 (by
    have := Ψ_Φ v.1; rw [h, Ψ_zero] at this; exact this.symm)⟩
  invFun y := ⟨Ψ y.1, fun h => y.2.2 (by
    have := Φ_Ψ y.2.1; rw [h, Φ_zero] at this; exact this.symm)⟩
  left_inv v := Subtype.ext (Ψ_Φ v.1)
  right_inv y := Subtype.ext (Φ_Ψ y.2.1)

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

lemma Qe_eZ (v : ZNz) : Qe (eZ v).1 = Qz v := by
  simp only [eZ, Equiv.coe_fn_mk, Qe, nrm_Φ, Qz]
  push_cast
  ring

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **Step 2.** The nonzero vectors of `ℤ⁸` with the E8 form `Q = vᵀE₈v` satisfy `ThetaData`: `Q ≥ 1`, convergent
theta series, and `Θ(1/t) = t⁴ Θ(t)` for `Θ(t) = ∑_{v ∈ ℤ⁸} e^{-π t Q(v)}`. -/
theorem e8Z_thetaData : ThetaData Qz := by
  have h := e8_thetaData.comp_equiv eZ
  have e : (fun k : ZNz => Qe (eZ k).1) = Qz := funext Qe_eZ
  rwa [e] at h

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **Even norms.** `vᵀ E₈ v` is an even integer for every `v ∈ ℤ⁸` (explicitly `2(∑ vᵢ² − ∑_{edges} vᵢvⱼ)`). -/
theorem Qz_even (v : Fin 8 → ℤ) : ∃ m : ℤ, v ⬝ᵥ (E₈ *ᵥ v) = 2 * m :=
  ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2
    - (v 0 * v 2 + v 1 * v 3 + v 2 * v 3 + v 3 * v 4 + v 4 * v 5 + v 5 * v 6 + v 6 * v 7), by
    simp [dotProduct, mulVec, E₈, Fin.sum_univ_succ]
    ring⟩

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **Minimal norm.** Every nonzero `v ∈ ℤ⁸` has `vᵀ E₈ v ≥ 2` (from the coordinate model and evenness). -/
theorem two_le_Qz (v : ZNz) : 2 ≤ v.1 ⬝ᵥ (E₈ *ᵥ v.1) := by
  have h := four_le_nrm (Φ_isE8 v.1) ((eZ v).2.2)
  rw [nrm_Φ] at h
  obtain ⟨m, hm⟩ := Qz_even v.1
  omega

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- The E8 weak FE-pair. -/
noncomputable def E8FE : WeakFEPair ℂ := thetaFE e8Z_thetaData

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **The E8 Epstein zeta function** `Z_{E8}(w) = ∑_{v ∈ ℤ⁸∖0} (vᵀ E₈ v)^{-w}` (convergent for `Re w > 4`). -/
noncomputable def ZE8 (w : ℂ) : ℂ := epstein Qz w

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **The E8 absorption state** `P₈(u) = ∑_{v ∈ ℤ⁸∖0} e^{-π u² Q(v)}`, the periodization of the 8-dimensional
Gaussian ground state over the E8 lattice (without the normalisation `2^{8/4}` of `ξ₈`, a constant factor `4`). -/
noncomputable def P8 (u : ℝ) : ℝ := periodized Qz u

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- The regularised absorption state `P₈(u) − u^{-8}`. -/
noncomputable def P8reg (u : ℝ) : ℝ := periodizedReg Qz u

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **The theta function of E8 is the Jacobi expression**: `1 + ∑_{v ≠ 0} e^{-π t Q(v)} = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(t)`. -/
theorem theta_E8_eq_jacobi {t : ℝ} (ht : 0 < t) : 1 + thetaP Qz t = thetaE8 t := by
  have h := (hasSum_E8Nz ht).tsum_eq
  have := eZ.tsum_eq (fun y : E8Nz => rexp (-π * Qe y.1 * t))
  have e : (fun v : ZNz => rexp (-π * Qe (eZ v).1 * t)) = fun v => rexp (-π * Qz v * t) := by
    funext v; rw [Qe_eZ]
  simp only [e] at this
  unfold thetaP
  rw [this, h]; ring

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **Step 2: the weight-4 theta functional equation of E8**, `Θ(1/t) = t⁴ Θ(t)`, with `Θ = 1 + ∑_{v≠0}`. -/
theorem theta_E8_inversion {t : ℝ} (ht : 0 < t) :
    1 + thetaP Qz (1 / t) = t ^ 4 * (1 + thetaP Qz t) := by
  rw [theta_E8_eq_jacobi ht, theta_E8_eq_jacobi (one_div_pos.mpr ht), thetaE8_inversion ht]

end

end RH.E8Absorption

namespace RH.E8Absorption

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **The absorption-spectrum functional.** `Λ₈(s) := ½ Λ_{E8}(s/2)`, so `𝓜P₈ = Λ₈` for `Re s > 8`. -/
noncomputable def Λ8 (s : ℂ) : ℂ := (1 / 2 : ℂ) * E8FE.Λ (s / 2)

end

end RH.E8Absorption
