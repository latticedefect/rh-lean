-- GENERATED definitions from intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean@bd7a14c3 (whole file except the chunks of the pasted duplicates (config spans); commit bd7a14c3, Jacobi four squares and the D = 4 rung) :: RH.Plans.DLadder.Four.hq, RH.Plans.DLadder.Four.hq_re, RH.Plans.DLadder.Four.hq_imI, RH.Plans.DLadder.Four.hq_imJ, RH.Plans.DLadder.Four.hq_imK, RH.Plans.DLadder.Four.hq_mul, RH.Plans.DLadder.Four.hq_add, RH.Plans.DLadder.Four.hq_neg, RH.Plans.DLadder.Four.Hur, RH.Plans.DLadder.Four.ℌ, RH.Plans.DLadder.Four.exists_crd, RH.Plans.DLadder.Four.crd, RH.Plans.DLadder.Four.crd_spec, RH.Plans.DLadder.Four.ofC, RH.Plans.DLadder.Four.ofC_val, RH.Plans.DLadder.Four.eq_ofC, RH.Plans.DLadder.Four.hnorm, RH.Plans.DLadder.Four.hnorm_nonneg, RH.Plans.DLadder.Four.normSq_hq, RH.Plans.DLadder.Four.nrm, RH.Plans.DLadder.Four.nrm_cast, RH.Plans.DLadder.Four.nrm_ofC, RH.Plans.DLadder.Four.nrm_crd, RH.Plans.DLadder.Four.crd_injective, RH.Plans.DLadder.Four.abs_le_of_sq_le, RH.Plans.DLadder.Four.crd_mem_box, RH.Plans.DLadder.Four.S_finite, RH.Plans.DLadder.Four.S, RH.Plans.DLadder.Four.V4, RH.Plans.DLadder.Four.sq4, RH.Plans.DLadder.Four.Fo, RH.Plans.DLadder.Four.ThetaData, RH.Plans.DLadder.Four.ThetaData.mk, RH.Plans.DLadder.Four.ThetaData.one_le, RH.Plans.DLadder.Four.ThetaData.summable, RH.Plans.DLadder.Four.ThetaData.feq, RH.Plans.DLadder.Four.thetaP_le, RH.Plans.DLadder.Four.thetaP_isBigO, RH.Plans.DLadder.Four.continuousOn_thetaP, RH.Plans.DLadder.Four.thetaFE, RH.Plans.DLadder.Four.periodizedReg, RH.Plans.DLadder.Four.Z4_inversion, RH.Plans.DLadder.Four.N4, RH.Plans.DLadder.Four.hasSum_mul_pair, RH.Plans.DLadder.Four.hasSum_Z4, RH.Plans.DLadder.Four.Z4Nz, RH.Plans.DLadder.Four.Q4, RH.Plans.DLadder.Four.hasSum_Z4Nz, RH.Plans.DLadder.Four.one_le_N4, RH.Plans.DLadder.Four.z4_thetaData, RH.Plans.DLadder.Four.Z4FE, RH.Plans.DLadder.Four.ZZ4, RH.Plans.DLadder.Four.P4reg, RH.Plans.DLadder.Four.Λ4
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean; laid out at the pin as module Plans.Nov02.DLadderFour = config preamble + lines 1-1587, 1618-1618, 1624-1624, 1642-1642, 1659-1659, 1688-1694, 1697-1707, 1709-1779, 1786-1833, 1837-1863, 1868-1868, 1873-1873, 1883-1883, 1886-1949, 1957-1962, 1968-2491 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_E8Absorption
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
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
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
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
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Prod
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.Divisors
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
import Mathlib.Order.Interval.Finset.Defs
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

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

/-- The quaternion `(m + s/2) + (n + s/2) i + (r + s/2) j + (s/2) k = m + n i + r j + s ω`, `ω = (1+i+j+k)/2`. -/
def hq (m n r s : ℤ) : ℍ[ℚ] := ⟨(m : ℚ) + s / 2, (n : ℚ) + s / 2, (r : ℚ) + s / 2, (s : ℚ) / 2⟩

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

@[simp] lemma hq_re (m n r s : ℤ) : (hq m n r s).re = (m : ℚ) + s / 2 := rfl

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

@[simp] lemma hq_imI (m n r s : ℤ) : (hq m n r s).imI = (n : ℚ) + s / 2 := rfl

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

@[simp] lemma hq_imJ (m n r s : ℤ) : (hq m n r s).imJ = (r : ℚ) + s / 2 := rfl

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

@[simp] lemma hq_imK (m n r s : ℤ) : (hq m n r s).imK = (s : ℚ) / 2 := rfl

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma hq_mul (m n r s m' n' r' s' : ℤ) :
    hq m n r s * hq m' n' r' s' =
      hq (m * m' - n * n' - n * r' - n * s' + r * n' - r * r' - s * r' - s * s')
        (m * n' + n * m' - n * r' + r * n' + r * s' + s * n' - s * r')
        (m * r' - n * r' - n * s' + r * m' + r * n' + r * s' + s * n')
        (m * s' + 2 * n * r' + n * s' - 2 * r * n' - r * s' + s * m' - s * n' + s * r' + s * s') := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hq_re, hq_imI,
      hq_imJ, hq_imK] <;> push_cast <;> ring

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma hq_add (m n r s m' n' r' s' : ℤ) :
    hq m n r s + hq m' n' r' s' = hq (m + m') (n + n') (r + r') (s + s') := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, hq_re, hq_imI,
      hq_imJ, hq_imK] <;> push_cast <;> ring

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma hq_neg (m n r s : ℤ) : -hq m n r s = hq (-m) (-n) (-r) (-s) := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, hq_re, hq_imI,
      hq_imJ, hq_imK] <;> push_cast <;> ring

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

/-- The Hurwitz order: `ℤ`-span of `1, i, j, ω`. -/
def Hur : Subring ℍ[ℚ] where
  carrier := {q | ∃ m n r s : ℤ, q = hq m n r s}
  mul_mem' := by
    rintro _ _ ⟨m, n, r, s, rfl⟩ ⟨m', n', r', s', rfl⟩
    exact ⟨_, _, _, _, hq_mul _ _ _ _ _ _ _ _⟩
  one_mem' := ⟨1, 0, 0, 0, by apply Quaternion.ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, r, s, rfl⟩ ⟨m', n', r', s', rfl⟩
    exact ⟨_, _, _, _, hq_add _ _ _ _ _ _ _ _⟩
  zero_mem' := ⟨0, 0, 0, 0, by apply Quaternion.ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, r, s, rfl⟩
    exact ⟨_, _, _, _, hq_neg _ _ _ _⟩

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

/-- The Hurwitz quaternions. -/
abbrev ℌ : Type := ↥Hur

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma exists_crd (x : ℌ) : ∃ c : ℤ × ℤ × ℤ × ℤ, (x : ℍ[ℚ]) = hq c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  obtain ⟨m, n, r, s, h⟩ := x.2
  exact ⟨(m, n, r, s), h⟩

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

/-- Integer coordinates `(m, n, r, s)` of a Hurwitz quaternion, `x = m + n i + r j + s ω`. -/
noncomputable def crd (x : ℌ) : ℤ × ℤ × ℤ × ℤ := Classical.choose (exists_crd x)

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma crd_spec (x : ℌ) :
    (x : ℍ[ℚ]) = hq (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2 := Classical.choose_spec (exists_crd x)

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

/-- The Hurwitz quaternion `m + n i + r j + s ω`. -/
def ofC (m n r s : ℤ) : ℌ := ⟨hq m n r s, ⟨m, n, r, s, rfl⟩⟩

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

@[simp] lemma ofC_val (m n r s : ℤ) : (ofC m n r s : ℍ[ℚ]) = hq m n r s := rfl

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma eq_ofC (x : ℌ) : x = ofC (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2 :=
  Subtype.ext (crd_spec x)

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

/-- The (integer) norm form `4 N(m + n i + r j + s ω) = (2m+s)² + (2n+s)² + (2r+s)² + s²`. -/
def hnorm (m n r s : ℤ) : ℤ := m ^ 2 + n ^ 2 + r ^ 2 + s ^ 2 + m * s + n * s + r * s

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma hnorm_nonneg (m n r s : ℤ) : 0 ≤ hnorm m n r s := by
  unfold hnorm
  nlinarith [sq_nonneg (2 * m + s), sq_nonneg (2 * n + s), sq_nonneg (2 * r + s), sq_nonneg s]

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma normSq_hq (m n r s : ℤ) : Quaternion.normSq (hq m n r s) = ((hnorm m n r s : ℤ) : ℚ) := by
  rw [Quaternion.normSq_def']
  simp only [hq_re, hq_imI, hq_imJ, hq_imK, hnorm]
  push_cast
  ring

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

/-- The norm of a Hurwitz quaternion, a natural number. -/
noncomputable def nrm (x : ℌ) : ℕ := (hnorm (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2).toNat

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma nrm_cast (x : ℌ) : ((nrm x : ℕ) : ℚ) = Quaternion.normSq (x : ℍ[ℚ]) := by
  rw [crd_spec x, normSq_hq]
  have := hnorm_nonneg (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2
  unfold nrm
  rw [← Int.cast_natCast, Int.toNat_of_nonneg this]

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma nrm_ofC (m n r s : ℤ) : ((nrm (ofC m n r s) : ℕ) : ℤ) = hnorm m n r s := by
  have h := nrm_cast (ofC m n r s)
  rw [ofC_val, normSq_hq] at h
  exact_mod_cast h

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma nrm_crd (x : ℌ) :
    ((nrm x : ℕ) : ℤ) = hnorm (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2 := by
  conv_lhs => rw [eq_ofC x]
  exact nrm_ofC _ _ _ _

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma crd_injective : Function.Injective crd := by
  intro x y h
  calc x = ofC (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2 := eq_ofC x
    _ = ofC (crd y).1 (crd y).2.1 (crd y).2.2.1 (crd y).2.2.2 := by rw [h]
    _ = y := (eq_ofC y).symm

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma abs_le_of_sq_le (a : ℤ) (k : ℕ) (h : a ^ 2 ≤ 4 * k) : -(2 * (k : ℤ)) ≤ a ∧ a ≤ 2 * k := by
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  constructor <;> by_contra hc <;> push Not at hc <;> nlinarith

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma crd_mem_box {x : ℌ} {k : ℕ} (h : nrm x = k) :
    crd x ∈ (Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ
      Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ Finset.Icc (-(2 * (k : ℤ))) (2 * k) :
        Finset (ℤ × ℤ × ℤ × ℤ)) := by
  have h1 := nrm_crd x
  rw [h] at h1
  generalize crd x = c at h1 ⊢
  obtain ⟨m, n, r, s⟩ := c
  unfold hnorm at h1
  simp only [Finset.mem_product, Finset.mem_Icc]
  simp only at h1 ⊢
  have ha := abs_le_of_sq_le (2 * m + s) k (by nlinarith [sq_nonneg (2 * n + s), sq_nonneg (2 * r + s), sq_nonneg s])
  have hb := abs_le_of_sq_le (2 * n + s) k (by nlinarith [sq_nonneg (2 * m + s), sq_nonneg (2 * r + s), sq_nonneg s])
  have hc := abs_le_of_sq_le (2 * r + s) k (by nlinarith [sq_nonneg (2 * n + s), sq_nonneg (2 * m + s), sq_nonneg s])
  have hd := abs_le_of_sq_le s k (by nlinarith [sq_nonneg (2 * n + s), sq_nonneg (2 * r + s), sq_nonneg (2 * m + s)])
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

lemma S_finite (k : ℕ) : {x : ℌ | nrm x = k}.Finite := by
  refine Set.Finite.of_injOn (f := crd) (t := ↑(Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ
    Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ
      Finset.Icc (-(2 * (k : ℤ))) (2 * k) : Finset (ℤ × ℤ × ℤ × ℤ))) ?_ crd_injective.injOn (Finset.finite_toSet _)
  intro x hx
  exact crd_mem_box hx

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

/-- The Hurwitz quaternions of norm `k`. -/
noncomputable def S (k : ℕ) : Finset ℌ := (S_finite k).toFinset

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

/-- Points of `ℤ⁴`. -/
abbrev V4 : Type := ℤ × ℤ × ℤ × ℤ

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion

/-- The sum of four squares. -/
def sq4 (v : V4) : ℤ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Quaternion
open ArithmeticFunction

/-- The sum of the odd divisors. -/
def Fo (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter Odd, d

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]

/-- Hypotheses on a family of norms `q` of the nonzero vectors of a lattice: every norm is `≥ 1`, the theta series
converges for every `t > 0`, and `Θ(1/t) = t^2 Θ(t)` where `Θ = 1 + thetaP`. -/
structure ThetaData (q : ι → ℝ) : Prop where
  one_le : ∀ x, 1 ≤ q x
  summable : ∀ t : ℝ, 0 < t → Summable fun x => rexp (-π * q x * t)
  feq : ∀ t : ℝ, 0 < t →
    1 + ∑' x, rexp (-π * q x * (1 / t)) = t ^ 2 * (1 + ∑' x, rexp (-π * q x * t))

end

end RH.DLadder.Four

namespace RH.DLadder.Four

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

end RH.DLadder.Four

namespace RH.DLadder.Four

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

end RH.DLadder.Four

namespace RH.DLadder.Four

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

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- **The weak FE-pair of a lattice theta series**: `f = g = Θ = 1 + thetaP`, weight `k = 2`, root number `ε = 1`,
constant terms `f₀ = g₀ = 1`. -/
noncomputable def thetaFE (hd : ThetaData q) : WeakFEPair ℂ where
  f := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  g := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  k := 2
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
    have : (1 + thetaP q (1 / x) : ℝ) = x ^ (2 : ℝ) * (1 + thetaP q x) := by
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

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- The regularised periodized ground state: subtract the pole `u^{-4}` at `0`. -/
noncomputable def periodizedReg (q : ι → ℝ) (u : ℝ) : ℝ := periodized q u - (u ^ 4)⁻¹

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- `D = 4`: `Θ_{ℤ⁴}(1/t) = t² Θ_{ℤ⁴}(t)`, weight 2, with `Θ_{ℤ⁴} = θ₃⁴`. -/
theorem Z4_inversion {t : ℝ} (ht : 0 < t) : evenKernel 0 (1 / t) ^ 4 = t ^ 2 * evenKernel 0 t ^ 4 := by
  have h3 := even_fe 0 ht
  rw [← evenKernel_eq_cosKernel_of_zero] at h3
  rw [h3, mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast]; norm_num

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The norm `a² + b² + c² + d²` of a point of `ℤ⁴`, as a real number. -/
def N4 (v : V4) : ℝ := ((sq4 v : ℤ) : ℝ)

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma hasSum_mul_pair {ι κ : Type*} (f : ι → ℝ) (g : κ → ℝ) {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) : HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) := by
  have hfn : Summable fun i => ‖f i‖ := hf.summable.congr (fun i => (Real.norm_of_nonneg (hf0 i)).symm)
  have hgn : Summable fun j => ‖g j‖ := hg.summable.congr (fun j => (Real.norm_of_nonneg (hg0 j)).symm)
  exact hf.mul hg (summable_mul_of_summable_norm hfn hgn)

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- **`Θ_{ℤ⁴} = θ₃⁴`**: `∑_{v ∈ ℤ⁴} e^{-π t |v|²} = θ₃(t)⁴`. -/
theorem hasSum_Z4 {t : ℝ} (ht : 0 < t) :
    HasSum (fun v : V4 => rexp (-π * N4 v * t)) (evenKernel 0 t ^ 4) := by
  have h2 := hasSum_mul_pair _ _ (hasSum_th3 ht) (hasSum_th3 ht) (fun i => (Real.exp_pos _).le)
    (fun i => (Real.exp_pos _).le)
  have h4 := hasSum_mul_pair _ _ h2 h2 (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have e : evenKernel 0 t ^ 4 = (evenKernel 0 t * evenKernel 0 t) * (evenKernel 0 t * evenKernel 0 t) := by ring
  rw [e]
  have key : HasSum ((fun v : V4 => rexp (-π * N4 v * t)) ∘ (Equiv.prodAssoc ℤ ℤ (ℤ × ℤ)))
      ((evenKernel 0 t * evenKernel 0 t) * (evenKernel 0 t * evenKernel 0 t)) := by
    refine h4.congr_fun fun q => ?_
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
    simp only [Function.comp, Equiv.prodAssoc_apply, N4, sq4]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  exact (Equiv.hasSum_iff _).mp key

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- Nonzero points of `ℤ⁴`. -/
abbrev Z4Nz : Type := {v : V4 // v ≠ 0}

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- The norm on nonzero points. -/
def Q4 (v : Z4Nz) : ℝ := N4 v.1

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma hasSum_Z4Nz {t : ℝ} (ht : 0 < t) :
    HasSum (fun v : Z4Nz => rexp (-π * Q4 v * t)) (evenKernel 0 t ^ 4 - 1) := by
  have h := hasSum_ite_sub_hasSum (hasSum_Z4 ht) 0
  have h0 : rexp (-π * N4 0 * t) = 1 := by simp [N4, sq4]
  rw [h0] at h
  have hS : (fun y : V4 => if y = 0 then 0 else rexp (-π * N4 y * t)) =
      {y : V4 | y ≠ 0}.indicator (fun y => rexp (-π * N4 y * t)) := by
    funext y
    by_cases hy : y = 0 <;> simp [Set.indicator, hy]
  rw [hS] at h
  exact (hasSum_subtype_iff_indicator (f := fun y : V4 => rexp (-π * N4 y * t))
    (s := {y : V4 | y ≠ 0})).mpr h

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

lemma one_le_N4 {v : V4} (hv : v ≠ 0) : 1 ≤ N4 v := by
  obtain ⟨a, b, c, d⟩ := v
  have : (1 : ℤ) ≤ sq4 (a, b, c, d) := by
    by_contra hc
    have h1 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 := by
      unfold sq4 at hc; simp only [] at hc
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hc' : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    exact hv (by simp [ha, hb, hc', hd])
  unfold N4
  exact_mod_cast this

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open HurwitzZeta

/-- **Theta data for `ℤ⁴`**: `Q ≥ 1` on nonzero points, convergent theta series, and `Θ(1/t) = t² Θ(t)`. -/
theorem z4_thetaData : ThetaData Q4 where
  one_le := fun v => one_le_N4 v.2
  summable := fun t ht => (hasSum_Z4Nz ht).summable
  feq := fun t ht => by
    have h1 := (hasSum_Z4Nz (one_div_pos.mpr ht)).tsum_eq
    have h2 := (hasSum_Z4Nz ht).tsum_eq
    rw [h1, h2, Z4_inversion ht]
    ring

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- The `ℤ⁴` weak FE-pair. -/
noncomputable def Z4FE : WeakFEPair ℂ := thetaFE z4_thetaData

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- **The Epstein zeta function of `ℤ⁴`**: `Z_{ℤ⁴}(w) = ∑_{v ≠ 0} |v|^{-2w}` (for `Re w > 2`). -/
noncomputable def ZZ4 (w : ℂ) : ℂ := epstein Q4 w

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- The regularised `D = 4` absorption state `P₄(u) − u^{-4}`. -/
noncomputable def P4reg (u : ℝ) : ℝ := periodizedReg Q4 u

end

end RH.DLadder.Four

namespace RH.DLadder.Four

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- **The `D = 4` absorption-spectrum functional** `Λ₄(s) = ½ Λ_{ℤ⁴}(s/2)`. -/
noncomputable def Λ4 (s : ℂ) : ℂ := (1 / 2 : ℂ) * Z4FE.Λ (s / 2)

end

end RH.DLadder.Four
