-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripLevel.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.StripLevel.F_differentiableOn
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['a_zero', 'completed_differentiable', 'completed_eq_mellin', 'exp_term', 'mellin_indicator_Ioi_one', 'norm_coeff_le', 'norm_coeff_le_deligne', 'norm_le_sq', 'rate_pos', 'tail_mellin', 'theta_bound', 'theta_continuousOn'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_F_differentiableOn.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Max
import Mathlib.Order.RelClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

-- ---- from Theta.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Theta

/-! ### Auxiliary analysis of the theta functions and the split Mellin integral -/

namespace ThetaAux

open Set

/-- A coefficient sequence with the `n^{3/2}` bound vanishes at `0`. -/
private lemma a_zero {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) : a 0 = 0 := by
  have h := hb 0
  rw [Nat.cast_zero, Real.zero_rpow (by norm_num)] at h
  simpa using h

private lemma norm_le_sq {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) (n : ℕ) :
    ‖a n‖ ≤ 6 * (n : ℝ) ^ 2 := by
  refine (hb n).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [Real.rpow_natCast] at this
    linarith

private lemma rate_pos {q : ℝ} (hq : 0 < q) : 0 < 2 * π / Real.sqrt q := by
  have := Real.sqrt_pos.mpr hq
  positivity

private lemma exp_term (q t : ℝ) (n : ℕ) :
    Real.exp (-2 * π * n * t / Real.sqrt q) = Real.exp (-(2 * π / Real.sqrt q * t) * n) := by
  congr 1; ring

/-- **Exponential decay of the theta function on `[1, ∞)`.** -/
private lemma theta_bound {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) {t : ℝ} (ht : 1 ≤ t) :
    ‖theta a q t‖ ≤
      (6 * Real.exp (2 * π / Real.sqrt q) *
        ∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-(2 * π / Real.sqrt q) * n)) *
        Real.exp (-(2 * π / Real.sqrt q) * t) := by
  set ρ := 2 * π / Real.sqrt q with hρdef
  have hρ : 0 < ρ := rate_pos hq
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-ρ * n) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 hρ
  have hterm : ∀ n : ℕ, ‖a n * (Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ)‖ ≤
      (6 * Real.exp ρ * Real.exp (-ρ * t)) * ((n : ℝ) ^ 2 * Real.exp (-ρ * n)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [a_zero hb]; simp only [zero_mul, norm_zero]; positivity
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, exp_term]
      have hexp : Real.exp (-(ρ * t) * n) ≤ Real.exp ρ * Real.exp (-ρ * t) * Real.exp (-ρ * n) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hρ.le (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht))]
      calc ‖a n‖ * Real.exp (-(ρ * t) * n)
          ≤ (6 * (n : ℝ) ^ 2) * (Real.exp ρ * Real.exp (-ρ * t) * Real.exp (-ρ * n)) :=
            mul_le_mul (norm_le_sq hb n) hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  have := tsum_of_norm_bounded ((hsum.mul_left (6 * Real.exp ρ * Real.exp (-ρ * t))).hasSum) hterm
  unfold theta
  calc _ ≤ _ := this
    _ = _ := by rw [tsum_mul_left]; ring

private lemma theta_continuousOn {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) : ContinuousOn (theta a q) (Ici 1) := by
  set ρ := 2 * π / Real.sqrt q with hρdef
  have hρ : 0 < ρ := rate_pos hq
  have hsum : Summable fun n : ℕ => 6 * ((n : ℝ) ^ 2 * Real.exp (-ρ * n)) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 2 hρ).mul_left 6
  unfold theta
  refine continuousOn_tsum (u := fun n : ℕ => 6 * ((n : ℝ) ^ 2 * Real.exp (-ρ * n)))
    (fun n => Continuous.continuousOn (by fun_prop)) hsum (fun n t ht => ?_)
  have ht1 : (1 : ℝ) ≤ t := ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, exp_term]
  have hexp : Real.exp (-(ρ * t) * n) ≤ Real.exp (-ρ * n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hρ.le (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr ht1))]
  calc ‖a n‖ * Real.exp (-(ρ * t) * n)
      ≤ (6 * (n : ℝ) ^ 2) * Real.exp (-ρ * n) :=
        mul_le_mul (norm_le_sq hb n) hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

open Asymptotics in
/-- The Mellin transform of a function supported on `(1, ∞)` with exponential decay is entire. -/
private lemma tail_mellin {f : ℝ → ℂ} {C ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn f (Ici 1))
    (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-ρ * t)) :
    (∀ s : ℂ, MellinConvergent (indicator (Ioi 1) f) s) ∧
    (∀ s : ℂ, DifferentiableAt ℂ (mellin (indicator (Ioi 1) f)) s) := by
  have hint : IntegrableOn f (Ioi 1) := by
    refine Integrable.mono' (g := fun t => C * Real.exp (-ρ * t)) ?_ ?_ ?_
    · exact (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul C
    · exact (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun t ht => hf t (le_of_lt ht))
  have hloc : LocallyIntegrableOn (indicator (Ioi 1) f) (Ioi 0) := by
    have : Integrable (indicator (Ioi 1) f) := (integrable_indicator_iff measurableSet_Ioi).mpr hint
    exact this.locallyIntegrable.locallyIntegrableOn _
  have htop : (indicator (Ioi 1) f) =O[Filter.atTop] fun t => Real.exp (-ρ * t) := by
    refine IsBigO.of_bound |C| ?_
    filter_upwards [Filter.eventually_gt_atTop 1] with t ht
    rw [indicator_of_mem (mem_Ioi.mpr ht), Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖f t‖ ≤ C * Real.exp (-ρ * t) := hf t ht.le
      _ ≤ |C| * Real.exp (-ρ * t) := by gcongr; exact le_abs_self C
  have hbot (b : ℝ) : (indicator (Ioi 1) f) =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ => t ^ (-b)) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [indicator_of_notMem (by simpa using ht.2.le)]
    simp
  exact ⟨fun s => mellinConvergent_of_isBigO_rpow_exp hρ hloc htop (hbot (s.re - 1)) (by linarith),
    fun s => mellin_differentiableAt_of_isBigO_rpow_exp hρ hloc htop (hbot (s.re - 1))
      (by linarith)⟩

private lemma mellin_indicator_Ioi_one (f : ℝ → ℂ) (s : ℂ) :
    mellin (indicator (Ioi 1) f) s = ∫ t : ℝ in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * f t := by
  unfold mellin
  have : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • indicator (Ioi 1) f t =
      indicator (Ioi 1) (fun t : ℝ => (t : ℂ) ^ (s - 1) * f t) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [indicator, ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi]
  have hset : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  rw [hset]

private lemma completed_eq_mellin {S D : ℕ → ℂ} {q : ℝ} (s : ℂ) :
    completed S D q s =
      mellin (indicator (Ioi 1) (theta S q)) s - mellin (indicator (Ioi 1) (theta D q)) (2 - s) := by
  unfold completed
  rw [mellin_indicator_Ioi_one, mellin_indicator_Ioi_one]
  have h : (2 : ℂ) - s - 1 = 1 - s := by ring
  rw [h]
  simp_rw [mul_comm (theta _ _ _)]

/-- `completed` is entire. -/
private lemma completed_differentiable {S D : ℕ → ℂ} {q : ℝ} (hq : 0 < q)
    (hS : ∀ n : ℕ, ‖S n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) :
    Differentiable ℂ (completed S D q) := by
  have h1 := (tail_mellin (rate_pos hq) (theta_continuousOn hS hq)
    (fun t ht => theta_bound hS hq ht)).2
  have h2 := (tail_mellin (rate_pos hq) (theta_continuousOn hD hq)
    (fun t ht => theta_bound hD hq ht)).2
  have : completed S D q = fun s => mellin (indicator (Ioi 1) (theta S q)) s -
      mellin (indicator (Ioi 1) (theta D q)) (2 - s) := funext fun s => completed_eq_mellin s
  rw [this]
  intro s
  exact (h1 s).sub ((h2 (2 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id))

end ThetaAux

end Theta

end

end RH


-- ---- from StripLevel.lean
namespace RH

noncomputable section
open scoped Classical BigOperators
open Complex Real

namespace CMWindow

namespace Level

variable (L : Level)

/-- **Positivity + Deligne:** `|S(n)| ≤ 6·d(n)√n`. -/
private theorem norm_coeff_le_deligne (n : ℕ) :
    ‖L.coeff n‖ ≤ 6 * ((n.divisors.card : ℝ) * Real.sqrt n) := by
  unfold coeff
  calc ‖∑ f, ((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)‖
      ≤ ∑ f, ‖((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ f, L.w f * |L.lam f n| := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (L.w_nonneg f)]
    _ ≤ ∑ f, L.w f * ((n.divisors.card : ℝ) * Real.sqrt n) :=
        Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (L.deligne f n) (L.w_nonneg f))
    _ = 6 * ((n.divisors.card : ℝ) * Real.sqrt n) := by rw [← Finset.sum_mul, L.mass]

/-- `|S(n)| ≤ 6·n^{3/2}`. -/
private theorem norm_coeff_le (n : ℕ) : ‖L.coeff n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  refine (L.norm_coeff_le_deligne n).trans ?_
  have hd : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  rw [hpow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (by norm_num)

end Level

end CMWindow

namespace CMStrip
open CMWindow

open Theta

namespace StripLevel

variable {T : StripTarget} (L : StripLevel T)

/-- The continued evolution is analytic on `Re s > 0`. `completed` is entire, since
`θ_S, θ_D` decay like `e^{−2πt/√q}` on `[1, ∞)`, and `Γ ≠ 0` there. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_F_differentiableOn.solution : DifferentiableOn ℂ L.F {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hA : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ≠ 0 := by
    have : 0 < Real.sqrt L.q / (2 * π) := by
      have := Real.sqrt_pos.mpr L.q_pos
      positivity
    exact_mod_cast this.ne'
  have hcomp : DifferentiableAt ℂ (completed L.coeff L.D L.q) s :=
    ThetaAux.completed_differentiable L.q_pos L.norm_coeff_le L.dual_bound s
  have hpow : DifferentiableAt ℂ
      (fun z : ℂ => (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ z) s :=
    (differentiableAt_id).const_cpow (Or.inl hA)
  have hgam : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hne : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s * Complex.Gamma s ≠ 0 :=
    mul_ne_zero ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs')).mpr hA)
      (Complex.Gamma_ne_zero_of_re_pos hs')
  unfold StripLevel.F
  exact ((hcomp.div (hpow.mul hgam) hne).div_const _).differentiableWithinAt

end StripLevel

end CMStrip

end

end RH
