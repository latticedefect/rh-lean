-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.F_sub_L_eq
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['continuousOn_theta', 'cpow_two_div_sqrt', 'diffCoeff_bound', 'diffCoeff_window', 'exp_theta_eq', 'integrableOn_rpow_mul_exp', 'integrableOn_theta_cpow', 'integral_Ioi_one_theta_a', 'mellin_theta_a', 'norm_coeff_le', 'norm_coeff_le_deligne', 'norm_theta_cpow_le', 'rpow_three_halves_le_sq', 'scale_pos', 'summable_theta_term', 'theta_a_eq', 'theta_decomp'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_F_sub_L_eq.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_norm_theta_le'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Theorems.Thm_RH_CMStrip_norm_theta_le
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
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
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.Logic.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Lattice
import Mathlib.Order.RelClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Basic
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
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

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

end

end RH


-- ---- from StripTendsto.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-! ### Helpers: the scale `X = √q/2π`, and the tail of a theta function

For `t ≥ 1`, a theta function `θ_b` whose coefficients vanish below `N` and grow at most like `n²`
is at most `160·B·X³·e^{−Nt/(2X)}`. -/

private lemma scale_pos {q : ℝ} (hq : 0 < q) : 0 < scale q := by
  unfold scale; positivity

private lemma exp_theta_eq {q : ℝ} (hq : 0 < q) (n : ℕ) (t : ℝ) :
    Real.exp (-2 * π * n * t / Real.sqrt q) = Real.exp (-((n : ℝ) * t / scale q)) := by
  congr 1
  unfold scale
  have : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  field_simp

private lemma integrableOn_rpow_mul_exp {m b : ℝ} (hm : -1 < m) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-b * t)) (Set.Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := m) (b := b) hm (by norm_num) hb
  simp only [Real.rpow_one] at h
  exact h.mono_set (Set.Ioi_subset_Ioi zero_le_one)

/-- The terms of a theta function are summable, when the coefficients grow like `n²`. -/
private lemma summable_theta_term {b : ℕ → ℂ} {B q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) :
    Summable (fun n : ℕ => b n * ((Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ) : ℂ)) := by
  have hX := scale_pos hq
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := t / scale q) (by positivity)).mul_left B
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), exp_theta_eq hq]
  calc ‖b n‖ * Real.exp (-((n : ℝ) * t / scale q))
      ≤ B * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / scale q)) :=
        mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le
    _ = B * ((n : ℝ) ^ 2 * Real.exp (-(t / scale q) * n)) := by
        rw [mul_assoc]; congr 3; ring

private lemma theta_decomp {S a b : ℕ → ℂ} {c : ℂ} {Ba Bb q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hS : ∀ n, S n = c * a n + b n) (ha : ∀ n, ‖a n‖ ≤ Ba * (n : ℝ) ^ 2)
    (hb : ∀ n, ‖b n‖ ≤ Bb * (n : ℝ) ^ 2) :
    theta S q t = c * theta a q t + theta b q t := by
  unfold theta
  rw [← tsum_mul_left, ← Summable.tsum_add]
  · exact tsum_congr (fun n => by rw [hS n]; ring)
  · exact (summable_theta_term hq ht ha).mul_left c |>.congr (fun n => by ring)
  · exact summable_theta_term hq ht hb

private lemma continuousOn_theta {b : ℕ → ℂ} {B q : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) : ContinuousOn (theta b q) (Set.Ici 1) := by
  have hX := scale_pos hq
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := 1 / scale q) (by positivity)).mul_left B
  unfold theta
  refine continuousOn_tsum (u := fun n : ℕ => B * ((n : ℝ) ^ 2 * Real.exp (-(1 / scale q) * n)))
    (fun n => ?_) hs (fun n t ht => ?_)
  · apply Continuous.continuousOn
    fun_prop
  · have ht1 : 1 ≤ t := ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      exp_theta_eq hq]
    calc ‖b n‖ * Real.exp (-((n : ℝ) * t / scale q))
        ≤ B * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / scale q)) :=
          mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le
      _ ≤ B * (n : ℝ) ^ 2 * Real.exp (-(1 / scale q) * n) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.2
          have : (n : ℝ) ≤ n * t := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          have h2 : (n : ℝ) / scale q ≤ n * t / scale q := div_le_div_of_nonneg_right this hX.le
          have : -(1 / scale q) * n = -((n : ℝ) / scale q) := by ring
          rw [this]; linarith
      _ = _ := by ring

private lemma norm_theta_cpow_le {b : ℕ → ℂ} {B : ℝ} {N : ℕ} {q m t : ℝ} {w : ℂ} (hq : 0 < q)
    (hX : 1 ≤ scale q) (ht : 1 ≤ t) (hB : 0 ≤ B) (hbN : ∀ n, n < N → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) (hw : w.re ≤ m) :
    ‖theta b q t * (t : ℂ) ^ w‖ ≤
      160 * B * scale q ^ 3 * (t ^ m * Real.exp (-((N : ℝ) / (2 * scale q)) * t)) := by
  have ht0 : 0 < t := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have h1 := norm_theta_le (N := N) hq hX ht hB hbN hb
  have h2 : t ^ w.re ≤ t ^ m := Real.rpow_le_rpow_of_exponent_le ht hw
  have e : -((N : ℝ) * t / (2 * scale q)) = -((N : ℝ) / (2 * scale q)) * t := by ring
  rw [e] at h1
  calc ‖theta b q t‖ * t ^ w.re
      ≤ (160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) / (2 * scale q)) * t)) * t ^ m :=
        mul_le_mul h1 h2 (Real.rpow_nonneg ht0.le _) (by positivity)
    _ = _ := by ring

private lemma integrableOn_theta_cpow {b : ℕ → ℂ} {B : ℝ} {N : ℕ} {q m : ℝ} {w : ℂ} (hq : 0 < q)
    (hX : 1 ≤ scale q) (hB : 0 ≤ B) (hN : 1 ≤ N) (hbN : ∀ n, n < N → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) (hw : w.re ≤ m) (hm : -1 < m) :
    IntegrableOn (fun t : ℝ => theta b q t * (t : ℂ) ^ w) (Set.Ioi 1) := by
  have hX0 : 0 < scale q := by linarith
  have hrate : 0 < (N : ℝ) / (2 * scale q) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have hg := (integrableOn_rpow_mul_exp hm hrate).const_mul (160 * B * scale q ^ 3)
  refine Integrable.mono' hg ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => theta b q t * (t : ℂ) ^ w) (Set.Ioi 1) := by
      refine ((continuousOn_theta hq hB hb).mono Set.Ioi_subset_Ici_self).mul ?_
      intro t ht
      have ht0 : (t : ℝ) ≠ 0 := by have : (1 : ℝ) < t := ht; linarith
      exact (Complex.continuousAt_ofReal_cpow_const t w (Or.inr ht0)).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · exact ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => norm_theta_cpow_le hq hX (le_of_lt ht) hB hbN hb hw)

/-! ### The target's theta function: Mellin transform, small-`t` behaviour -/

/-- `θ_a(t) = f(2t/√q)/6` where `f` is the target's theta function `T.pair.f`. -/
private lemma theta_a_eq (T : StripTarget) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    theta (T.a) q t =
      (6 : ℂ)⁻¹ * (T.pair).f (2 / Real.sqrt q * t) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have h := (T.theta_eq (2 / Real.sqrt q * t) (by positivity)).tsum_eq
  rw [← h]
  unfold theta
  refine tsum_congr (fun n => ?_)
  congr 2
  congr 1
  field_simp

/-- **Mellin transform of the norm-fiber theta series.** For every `s`,
`∫_0^∞ θ_a(t) t^{s−1} dt = (1/6)(√q/2)^s Λ(s)` (convergent), where `Λ = T.pair.Λ` is the completed
function. -/
private lemma mellin_theta_a (T : StripTarget) {q : ℝ} (hq : 0 < q) (s : ℂ) :
    IntegrableOn (fun t : ℝ => theta (T.a) q t *
        (t : ℂ) ^ (s - 1)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), theta (T.a) q t *
        (t : ℂ) ^ (s - 1) =
      (6 : ℂ)⁻¹ * (((2 / Real.sqrt q : ℝ) : ℂ)) ^ (-s) * T.pair.Λ s := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  set c : ℝ := 2 / Real.sqrt q with hc
  have hc0 : 0 < c := by positivity
  set P := T.pair with hP
  have hS := T.strong
  have hM := hS.hasMellin s
  have hkey : ∀ t ∈ Set.Ioi (0 : ℝ),
      theta (T.a) q t * (t : ℂ) ^ (s - 1) =
        (t : ℂ) ^ (s - 1) • ((6 : ℂ)⁻¹ • P.f (c * t)) := by
    intro t ht
    rw [theta_a_eq T hq ht, smul_eq_mul, smul_eq_mul]
    ring
  have hconv : MellinConvergent (fun t => (6 : ℂ)⁻¹ • P.f (c * t)) s :=
    ((MellinConvergent.comp_mul_left (f := P.f) hc0).2 hM.1).const_smul (6 : ℂ)⁻¹
  constructor
  · exact hconv.congr_fun (fun t ht => (hkey t ht).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hkey]
    have h1 : mellin (fun t => (6 : ℂ)⁻¹ • P.f (c * t)) s = (6 : ℂ)⁻¹ • mellin (fun t => P.f (c * t)) s :=
      mellin_const_smul (fun t => P.f (c * t)) s (6 : ℂ)⁻¹
    have h2 := mellin_comp_mul_left P.f s hc0
    have h3 : mellin P.f s = P.Λ s := hM.2
    change mellin (fun t => (6 : ℂ)⁻¹ • P.f (c * t)) s = _
    rw [h1, h2, h3, smul_eq_mul, smul_eq_mul]
    ring

/-- The Mellin integral of `θ_a` over `(1, ∞)` is the full Mellin transform minus the small-`t` part. -/
private lemma integral_Ioi_one_theta_a (T : StripTarget) {q : ℝ} (hq : 0 < q) (s : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ), theta (T.a) q t *
        (t : ℂ) ^ (s - 1) =
      (6 : ℂ)⁻¹ * (((2 / Real.sqrt q : ℝ) : ℂ)) ^ (-s) * T.pair.Λ s -
        ∫ t in Set.Ioc (0 : ℝ) 1, theta (T.a) q t *
          (t : ℂ) ^ (s - 1) := by
  obtain ⟨hint, hval⟩ := mellin_theta_a T hq s
  have h1 : IntegrableOn (fun t : ℝ => theta (T.a) q t *
      (t : ℂ) ^ (s - 1)) (Set.Ioc 0 1) := hint.mono_set Set.Ioc_subset_Ioi_self
  have h2 : IntegrableOn (fun t : ℝ => theta (T.a) q t *
      (t : ℂ) ^ (s - 1)) (Set.Ioi 1) := hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi (le_refl (1 : ℝ))) measurableSet_Ioi h1 h2
  rw [Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)] at hsplit
  rw [← hval, hsplit]
  ring

private lemma cpow_two_div_sqrt {q : ℝ} (hq : 0 < q) (s : ℂ) :
    (((2 / Real.sqrt q : ℝ) : ℂ)) ^ (-s) = (π : ℂ) ^ s * ((scale q : ℝ) : ℂ) ^ s := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hX := scale_pos hq
  have hx : 0 < 2 / Real.sqrt q := by positivity
  have hxy : (2 / Real.sqrt q) * (π * scale q) = 1 := by
    unfold scale; field_simp
  have h1 : (((2 / Real.sqrt q : ℝ) : ℂ)) ^ s * (((π * scale q : ℝ) : ℂ)) ^ s = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg hx.le (by positivity), ← Complex.ofReal_mul, hxy]
    simp
  rw [Complex.cpow_neg, inv_eq_of_mul_eq_one_right h1, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hX.le]

private lemma diffCoeff_window (Lv : StripLevel T) (hc : Lv.c = 6) {n : ℕ} (hn : n < Lv.N) :
    diffCoeff Lv n = 0 := by
  unfold diffCoeff
  rw [Lv.cm_window n hn, hc]
  ring

private lemma rpow_three_halves_le_sq (n : ℕ) : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = (n : ℝ) ^ 2 := by rw [Real.rpow_natCast]

private lemma diffCoeff_bound (Lv : StripLevel T)
    (ha : ∀ n, ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2) (n : ℕ) :
    ‖diffCoeff Lv n‖ ≤ 12 * (n : ℝ) ^ 2 := by
  unfold diffCoeff
  calc ‖Lv.coeff n - 6 * T.a n‖
      ≤ ‖Lv.coeff n‖ + ‖6 * T.a n‖ := norm_sub_le _ _
    _ ≤ 6 * (n : ℝ) ^ 2 + 6 * (1 * (n : ℝ) ^ 2) := by
        gcongr
        · exact (Lv.norm_coeff_le n).trans (by gcongr; exact rpow_three_halves_le_sq n)
        · rw [norm_mul]; simp only [Complex.norm_ofNat]; linarith [ha n]
    _ = 12 * (n : ℝ) ^ 2 := by ring

/-- **Level-wise error formula.** `F − L` is the small-`t` part of the lattice Mellin integral plus the
two tails (the main sum past the window, and the dual sum). -/
lemma _root_.P2MW.S_RH_CMStrip_F_sub_L_eq.solution (Lv : StripLevel T) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hN1 : 1 ≤ Lv.N)
    (ha : ∀ n, ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2)
    {s : ℂ} (hs : 0 < s.re) :
    Lv.F s - T.L s =
      (-(∫ t in Set.Ioc (0 : ℝ) 1, theta (T.a) Lv.q t *
          (t : ℂ) ^ (s - 1)) +
        ((∫ t in Set.Ioi (1 : ℝ), theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1)) -
          ∫ t in Set.Ioi (1 : ℝ), theta Lv.D Lv.q t * (t : ℂ) ^ (1 - s)) / 6) /
      (((scale Lv.q : ℝ) : ℂ) ^ s * Complex.Gamma s) := by
  have hq := Lv.q_pos
  have hX0 : 0 < scale Lv.q := by linarith
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hA : ((scale Lv.q : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    exact absurd h (by exact_mod_cast hX0.ne')
  have hπ : (π : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    exact absurd h (by exact_mod_cast Real.pi_pos.ne')
  -- the integral of the level's main theta function
  have hint_a : IntegrableOn (fun t : ℝ => theta (T.a)
      Lv.q t * (t : ℂ) ^ (s - 1)) (Set.Ioi 1) :=
    (mellin_theta_a T hq s).1.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hint_b : IntegrableOn (fun t : ℝ => theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1))
      (Set.Ioi 1) :=
    integrableOn_theta_cpow (m := s.re - 1) (N := Lv.N) hq hX (by norm_num) hN1
      (fun n hn => diffCoeff_window Lv hc hn) (diffCoeff_bound Lv ha) (by simp) (by linarith)
  have hSint : ∫ t in Set.Ioi (1 : ℝ), theta Lv.coeff Lv.q t * (t : ℂ) ^ (s - 1) =
      6 * (∫ t in Set.Ioi (1 : ℝ), theta (T.a) Lv.q t *
          (t : ℂ) ^ (s - 1)) +
        ∫ t in Set.Ioi (1 : ℝ), theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1) := by
    rw [← integral_const_mul, ← integral_add (hint_a.const_mul 6) hint_b]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have := theta_decomp (c := 6) hq ht0 (S := Lv.coeff)
      (a := T.a) (b := diffCoeff Lv)
      (fun n => by unfold diffCoeff; ring) ha (diffCoeff_bound Lv ha)
    simp only [this]
    ring
  unfold StripLevel.F completed
  rw [show Real.sqrt Lv.q / (2 * π) = scale Lv.q from rfl]
  rw [hSint, integral_Ioi_one_theta_a T hq s, cpow_two_div_sqrt hq s, hc]
  rw [T.L_eq s hs]
  field_simp
  ring

/-! ### The sequence of levels -/

end CMStrip

end

end RH
