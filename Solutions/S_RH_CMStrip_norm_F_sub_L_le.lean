-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.norm_F_sub_L_le
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['diffCoeff_bound', 'diffCoeff_window', 'dual_bound_sq', 'integrableOn_rpow_mul_exp', 'norm_coeff_le', 'norm_coeff_le_deligne', 'norm_integral_Ioc_theta_a_le', 'norm_integral_theta_le', 'norm_theta_cpow_le', 'rpow_three_halves_le_sq', 'theta_a_eq'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_norm_F_sub_L_le.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_F_sub_L_eq', 'RH_CMStrip_norm_theta_le'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Theorems.Thm_RH_CMStrip_F_sub_L_eq
import Theorems.Thm_RH_CMStrip_norm_theta_le
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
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

private lemma integrableOn_rpow_mul_exp {m b : ℝ} (hm : -1 < m) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-b * t)) (Set.Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := m) (b := b) hm (by norm_num) hb
  simp only [Real.rpow_one] at h
  exact h.mono_set (Set.Ioi_subset_Ioi zero_le_one)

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

private lemma norm_integral_theta_le {b : ℕ → ℂ} {B : ℝ} {N : ℕ} {q m : ℝ} {w : ℂ} (hq : 0 < q)
    (hX : 1 ≤ scale q) (hB : 0 ≤ B) (hbN : ∀ n, n < N → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) (hy : scale q ≤ N) (hw : w.re ≤ m) (hm : -1 < m) :
    ‖∫ t in Set.Ioi (1 : ℝ), theta b q t * (t : ℂ) ^ w‖ ≤
      160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) / (4 * scale q))) *
        ∫ t in Set.Ioi (1 : ℝ), t ^ m * Real.exp (-(1 / 4) * t) := by
  have hX0 : 0 < scale q := by linarith
  set y : ℝ := (N : ℝ) / scale q with hy'
  have hy1 : 1 ≤ y := by rw [hy', le_div_iff₀ hX0]; linarith
  have hg := (integrableOn_rpow_mul_exp hm (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    (160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) / (4 * scale q))))
  have hle : ∀ t ∈ Set.Ioi (1 : ℝ), ‖theta b q t * (t : ℂ) ^ w‖ ≤
      160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) / (4 * scale q))) *
        (t ^ m * Real.exp (-(1 / 4) * t)) := by
    intro t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    refine (norm_theta_cpow_le hq hX ht1 hB hbN hb hw).trans ?_
    have hexp : Real.exp (-((N : ℝ) / (2 * scale q)) * t) ≤
        Real.exp (-((N : ℝ) / (4 * scale q))) * Real.exp (-(1 / 4) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have e1 : (N : ℝ) / (2 * scale q) = y / 2 := by rw [hy']; field_simp
      have e2 : (N : ℝ) / (4 * scale q) = y / 4 := by rw [hy']; field_simp
      rw [e1, e2]
      nlinarith
    have hm0 : 0 ≤ t ^ m := Real.rpow_nonneg (by linarith) _
    have hc : 0 ≤ 160 * B * scale q ^ 3 := by positivity
    calc 160 * B * scale q ^ 3 * (t ^ m * Real.exp (-((N : ℝ) / (2 * scale q)) * t))
        ≤ 160 * B * scale q ^ 3 * (t ^ m *
            (Real.exp (-((N : ℝ) / (4 * scale q))) * Real.exp (-(1 / 4) * t))) := by
          gcongr
      _ = _ := by ring
  calc ‖∫ t in Set.Ioi (1 : ℝ), theta b q t * (t : ℂ) ^ w‖
      ≤ ∫ t in Set.Ioi (1 : ℝ), 160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) / (4 * scale q))) *
        (t ^ m * Real.exp (-(1 / 4) * t)) :=
        norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi hle)
    _ = _ := by rw [integral_const_mul]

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

/-- The small-`t` part of the Mellin integral is `O(1/√q)`. -/
private lemma norm_integral_Ioc_theta_a_le (T : StripTarget) {q C τ₀ : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(T.pair).f x‖ ≤ C * x)
    (hτ : 2 / Real.sqrt q ≤ τ₀) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∫ t in Set.Ioc (0 : ℝ) 1, theta (T.a) q t *
        (t : ℂ) ^ (s - 1)‖ ≤ C * (2 / Real.sqrt q) / 6 := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  set c : ℝ := 2 / Real.sqrt q with hc
  have hc0 : 0 < c := by positivity
  have hmeas : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by simp
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖theta (T.a) q t * (t : ℂ) ^ (s - 1)‖ ≤
        C * c / 6 := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [theta_a_eq T hq ht0, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hf' := hf (c * t) (by positivity) (by nlinarith)
    have hpow : t ^ (s - 1).re = t ^ s.re / t := by
      rw [Complex.sub_re, Complex.one_re, Real.rpow_sub_one ht0.ne']
    have hle : t ^ s.re ≤ 1 := Real.rpow_le_one ht0.le ht1 hs
    have h6 : ‖(6 : ℂ)⁻¹‖ = 1 / 6 := by simp
    rw [h6, hpow]
    calc 1 / 6 * ‖(T.pair).f (c * t)‖ * (t ^ s.re / t)
        ≤ 1 / 6 * (C * (c * t)) * (t ^ s.re / t) := by gcongr
      _ = C * c / 6 * t ^ s.re := by field_simp
      _ ≤ C * c / 6 * 1 := by gcongr
      _ = C * c / 6 := mul_one _
  have h := norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume) hmeas hbound
  simpa [Measure.real] using h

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

private lemma dual_bound_sq (Lv : StripLevel T) (n : ℕ) : ‖Lv.D n‖ ≤ 6 * (n : ℝ) ^ 2 :=
  (Lv.dual_bound n).trans (by gcongr; exact rpow_three_halves_le_sq n)

/-- **Level-wise error bound.** -/
lemma _root_.P2MW.S_RH_CMStrip_norm_F_sub_L_le.solution (Lv : StripLevel T) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hy : scale Lv.q ≤ Lv.N)
    (ha : ∀ n, ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2)
    {C τ₀ : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(T.pair).f x‖ ≤ C * x)
    (hτ : 2 / Real.sqrt Lv.q ≤ τ₀)
    {s : ℂ} (hs : 0 < s.re) {R G : ℝ} (hR : 1 ≤ R) (hsR : s.re ≤ R + 1)
    (hG : ‖(Complex.Gamma s)⁻¹‖ ≤ G) :
    ‖Lv.F s - T.L s‖ ≤
      G * (C * (2 / Real.sqrt Lv.q) / 6 +
        480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) := by
  have hq := Lv.q_pos
  have hX0 : 0 < scale Lv.q := by linarith
  have hN1 : 1 ≤ Lv.N := by
    have : (1 : ℝ) ≤ Lv.N := hX.trans hy
    exact_mod_cast this
  rw [F_sub_L_eq Lv hc hX hN1 ha hs]
  set A : ℂ := ((scale Lv.q : ℝ) : ℂ) ^ s with hA
  have hAnorm : 1 ≤ ‖A‖ := by
    rw [hA, Complex.norm_cpow_eq_rpow_re_of_pos hX0]
    exact Real.one_le_rpow hX hs.le
  set Rr := ∫ t in Set.Ioc (0 : ℝ) 1, theta (T.a)
    Lv.q t * (t : ℂ) ^ (s - 1) with hRr
  set Mb := ∫ t in Set.Ioi (1 : ℝ), theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1) with hMb
  set MD := ∫ t in Set.Ioi (1 : ℝ), theta Lv.D Lv.q t * (t : ℂ) ^ (1 - s) with hMD
  have hRr' : ‖Rr‖ ≤ C * (2 / Real.sqrt Lv.q) / 6 :=
    norm_integral_Ioc_theta_a_le T hq hC hf hτ hs.le
  have hMb' : ‖Mb‖ ≤ 160 * 12 * scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) *
      tailConst R :=
    norm_integral_theta_le hq hX (by norm_num) (fun n hn => diffCoeff_window Lv hc hn)
      (diffCoeff_bound Lv ha) hy (by simp; linarith) (by linarith)
  have hMD' : ‖MD‖ ≤ 160 * 6 * scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) *
      tailConst R :=
    norm_integral_theta_le hq hX (by norm_num) Lv.dual_window (dual_bound_sq Lv) hy
      (by simp; linarith) (by linarith)
  have hJ : 0 ≤ tailConst R := by
    unfold tailConst
    refine integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
    have : 0 < t := lt_trans zero_lt_one ht
    simp only [Pi.zero_apply]
    positivity
  have hE : 0 ≤ scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R := by
    positivity
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have hT : ‖-Rr + (Mb - MD) / 6‖ ≤ C * (2 / Real.sqrt Lv.q) / 6 +
      480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R) := by
    calc ‖-Rr + (Mb - MD) / 6‖ ≤ ‖-Rr‖ + ‖(Mb - MD) / 6‖ := norm_add_le _ _
      _ = ‖Rr‖ + ‖Mb - MD‖ / 6 := by
          rw [norm_neg, norm_div]; simp
      _ ≤ ‖Rr‖ + (‖Mb‖ + ‖MD‖) / 6 := by gcongr; exact norm_sub_le _ _
      _ ≤ C * (2 / Real.sqrt Lv.q) / 6 + (160 * 12 * scale Lv.q ^ 3 *
            Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R +
          160 * 6 * scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R) / 6 := by
          gcongr
      _ = _ := by ring
  have hΓinv : ‖Complex.Gamma s‖⁻¹ ≤ G := by rwa [norm_inv] at hG
  have hΓ0 : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.2 (Complex.Gamma_ne_zero_of_re_pos hs)
  have hA0 : 0 < ‖A‖ := by linarith
  have hAinv : ‖A‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hAnorm
  rw [norm_div, norm_mul]
  calc ‖-Rr + (Mb - MD) / 6‖ / (‖A‖ * ‖Complex.Gamma s‖)
      = ‖-Rr + (Mb - MD) / 6‖ * (‖A‖⁻¹ * ‖Complex.Gamma s‖⁻¹) := by rw [div_eq_mul_inv, mul_inv]
    _ ≤ ‖-Rr + (Mb - MD) / 6‖ * (1 * G) := by
        gcongr
    _ ≤ (C * (2 / Real.sqrt Lv.q) / 6 +
        480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) * (1 * G) := by
        gcongr
    _ = _ := by ring

/-! ### The sequence of levels -/

end CMStrip

end

end RH
