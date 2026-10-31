-- GENERATED from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.Band.band_core
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Band = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Band_band_core.solution`;
-- 17 inline helper(s) kept `private` in their source namespaces: ['cosPoly_cont', 'pow_two_mul_I', 'cosPoly_eq_re', 'cosPoly_bound', 'cs_Icc', 'int_pow_even', 'poly_prod_int', 'Dn_cont', 'qform_sq_le', 'int_pow_Ioc', 'ppoly_sq_int', 'full_eq_Icc', 'cosT_eq', 'ppoly_eq', 'abs_cosT_le', 'rho_bound', 'sq_L1_le'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_CC_Band'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC_Band
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Order.Interval.Set.Basic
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
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real

section

/-!

Consolidated scratch file (series for `archKernel`, step-function bathtub, the `Q = -d^2/dw^2 + 1/4` reduction, and a Plancherel excerpt
from `base/BaseCase.lean`).  Not built; not in the repository's lake roots; checked with the lean-lsp tools only.

Main results (standard kernel foundations only: propext, Classical.choice, Quot.sound):
* `exists_Qpre`          photon-free window `g` = `h/4 - h''` for a window `h` of the same level (CC section 3, Lemma 3, in our coordinates)
* `poleMoment_Q`         conversely `Q h` is photon-free
* `cosTransform_Q`       `ĝ = (τ² + 1/4) ĥ`
* `archKernel_zero_gt`, `archKernel_ge_partial`   certified lower bounds for `k`
* `step_bathtub`         the abstract bathtub inequality
* `photonFree_le_seven_fifths`   photon-free positivity at every level `1 < x ≤ 7/5` (no `ĝ(0) = 0` needed)
-/

/-! # Hilbert–Schmidt band bounds (new) -/

namespace RH.Thesis.CC.Band
open MeasureTheory Set Real

@[fun_prop] private lemma cosPoly_cont (M : ℕ) : Continuous (cosPoly M) := by
  unfold cosPoly; fun_prop

private lemma pow_two_mul_I (M : ℕ) (x : ℝ) :
    ((x : ℂ) * Complex.I) ^ (2 * M) = (((-1 : ℝ) ^ M * x ^ (2 * M) : ℝ) : ℂ) := by
  rw [pow_mul, mul_pow, Complex.I_sq]
  push_cast
  rw [pow_mul, ← mul_pow]
  ring_nf

private lemma cosPoly_eq_re (M : ℕ) (x : ℝ) :
    cosPoly M x = (∑ m ∈ Finset.range (2 * M), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re := by
  induction M with
  | zero => simp [cosPoly]
  | succ M ih =>
    have e : 2 * (M + 1) = 2 * M + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re, Complex.add_re, ← ih]
    have h1 : (((x : ℂ) * Complex.I) ^ (2 * M) / ((2 * M).factorial : ℂ)).re
        = (-1 : ℝ) ^ M * x ^ (2 * M) / ((2 * M).factorial : ℝ) := by
      rw [pow_two_mul_I]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    have h2 : (((x : ℂ) * Complex.I) ^ (2 * M + 1) / ((2 * M + 1).factorial : ℂ)).re = 0 := by
      rw [pow_succ, pow_two_mul_I]
      have : ((((-1 : ℝ) ^ M * x ^ (2 * M) : ℝ) : ℂ) * ((x : ℂ) * Complex.I) / (((2 * M + 1).factorial : ℕ) : ℂ))
          = ((((-1 : ℝ) ^ M * x ^ (2 * M) * x / ((2 * M + 1).factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [h2, h1]
    simp only [cosPoly, Finset.sum_range_succ]
    ring

/-- Taylor remainder for cosine (factor 2 from `Complex.exp_bound'`). -/
private lemma cosPoly_bound (M : ℕ) (x : ℝ) (hx : |x| ≤ M) :
    |Real.cos x - cosPoly M x| ≤ 2 * (|x| ^ (2 * M) / ((2 * M).factorial : ℝ)) := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 2 * M) (by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ M := by positivity
    nlinarith)
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hb
  have h1 : Real.cos x - cosPoly M x
      = ((Complex.exp ((x : ℂ) * Complex.I)) - ∑ m ∈ Finset.range (2 * M), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re := by
    rw [cosPoly_eq_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re]
  rw [h1]
  refine (Complex.abs_re_le_norm _).trans (hb.trans (le_of_eq ?_))
  ring

/-- Cauchy–Schwarz for continuous functions on a compact interval. -/
private lemma cs_Icc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (u v : ℝ) :
    (∫ w in Icc u v, f w * g w) ^ 2 ≤ (∫ w in Icc u v, f w ^ 2) * (∫ w in Icc u v, g w ^ 2) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc u v) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  set A := ∫ w in Icc u v, f w ^ 2
  set B := ∫ w in Icc u v, g w ^ 2
  set C := ∫ w in Icc u v, f w * g w
  have key : ∀ t : ℝ, 0 ≤ B * t * t + (2 * C) * t + A := by
    intro t
    have h0 : 0 ≤ ∫ w in Icc u v, (f w + t * g w) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc (fun w _ => sq_nonneg _)
    have e : ∫ w in Icc u v, (f w + t * g w) ^ 2
        = A + 2 * t * C + t ^ 2 * B := by
      have : (fun w => (f w + t * g w) ^ 2)
          = fun w => (f w ^ 2 + (2 * t) * (f w * g w)) + t ^ 2 * g w ^ 2 := by
        funext w; ring
      have i1 : IntegrableOn (fun w => f w ^ 2) (Icc u v) := hI (by fun_prop)
      have i2 : IntegrableOn (fun w => f w * g w) (Icc u v) := hI (by fun_prop)
      have i3 : IntegrableOn (fun w => g w ^ 2) (Icc u v) := hI (by fun_prop)
      have j12 : IntegrableOn (fun w => f w ^ 2 + 2 * t * (f w * g w)) (Icc u v) :=
        i1.add (i2.const_mul (2 * t))
      rw [this, integral_add j12 (i3.const_mul (t ^ 2)),
        integral_add i1 (i2.const_mul (2 * t)), integral_const_mul, integral_const_mul]
    nlinarith [e, h0]
  have := discrim_le_zero (a := B) (b := 2 * C) (c := A) (fun t => by nlinarith [key t])
  unfold discrim at this
  nlinarith

private lemma int_pow_even {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : ∫ w in Icc (-a) a, w ^ (2 * k) = gam a k := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_pow]
  unfold gam
  have : (-a) ^ (2 * k + 1) = -a ^ (2 * k + 1) := by
    rw [Odd.neg_pow ⟨k, rfl⟩]
  rw [this]
  push_cast
  ring

private lemma poly_prod_int {a : ℝ} (ha : 0 ≤ a) (x y : ℕ → ℝ) (M : ℕ) :
    ∫ w in Icc (-a) a, (∑ m ∈ Finset.range M, x m * w ^ (2 * m)) * (∑ m ∈ Finset.range M, y m * w ^ (2 * m))
      = ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, x m * y m' * gam a (m + m') := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  have e : (fun w : ℝ => (∑ m ∈ Finset.range M, x m * w ^ (2 * m)) * (∑ m ∈ Finset.range M, y m * w ^ (2 * m)))
      = fun w => ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, (x m * y m') * w ^ (2 * (m + m')) := by
    funext w
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
    rw [show 2 * (m + m') = 2 * m + 2 * m' by ring, pow_add]; ring
  rw [e, integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun m' _ => hI (by fun_prop)))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [integral_finsetSum _ (fun m' _ => hI (by fun_prop))]
  refine Finset.sum_congr rfl (fun m' _ => ?_)
  rw [integral_const_mul, int_pow_even ha]

section hs
variable {M : ℕ} {c : ℕ → ℕ → ℝ}

private lemma Dn_cont (n : ℕ) : Continuous (Dn M c n) := by
  unfold Dn; fun_prop

private lemma qform_sq_le {h : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0) :
    qform h a M c ^ 2 ≤ (∫ w in Icc (-a) a, h w ^ 2) ^ 2 * Lam a M c := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  set ν := ∫ w in Icc (-a) a, h w ^ 2 with hν
  have hν0 : 0 ≤ ν := setIntegral_nonneg measurableSet_Icc (fun w _ => sq_nonneg _)
  set q : ℝ → ℝ := fun w => ∑ n ∈ Finset.range M, Dn M c n w * mom h a n with hq
  have hqc : Continuous q := by
    simp only [hq]; exact continuous_finsetSum _ (fun n _ => (Dn_cont n).mul continuous_const)
  -- (1) qform = ∫_I h q
  have h1 : qform h a M c = ∫ w in Icc (-a) a, h w * q w := by
    have e : (fun w => h w * q w) = fun w => ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
        (mom h a n * c m n) * (h w * w ^ (2 * m)) := by
      funext w
      simp only [hq, Dn, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
      ring
    rw [e, integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => (hI (by fun_prop)).const_mul _))]
    unfold qform
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [integral_finsetSum _ (fun m _ => (hI (by fun_prop)).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_const_mul]; unfold mom; ring
  -- (2) Cauchy–Schwarz
  have h2 : qform h a M c ^ 2 ≤ ν * ∫ w in Icc (-a) a, q w ^ 2 := by
    rw [h1]; exact cs_Icc hc hqc _ _
  -- (3) pointwise
  have h3 : ∀ w, q w ^ 2 ≤ ν * ∑ n ∈ Finset.range M, ∑ n' ∈ Finset.range M,
      Dn M c n w * Dn M c n' w * gam a (n + n') := by
    intro w
    have hqw : q w = ∫ v in Icc (-a) a, h v * (∑ n ∈ Finset.range M, Dn M c n w * v ^ (2 * n)) := by
      rw [show (fun v => h v * (∑ n ∈ Finset.range M, Dn M c n w * v ^ (2 * n)))
          = fun v => ∑ n ∈ Finset.range M, Dn M c n w * (h v * v ^ (2 * n)) by
        funext v; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => by ring)]
      rw [integral_finsetSum _ (fun n _ => (hI (by fun_prop)).const_mul _)]
      simp only [hq, mom, integral_const_mul]
    have hcs := cs_Icc (f := h) (g := fun v => ∑ n ∈ Finset.range M, Dn M c n w * v ^ (2 * n)) hc
      (by fun_prop) (-a) a
    rw [← hqw] at hcs
    refine hcs.trans (le_of_eq ?_)
    congr 1
    simp only [sq]
    exact poly_prod_int ha (fun n => Dn M c n w) (fun n => Dn M c n w) M
  -- (4)
  have h4 : ∫ w in Icc (-a) a, q w ^ 2 ≤ ν * Lam a M c := by
    have hR : ∫ w in Icc (-a) a, ∑ n ∈ Finset.range M, ∑ n' ∈ Finset.range M,
        Dn M c n w * Dn M c n' w * gam a (n + n') = Lam a M c := by
      have hcont : ∀ n n', Continuous (fun w => Dn M c n w * Dn M c n' w * gam a (n + n')) :=
        fun n n' => ((Dn_cont n).mul (Dn_cont n')).mul continuous_const
      rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun n' _ => hI (hcont n n')))]
      unfold Lam
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [integral_finsetSum _ (fun n' _ => hI (hcont n n'))]
      refine Finset.sum_congr rfl (fun n' _ => ?_)
      rw [integral_mul_const, mul_comm]
      congr 1
      exact poly_prod_int ha (fun m => c m n) (fun m => c m n') M
    calc ∫ w in Icc (-a) a, q w ^ 2
        ≤ ∫ w in Icc (-a) a, ν * ∑ n ∈ Finset.range M, ∑ n' ∈ Finset.range M,
            Dn M c n w * Dn M c n' w * gam a (n + n') := by
          refine setIntegral_mono_on (hI (by fun_prop)) ?_ measurableSet_Icc (fun w _ => h3 w)
          refine (hI ?_).const_mul ν
          exact continuous_finsetSum _ (fun n _ => continuous_finsetSum _ (fun n' _ =>
            ((Dn_cont n).mul (Dn_cont n')).mul continuous_const))
      _ = ν * Lam a M c := by rw [integral_const_mul, hR]
  nlinarith [h2, h4, hν0]

private lemma int_pow_Ioc {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    ∫ τ in Ioc 0 T, τ ^ k = T ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  rw [← intervalIntegral.integral_of_le hT, integral_pow]
  simp

private lemma ppoly_sq_int {h : ℝ → ℝ} {a T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in Ioc 0 T, ppoly h a M τ ^ 2 = qform h a M (cT T) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Ioc 0 T) := fun hF =>
    (hF.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have e : (fun τ => ppoly h a M τ ^ 2) = fun τ => ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
      (bco m * mom h a m * (bco n * mom h a n)) * τ ^ (2 * m + 2 * n) := by
    funext τ
    unfold ppoly
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
    rw [pow_add]; ring
  rw [e, integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => (hI (by fun_prop))))]
  calc ∑ m ∈ Finset.range M, ∫ τ in Ioc 0 T, ∑ n ∈ Finset.range M,
        (bco m * mom h a m * (bco n * mom h a n)) * τ ^ (2 * m + 2 * n)
      = ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
        (bco m * mom h a m * (bco n * mom h a n)) * (T ^ (2 * m + 2 * n + 1) / ((2 * m + 2 * n + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [integral_finsetSum _ (fun n _ => hI (by fun_prop))]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [integral_const_mul, int_pow_Ioc hT]
    _ = qform h a M (cT T) := by
        unfold qform cT
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        ring

section remainder
variable {h : ℝ → ℝ} {a : ℝ}
open RH.Thesis

private lemma full_eq_Icc (hs : ∀ w, a < |w| → h w = 0) (F : ℝ → ℝ) :
    ∫ w, h w * F w = ∫ w in Icc (-a) a, h w * F w := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  have : a < |w| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hw
    rcases hw with h1 | h1
    · linarith [neg_abs_le w]
    · linarith [le_abs_self w]
  rw [hs w this, zero_mul]

private lemma cosT_eq (hs : ∀ w, a < |w| → h w = 0) (τ : ℝ) :
    cosTransform h τ = ∫ w in Icc (-a) a, h w * Real.cos (τ * w) := full_eq_Icc hs _

private lemma ppoly_eq (hc : Continuous h) (τ : ℝ) :
    ppoly h a M τ = ∫ w in Icc (-a) a, h w * cosPoly M (τ * w) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  have e : (fun w => h w * cosPoly M (τ * w)) = fun w => ∑ m ∈ Finset.range M,
      (bco m * τ ^ (2 * m)) * (h w * w ^ (2 * m)) := by
    funext w
    unfold cosPoly bco
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [mul_pow]; ring
  rw [e, integral_finsetSum _ (fun m _ => (hI (by fun_prop)).const_mul _)]
  unfold ppoly mom
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [integral_const_mul]

private lemma abs_cosT_le (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0) (τ : ℝ) :
    |cosTransform h τ| ≤ ∫ w in Icc (-a) a, |h w| := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  rw [cosT_eq hs]
  refine (abs_integral_le_integral_abs).trans ?_
  refine setIntegral_mono_on (hI (by fun_prop)) (hI (by fun_prop)) measurableSet_Icc (fun w _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma rho_bound (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0) (ha : 0 ≤ a) {T τ : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (haT : a * T ≤ M) :
    |cosTransform h τ - ppoly h a M τ|
      ≤ (∫ w in Icc (-a) a, |h w|) * (2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ))) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  rw [cosT_eq hs, ppoly_eq hc, ← integral_sub (hI (by fun_prop)) (hI (by fun_prop))]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_mul_const]
  refine setIntegral_mono_on (hI (by fun_prop)) ((hI (by fun_prop)).mul_const _) measurableSet_Icc (fun w hw => ?_)
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hw' : |τ * w| ≤ a * T := by
    rw [abs_mul, abs_of_nonneg hτ]
    have : |w| ≤ a := abs_le.mpr ⟨hw.1, hw.2⟩
    have := mul_le_mul hτT this (abs_nonneg w) (hτ.trans hτT)
    linarith
  have hb := cosPoly_bound M (τ * w) (hw'.trans haT)
  refine hb.trans ?_
  have hp : |τ * w| ^ (2 * M) ≤ (a * T) ^ (2 * M) := pow_le_pow_left₀ (abs_nonneg _) hw' _
  have hf : (0 : ℝ) < ((2 * M).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_le_mul_iff_of_pos_left (by norm_num)]
  exact div_le_div_of_nonneg_right hp hf.le

/-- `(∫_I |h|)² ≤ 2a · ∫ h²`. -/
private lemma sq_L1_le (hc : Continuous h) (ha : 0 ≤ a) :
    (∫ w in Icc (-a) a, |h w|) ^ 2 ≤ (2 * a) * ∫ w in Icc (-a) a, h w ^ 2 := by
  have := cs_Icc (f := fun w => |h w|) (g := fun _ => (1 : ℝ)) hc.abs continuous_const (-a) a
  simp only [mul_one, sq_abs, one_pow] at this
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this
  simp only [smul_eq_mul, mul_one] at this
  nlinarith [this]

theorem _root_.P2MW.S_RH_Thesis_CC_Band_band_core.solution {T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0)
    (haT : a * T ≤ M) (hr : 2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)) ≤ 1)
    (hint : IntegrableOn (fun τ => cosTransform h τ ^ 2) (Ioc 0 T)) {s : ℝ} (hs0 : 0 ≤ s)
    (hLam : Lam a M (cT T) ≤ s ^ 2) :
    ∫ τ in Ioc 0 T, cosTransform h τ ^ 2
      ≤ (∫ w, h w ^ 2) * (s + 6 * a * T * (2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)))) := by
  set r := 2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)) with hr_def
  have hr0 : 0 ≤ r := by positivity
  set ν := ∫ w in Icc (-a) a, h w ^ 2 with hν
  have hν0 : 0 ≤ ν := setIntegral_nonneg measurableSet_Icc (fun w _ => sq_nonneg _)
  have hfull : ∫ w, h w ^ 2 = ν := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    have : a < |w| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hw
      rcases hw with h1 | h1
      · linarith [neg_abs_le w]
      · linarith [le_abs_self w]
    rw [hs w this]; ring
  rw [hfull]
  set L := ∫ w in Icc (-a) a, |h w| with hL
  have hL0 : 0 ≤ L := setIntegral_nonneg measurableSet_Icc (fun w _ => abs_nonneg _)
  have hL2 : L ^ 2 ≤ (2 * a) * ν := sq_L1_le hc ha
  -- the polynomial part
  have hA : ∫ τ in Ioc 0 T, ppoly h a M τ ^ 2 ≤ ν * s := by
    rw [ppoly_sq_int hT]
    have h1 := qform_sq_le (M := M) (c := cT T) ha hc hs
    have h2 : qform h a M (cT T) ^ 2 ≤ (ν * s) ^ 2 := by
      refine h1.trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hLam (sq_nonneg ν)
    have := abs_le_of_sq_le_sq h2 (mul_nonneg hν0 hs0)
    exact (le_abs_self _).trans this
  -- pointwise comparison
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Ioc 0 T) := fun hF =>
    (hF.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hpp : IntegrableOn (fun τ => ppoly h a M τ ^ 2) (Ioc 0 T) := by
    refine hI ?_
    unfold ppoly; fun_prop
  have hpt : ∀ τ ∈ Ioc 0 T, cosTransform h τ ^ 2 ≤ ppoly h a M τ ^ 2 + 3 * r * L ^ 2 := by
    intro τ hτ
    have hρ := rho_bound (M := M) hc hs ha hτ.1.le hτ.2 haT
    have hĥ := abs_cosT_le hc hs τ
    set ρ := cosTransform h τ - ppoly h a M τ with hρ_def
    have hρ' : |ρ| ≤ L * r := hρ
    have hp : ppoly h a M τ = cosTransform h τ - ρ := by rw [hρ_def]; ring
    have hLr : L * r ≤ L := by nlinarith
    have : cosTransform h τ ^ 2 - ppoly h a M τ ^ 2 = ρ * (2 * cosTransform h τ - ρ) := by
      rw [hp]; ring
    have h3 : ρ * (2 * cosTransform h τ - ρ) ≤ |ρ| * (2 * |cosTransform h τ| + |ρ|) := by
      calc ρ * (2 * cosTransform h τ - ρ) ≤ |ρ * (2 * cosTransform h τ - ρ)| := le_abs_self _
        _ = |ρ| * |2 * cosTransform h τ - ρ| := abs_mul _ _
        _ ≤ |ρ| * (2 * |cosTransform h τ| + |ρ|) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |2 * cosTransform h τ - ρ| ≤ |2 * cosTransform h τ| + |ρ| := abs_sub _ _
            _ = 2 * |cosTransform h τ| + |ρ| := by rw [abs_mul]; norm_num
    have h4 : |ρ| * (2 * |cosTransform h τ| + |ρ|) ≤ (L * r) * (2 * L + L) := by
      apply mul_le_mul hρ' (by linarith) (by positivity) (by positivity)
    nlinarith [mul_nonneg hL0 hr0, mul_nonneg (mul_nonneg hL0 hr0) hL0]
  have hconst : IntegrableOn (fun _ : ℝ => 3 * r * L ^ 2) (Ioc 0 T) := hI continuous_const
  have hsum : IntegrableOn (fun τ => ppoly h a M τ ^ 2 + 3 * r * L ^ 2) (Ioc 0 T) := hpp.add hconst
  have hmono := setIntegral_mono_on hint hsum measurableSet_Ioc (fun τ hτ => hpt τ hτ)
  rw [integral_add hpp hconst, setIntegral_const] at hmono
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at hmono
  simp only [smul_eq_mul, sub_zero] at hmono
  have h5 : T * (3 * r * L ^ 2) ≤ T * (3 * r * ((2 * a) * ν)) := by
    apply mul_le_mul_of_nonneg_left _ hT
    exact mul_le_mul_of_nonneg_left hL2 (by positivity)
  nlinarith [hmono, hA, h5]

end remainder

end hs

/-! ## Level `17/10`: nodes at `j/2`, `j ≤ 24` -/

section level17
open RH.Thesis

/-! ### Lower bounds for `k(j/2)`, `j ≤ 24`, by kernel computation over `ℚ` -/

end level17

end RH.Thesis.CC.Band

end
