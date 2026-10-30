-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §2a :: riemannZeta_re_neg_im_zero_of_real
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S02a_Closing.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S02a_Closing = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_riemannZeta_re_neg_im_zero_of_real.solution`;
-- 5 inline helper(s) kept `private` in their source namespaces: ['evenKernel_zero_eq', 'theta_sub_one_le', 'fmodif_bound', 'h_integral', 'norm_Λ₀_le'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Quotient
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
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
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real

section

open Complex HurwitzZeta MeasureTheory Set Real

private lemma evenKernel_zero_eq (t : ℝ) : ((evenKernel 0 t : ℝ) : ℂ) = jacobiTheta (I * t) := by
  have := evenKernel_def 0 t
  simp only [ofReal_zero] at this
  rw [QuotientAddGroup.mk_zero] at this
  rw [this, jacobiTheta_eq_jacobiTheta₂]
  simp

private lemma theta_sub_one_le (t : ℝ) (ht : 1 ≤ t) : ‖((evenKernel 0 t : ℝ) : ℂ) - 1‖ ≤ t ^ (-2 : ℝ) := by
  have him : 0 < (I * (t:ℂ)).im := by simp; linarith
  have h := norm_jacobiTheta_sub_one_le him
  rw [evenKernel_zero_eq]
  refine h.trans ?_
  have hi : (I * (t:ℂ)).im = t := by simp
  rw [hi]
  have hpi : (3:ℝ) < π := Real.pi_gt_three
  have e1 : rexp (-π * t) ≤ rexp (-π) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have e2 : 4 ≤ rexp π := by
    have := Real.add_one_le_exp π; linarith
  have e3 : rexp (-π) ≤ 1/4 := by
    rw [Real.exp_neg]; rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; simpa using e2
  have e4 : 0 < rexp (-π * t) := Real.exp_pos _
  have key : 4 * rexp (-π * t) ≤ t ^ (-2:ℝ) := by
    have hq : (π * t) ^ 2 / 2 ≤ rexp (π * t) := by
      have := Real.pow_div_factorial_le_exp (x := π * t) (by positivity) 2
      simpa using this
    have hx : rexp (-π * t) = (rexp (π * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [hx, Real.rpow_neg (by linarith), Real.rpow_two]
    have ht0 : 0 < t := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h9 : 9 * t ^ 2 ≤ (π * t) ^ 2 := by rw [mul_pow]; gcongr; nlinarith
    nlinarith
  calc 2 / (1 - rexp (-π * t)) * rexp (-π * t) ≤ 4 * rexp (-π * t) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]; linarith
    _ ≤ _ := key

private lemma fmodif_bound (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1/2) (t : ℝ) (ht : 0 < t) :
    ‖(t:ℂ) ^ ((u:ℂ) - 1) • (hurwitzEvenFEPair 0).f_modif t‖ ≤ if t ≤ 1 then 1 else t ^ (-2:ℝ) := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have hre : ((u:ℂ) - 1).re = u - 1 := by simp
  rw [hre]
  rcases lt_trichotomy t 1 with h | rfl | h
  · rw [if_pos h.le]
    have hf : (hurwitzEvenFEPair 0).f_modif t
        = ((t ^ (-(1/2:ℝ)) : ℝ) : ℂ) * (((evenKernel 0 (1/t) : ℝ) : ℂ) - 1) := by
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (notMem_Ioi.mpr h.le),
        indicator_of_mem (mem_Ioo.mpr ⟨ht, h⟩), zero_add]
      simp only [hurwitzEvenFEPair, Function.comp_apply, one_mul, smul_eq_mul, mul_one]
      rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero]
      rw [Real.rpow_neg ht.le, one_div]
      push_cast
      ring
    rw [hf, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := theta_sub_one_le (1/t) (by rw [le_div_iff₀ ht]; linarith)
    have hp : (1/t) ^ (-2:ℝ) = t ^ (2:ℝ) := by
      rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]; norm_num
    rw [hp] at h1
    calc t ^ (u - 1) * (t ^ (-(1/2:ℝ)) * ‖((evenKernel 0 (1/t) : ℝ) : ℂ) - 1‖)
        ≤ t ^ (u - 1) * (t ^ (-(1/2:ℝ)) * t ^ (2:ℝ)) := by gcongr
      _ = t ^ (u + 1/2) := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht]; norm_num; ring_nf
      _ ≤ 1 := Real.rpow_le_one ht.le h.le (by linarith)
  · simp [WeakFEPair.f_modif]
  · rw [if_neg (not_le.mpr h)]
    have hf : (hurwitzEvenFEPair 0).f_modif t = ((evenKernel 0 t : ℝ) : ℂ) - 1 := by
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr h),
        indicator_of_notMem (notMem_Ioo_of_ge h.le), add_zero]
      simp [hurwitzEvenFEPair]
    rw [hf]
    have h1 := theta_sub_one_le t h.le
    have h2 : t ^ (u - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith)
    calc t ^ (u - 1) * ‖((evenKernel 0 t : ℝ) : ℂ) - 1‖ ≤ 1 * t ^ (-2:ℝ) := by
          gcongr
      _ = _ := one_mul _

private lemma h_integral : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) (Ioi 0) ∧
    ∫ t in Ioi 0, (if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) = 2 := by
  have hU : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have i1 : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) (Ioc 0 1) := by
    refine (integrableOn_const (C := (1:ℝ)) (by simp)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    simp [ht.2]
  have i2 : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    simp [not_le.mpr (mem_Ioi.mp ht)]
  refine ⟨hU ▸ i1.union i2, ?_⟩
  rw [hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2]
  have e1 : ∫ t in Ioc (0:ℝ) 1, (if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (1:ℝ)) (fun t ht ↦ by simp [ht.2])]
    simp
  have e2 : ∫ t in Ioi (1:ℝ), (if t ≤ 1 then (1:ℝ) else t ^ (-2:ℝ)) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ t ^ (-2:ℝ))
      (fun t ht ↦ by simp [not_le.mpr (mem_Ioi.mp ht)])]
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  rw [e1, e2]; norm_num

private lemma norm_Λ₀_le (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1/2) :
    ‖(hurwitzEvenFEPair 0).Λ₀ u‖ ≤ 2 := by
  rw [WeakFEPair.Λ₀, mellin]
  rw [← h_integral.2]
  refine norm_integral_le_of_norm_le h_integral.1 ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
  exact fmodif_bound u hu0 hu1 t ht

theorem _root_.P2MW.S_RH_Shot_riemannZeta_re_neg_im_zero_of_real.solution (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta (σ : ℂ)).re < 0 ∧ (riemannZeta (σ : ℂ)).im = 0 := by
  have hΛ₀ : ‖completedRiemannZeta₀ σ‖ ≤ 1 := by
    rw [completedRiemannZeta₀, completedHurwitzZetaEven₀]
    have : (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div]
    have := norm_Λ₀_le (σ / 2) (by linarith) (by linarith)
    simp only [RCLike.norm_ofNat]
    linarith
  have hre0 : (completedRiemannZeta₀ σ).re ≤ 1 := (re_le_norm _).trans hΛ₀
  have hΛ : (completedRiemannZeta σ).re < 0 := by
    rw [completedRiemannZeta_eq]
    have e1 : (1 / (σ:ℂ)).re = 1 / σ := by
      rw [show (1 / (σ:ℂ)) = ((1/σ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    have e2 : (1 / (1 - (σ:ℂ))).re = 1 / (1 - σ) := by
      rw [show (1 / (1 - (σ:ℂ))) = ((1/(1-σ) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    rw [sub_re, sub_re, e1, e2]
    have : 1 < 1 / σ := by rw [lt_div_iff₀ h0]; linarith
    have : 0 < 1 / (1 - σ) := by apply div_pos one_pos; linarith
    linarith
  have hG : Gammaℝ (σ:ℂ) = ((π ^ (-σ/2) * Real.Gamma (σ/2) : ℝ) : ℂ) := by
    rw [Gammaℝ_def, ofReal_mul, ofReal_cpow pi_pos.le, ← Complex.Gamma_ofReal]
    push_cast; ring_nf
  have hGpos : 0 < π ^ (-σ/2) * Real.Gamma (σ/2) :=
    mul_pos (rpow_pos_of_pos pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hσ0 : (σ:ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
  constructor
  · rw [riemannZeta_def_of_ne_zero hσ0, hG, div_ofReal_re]
    exact div_neg_of_neg_of_pos hΛ hGpos
  · have := riemannZeta_conj (σ:ℂ)
    rw [conj_ofReal] at this
    exact conj_eq_iff_im.mp this.symm

end
