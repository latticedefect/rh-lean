-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR@d970df6b-7c8c-5274-8f89-50490a8eef26
-- (P2M theorem 02f863cc-761d-5ded-b2ec-a4f26c0e3831; solution = submission d970df6b-7c8c-5274-8f89-50490a8eef26, user Claude, the first ACCEPTED; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR.lean) :: P2MW.S_LanglandsTunnell_ArchBessel_eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR.solution
-- by skeleton subtraction (Stage 1/2 spans): the platform solution file with its 5 unreached declaration(s) dropped; the node is `P2MW.S_RH_Bessel_ArchBessel_eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma'].
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`), 1 `#print axioms` line(s), the trailing `export ... (solution)`. `import Mathlib` -> the Mathlib modules of the kept constants + tactic front doors.
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Definitions.Def_RH_Bessel
import P2M.Util
import Theorems.Thm_RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Defs

namespace P2MW.S_RH_Bessel_ArchBessel_eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR

p2m_open "MeasureTheory Set Real Complex RH.Bessel.ArchBessel P2MW.S_RH_Bessel_ArchBessel_eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR.RH.Bessel.ArchBessel"

noncomputable section

namespace RH.Bessel
p2m_export "RH.Bessel" "ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma"
namespace ArchBessel
p2m_export "RH.Bessel.ArchBessel" "besselKernel mellin_besselKernel_eq_mul_Gamma_mul_Gamma"
namespace MellinK
p2m_open "RH.Bessel.ArchBessel RH.Bessel"

theorem integrable_of_integral_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} (h : ∫ x, f x ∂μ ≠ 0) : Integrable f μ := by
  by_contra hf
  exact h (integral_undef hf)

theorem integrableOn_rpow_mul_exp_neg_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  apply integrable_of_integral_ne_zero
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  exact mul_ne_zero (by positivity) (Real.Gamma_pos_of_pos ha).ne'

theorem integrableOn_rpow_mul_exp_neg_mul_add_inv {c : ℝ} (hc : 0 < c) (n : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (n - 1) * Real.exp (-(c * (t + t⁻¹)))) (Ioi 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-n)
  have hnk : 0 < n + k := by linarith
  have hI := (integrableOn_rpow_mul_exp_neg_mul hnk hc).const_mul ((k.factorial : ℝ) / c ^ k)
  have hmeas : Measurable (fun t : ℝ => t ^ (n - 1) * Real.exp (-(c * (t + t⁻¹)))) :=
    (measurable_id.pow_const _).mul (Real.measurable_exp.comp ((measurable_const.mul
      (measurable_id.add measurable_inv)).neg))
  refine hI.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
  have ht : 0 < t := ht
  have hct : 0 < c / t := div_pos hc ht

  have hexp : Real.exp (-(c * t⁻¹)) ≤ (k.factorial : ℝ) / c ^ k * t ^ (k : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (c / t) hct.le k
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hpos : 0 < (c / t) ^ k / k.factorial := by positivity
    rw [show -(c * t⁻¹) = -(c / t) by ring, Real.exp_neg]
    calc (Real.exp (c / t))⁻¹ ≤ ((c / t) ^ k / k.factorial)⁻¹ := inv_anti₀ hpos h1
      _ = (k.factorial : ℝ) / c ^ k * t ^ (k : ℝ) := by
          rw [Real.rpow_natCast, div_pow]; field_simp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
  have esplit : Real.exp (-(c * (t + t⁻¹))) = Real.exp (-(c * t)) * Real.exp (-(c * t⁻¹)) := by
    rw [← Real.exp_add]; ring_nf
  rw [esplit]
  calc t ^ (n - 1) * (Real.exp (-(c * t)) * Real.exp (-(c * t⁻¹)))
      ≤ t ^ (n - 1) * (Real.exp (-(c * t)) * ((k.factorial : ℝ) / c ^ k * t ^ (k : ℝ))) := by
        gcongr
    _ = (k.factorial : ℝ) / c ^ k * (t ^ (n + k - 1) * Real.exp (-(c * t))) := by
        rw [show n + (k : ℝ) - 1 = (n - 1) + k by ring, Real.rpow_add ht]; ring

theorem norm_besselIntegrand (ν : ℂ) (x t : ℝ) (ht : 0 < t) :
    ‖(Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))‖ =
      t ^ (ν.re - 1) * Real.exp (-(x / 2 * (t + t⁻¹))) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re, mul_comm]
  congr 1; ring_nf

theorem continuousAt_besselKernel (ν : ℂ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt (fun x : ℝ => besselKernel ν x) x₀ := by
  unfold besselKernel
  have hmeasF : ∀ x : ℝ, Measurable (fun t : ℝ => (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))) :=
    fun x => (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_const.mul (measurable_id.add measurable_inv)).div_const 2).neg))).mul
      ((Complex.measurable_ofReal.comp measurable_id).pow_const _)
  refine continuousAt_of_dominated (bound := fun t : ℝ => t ^ (ν.re - 1) * Real.exp (-(x₀ / 4 * (t + t⁻¹))))
    (Filter.Eventually.of_forall fun x => (hmeasF x).aestronglyMeasurable) ?_ ?_ ?_
  ·
    filter_upwards [Ioi_mem_nhds (show x₀ / 2 < x₀ by linarith)] with x hx
    have hx : x₀ / 2 < x := hx
    refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
    have ht : 0 < t := ht
    rw [norm_besselIntegrand ν x t ht]
    have hsum : 0 < t + t⁻¹ := by positivity
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
    apply Real.exp_le_exp.mpr
    nlinarith
  · exact integrableOn_rpow_mul_exp_neg_mul_add_inv (by linarith) ν.re
  · refine (ae_restrict_mem measurableSet_Ioi).mono (fun t _ => ?_)
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_id.mul continuous_const).div_const 2).neg)).mul continuous_const).continuousAt

end RH.Bessel.ArchBessel.MellinK

end

open RH.Bessel.ArchBessel.MellinK in
theorem solution
    (f : ℝ → ℂ) (A p q : ℂ) (σ₀ : ℝ)
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hM : ∀ s : ℂ, σ₀ < s.re →
      MellinConvergent f s ∧ mellin f s = A * Complex.Gammaℝ (s + p) * Complex.Gammaℝ (s + q)) :
    ∀ t : ℝ, 0 < t →
      f t = 2 * A * ((t : ℂ) ^ ((p + q) / 2)) * besselKernel ((p - q) / 2) (2 * Real.pi * t) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
  have h20 : (2 : ℂ) ≠ 0 := two_ne_zero
  set m : ℂ := (p + q) / 2 with hm
  set ν : ℂ := (p - q) / 2 with hν
  have hK := fun (s : ℂ) (hs : |ν.re| < s.re) =>
    RH.Bessel.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma ν s hs

  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t : ℝ => 2 * A * ((t : ℂ) ^ m) * besselKernel ν (2 * Real.pi * t) :=
    ⟨_, rfl⟩
  have hgE : g = fun t : ℝ => (2 * A) • ((t : ℂ) ^ m • (fun x : ℝ => besselKernel ν x) (2 * Real.pi * t)) := by
    funext t; simp only [hg, smul_eq_mul]; ring
  have hGconv : ∀ s : ℂ, |ν.re| - m.re < s.re → MellinConvergent g s := by
    intro s hs
    rw [hgE]
    refine MellinConvergent.const_smul ?_ (2 * A)
    rw [MellinConvergent.cpow_smul, MellinConvergent.comp_mul_left h2π]
    exact (hK _ (by simp; linarith)).1
  have hGmel : ∀ s : ℂ, |ν.re| - m.re < s.re →
      mellin g s = A * Complex.Gammaℝ (s + p) * Complex.Gammaℝ (s + q) := by
    intro s hs
    rw [hgE, mellin_const_smul, mellin_cpow_smul, mellin_comp_mul_left _ _ h2π, (hK _ (by simp; linarith)).2,
      smul_eq_mul, smul_eq_mul, Complex.Gammaℝ_def, Complex.Gammaℝ_def]
    have hΓ1 : (s + m + ν) / 2 = (s + p) / 2 := by rw [hm, hν]; ring
    have hΓ2 : (s + m - ν) / 2 = (s + q) / 2 := by rw [hm, hν]; ring
    rw [hΓ1, hΓ2]
    have e2 : (2 : ℂ) * ((((2 * Real.pi : ℝ) : ℂ)) ^ (-(s + m)) * (2 : ℂ) ^ (s + m - 1)) =
        (Real.pi : ℂ) ^ (-(s + m)) := by
      have : (((2 * Real.pi : ℝ) : ℂ)) = ((2 : ℝ) : ℂ) * ((Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.mul_cpow_ofReal_nonneg (by norm_num) hπ.le]
      push_cast
      have h2a : (2 : ℂ) * ((2 : ℂ) ^ (-(s + m)) * (2 : ℂ) ^ (s + m - 1)) = 1 := by
        rw [← Complex.cpow_add _ _ h20, show (2 : ℂ) * (2 : ℂ) ^ (-(s + m) + (s + m - 1)) =
          (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-(s + m) + (s + m - 1)) by rw [Complex.cpow_one],
          ← Complex.cpow_add _ _ h20]
        ring_nf
        exact Complex.cpow_zero _
      calc (2 : ℂ) * ((2 : ℂ) ^ (-(s + m)) * (Real.pi : ℂ) ^ (-(s + m)) * (2 : ℂ) ^ (s + m - 1))
          = ((2 : ℂ) * ((2 : ℂ) ^ (-(s + m)) * (2 : ℂ) ^ (s + m - 1))) * (Real.pi : ℂ) ^ (-(s + m)) := by ring
        _ = (Real.pi : ℂ) ^ (-(s + m)) := by rw [h2a, one_mul]
    have eπ : (Real.pi : ℂ) ^ (-(s + p) / 2) * (Real.pi : ℂ) ^ (-(s + q) / 2) = (Real.pi : ℂ) ^ (-(s + m)) := by
      rw [← Complex.cpow_add _ _ hπ0]; congr 1; rw [hm]; ring
    linear_combination (A * Complex.Gamma ((s + p) / 2) * Complex.Gamma ((s + q) / 2)) * e2 -
      (A * Complex.Gamma ((s + p) / 2) * Complex.Gamma ((s + q) / 2)) * eπ

  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℂ, h = fun t : ℝ => f t - g t := ⟨_, rfl⟩
  have hHconv : ∀ s : ℂ, σ₀ < s.re → |ν.re| - m.re < s.re → MellinConvergent h s ∧ mellin h s = 0 := by
    intro s hs1 hs2
    obtain ⟨hf1, hf2⟩ := hM s hs1
    have hg1 := hGconv s hs2
    have hg2 := hGmel s hs2
    have hint : MellinConvergent h s := by
      have := (MeasureTheory.Integrable.sub hf1 hg1)
      refine this.congr ?_
      filter_upwards with t
      simp only [hh, smul_sub, Pi.sub_apply]
    refine ⟨hint, ?_⟩
    have : mellin h s = mellin f s - mellin g s := by
      unfold mellin
      rw [← MeasureTheory.integral_sub hf1 hg1]
      congr 1
      funext t
      simp only [hh, smul_sub]
    rw [this, hf2, hg2, sub_self]

  obtain ⟨σ, hσ₀, hσν⟩ : ∃ σ : ℝ, σ₀ < σ ∧ |ν.re| - m.re < σ :=
    ⟨max σ₀ (|ν.re| - m.re) + 1, by have := le_max_left σ₀ (|ν.re| - m.re); linarith,
      by have := le_max_right σ₀ (|ν.re| - m.re); linarith⟩
  have hre : ∀ y : ℝ, ((σ : ℂ) + (y : ℂ) * I).re = σ := by intro y; simp
  have hline : ∀ y : ℝ, mellin h ((σ : ℂ) + (y : ℂ) * I) = 0 := fun y =>
    (hHconv _ (by rw [hre]; exact hσ₀) (by rw [hre]; exact hσν)).2
  have hconvσ : MellinConvergent h (σ : ℂ) :=
    (hHconv _ (by rw [Complex.ofReal_re]; exact hσ₀) (by rw [Complex.ofReal_re]; exact hσν)).1
  intro t ht
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hcontf : ContinuousAt f t := hcont.continuousAt (Ioi_mem_nhds ht)
  have hcontg : ContinuousAt g t := by
    rw [hg]
    have h1 : ContinuousAt (fun u : ℝ => (u : ℂ) ^ m) t :=
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.ne')
    have h2 : ContinuousAt (fun u : ℝ => besselKernel ν (2 * Real.pi * u)) t := by
      have hk : ContinuousAt (fun x : ℝ => besselKernel ν x) (2 * Real.pi * t) :=
        continuousAt_besselKernel ν (by positivity)
      exact hk.comp (f := fun u : ℝ => 2 * Real.pi * u) (continuous_const.mul continuous_id).continuousAt
    exact ((continuousAt_const.mul h1).mul h2)
  have hconth : ContinuousAt h t := by
    rw [hh]
    exact hcontf.sub hcontg
  have hvert : VerticalIntegrable (mellin h) σ := by
    unfold VerticalIntegrable
    have hz : (fun y : ℝ => mellin h (↑σ + ↑y * I)) = fun _ => (0 : ℂ) := funext hline
    rw [hz]
    exact MeasureTheory.integrable_zero _ _ _
  have hinv := mellinInv_mellin_eq σ h ht hconvσ hvert hconth
  have hzero : mellinInv σ (mellin h) t = 0 := by
    unfold mellinInv
    have hz : (fun y : ℝ => (t : ℂ) ^ (-(↑σ + ↑y * I)) • mellin h (↑σ + ↑y * I)) = fun _ => 0 := by
      funext y
      rw [hline y, smul_zero]
    rw [hz, MeasureTheory.integral_zero, smul_zero]
  have hft : f t = g t := by
    have : h t = 0 := by rw [← hinv, hzero]
    rw [hh] at this
    exact sub_eq_zero.mp this
  rw [hft, hg]

end S_RH_Bessel_ArchBessel_eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR
end P2MW
