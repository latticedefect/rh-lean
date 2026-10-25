import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
Analytic comparison for the elliptic-Ricci/modular-curve candidate.

This is not an RH consumer. It proves variance domination for probability
measures and keeps the changed total-area normalization explicit. Selberg's
geometric gap, the Ricci-limit metric comparison, and a Pólya window map
are not introduced as axioms or claimed to have been constructed here.
-/

namespace RHClose.Verification.RicciSelbergComparison

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A dominated probability measure has no larger centered L2 dispersion
than the dominating constant times that of the reference measure. The
means are allowed to differ; centering at the reference mean is only an
upper bound, not an assertion that the two photon directions coincide. -/
theorem variance_le_of_measure_domination
    {mu nu : Measure Ω} [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    {C : ℝ} (hC : 0 ≤ C) (hdom : nu ≤ ENNReal.ofReal C • mu)
    {f : Ω → ℝ} (hf : MemLp f 2 mu) :
    variance f nu ≤ C * variance f mu := by
  have hfscaled : MemLp f 2 (ENNReal.ofReal C • mu) :=
    hf.smul_measure ENNReal.ofReal_ne_top
  have hfnu : MemLp f 2 nu := MemLp.mono_measure hdom hfscaled
  let a : ℝ := ∫ x, f x ∂mu
  let g : Ω → ℝ := fun x => f x - a
  have hgmu : MemLp g 2 mu := hf.sub (memLp_const a)
  have hgnu : MemLp g 2 nu := hfnu.sub (memLp_const a)
  have hgscaled : MemLp g 2 (ENNReal.ofReal C • mu) :=
    hgmu.smul_measure ENNReal.ofReal_ne_top
  calc
    variance f nu = variance g nu :=
      (variance_sub_const hfnu.aestronglyMeasurable a).symm
    _ ≤ ∫ x, g x ^ 2 ∂nu := variance_le_expectation_sq hgnu.aestronglyMeasurable
    _ ≤ ∫ x, g x ^ 2 ∂(ENNReal.ofReal C • mu) :=
      integral_mono_measure hdom (Eventually.of_forall fun x => sq_nonneg (g x))
        hgscaled.integrable_sq
    _ = C * ∫ x, g x ^ 2 ∂mu := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC]
      rfl
    _ = C * variance f mu := by
      rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable]

/-- If the raw new area is at most 3/2 times the reference area, its
normalized probability has domination factor (3/2)/m, where m is the
ratio of total areas. Dividing energy by the SAME m gives exactly 1/8.
The reference gap is an input about that measure, not a Pólya gap premise. -/
theorem eighth_gap_after_area_comparison
    {mu nu : Measure Ω} [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    {m E : ℝ} (hm : 0 < m)
    (hdom : nu ≤ ENNReal.ofReal ((3 / 2 : ℝ) / m) • mu)
    {f : Ω → ℝ} (hf : MemLp f 2 mu)
    (hgap : (3 / 16 : ℝ) * variance f mu ≤ E) :
    (1 / 8 : ℝ) * variance f nu ≤ E / m := by
  have hv := variance_le_of_measure_domination (by positivity : 0 ≤ (3 / 2 : ℝ) / m)
    hdom hf
  have hv' : m * variance f nu ≤ (3 / 2 : ℝ) * variance f mu := by
    have h := mul_le_mul_of_nonneg_left hv hm.le
    have hcancel : m * ((3 / 2 : ℝ) / m * variance f mu) =
        (3 / 2 : ℝ) * variance f mu := by field_simp
    rw [hcancel] at h
    exact h
  apply (le_div_iff₀ hm).2
  nlinarith

/-- Coordinate curvature of the elliptic Hodge metric h(y)=y. -/
theorem second_deriv_log {y : ℝ} (hy : 0 < y) :
    deriv (deriv Real.log) y = -(1 / y ^ 2) := by
  rw [Real.deriv_log']
  convert (hasDerivAt_inv hy.ne').deriv using 1
  field_simp

/-- With Ricci density -1/2 times the Euclidean log-Laplacian, the
Hodge metric contributes exactly half the hyperbolic area density. -/
theorem hodge_curvature_half_hyperbolic {y : ℝ} (hy : 0 < y) :
    -(1 / 2 : ℝ) * deriv (deriv Real.log) y = (1 / 2 : ℝ) * (1 / y ^ 2) := by
  rw [second_deriv_log hy]
  ring

/-- The converse direction of the second-derivative test, using the
existing Mathlib forward test and locality of derivatives. -/
theorem second_deriv_nonpos_at_localMax {f : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousAt f x) (hm : IsLocalMax f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra hn
  have hp : 0 < deriv (deriv f) x := lt_of_not_ge hn
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have heq : f =ᶠ[nhds x] (fun _ => f x) := by
    filter_upwards [hm, hmin] with y hymax hymin
    exact le_antisymm hymax hymin
  have hz : deriv (deriv f) x = 0 := by
    simpa only [deriv_const'] using heq.deriv.deriv_eq
  linarith

/-- Euclidean-coordinate Laplacian, with the positive-second-derivative
sign convention used in the conformal Ricci equation. -/
def coordinateLaplacian (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (deriv (fun x => u (x, p.2))) p.1 +
    deriv (deriv (fun y => u (p.1, y))) p.2

theorem coordinateLaplacian_nonpos_at_localMax
    {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hc : ContinuousAt u p) (hm : IsLocalMax u p) :
    coordinateLaplacian u p ≤ 0 := by
  have hx : ContinuousAt (fun x : ℝ => (x, p.2)) p.1 :=
    continuousAt_id.prodMk continuousAt_const
  have hy : ContinuousAt (fun y : ℝ => (p.1, y)) p.2 :=
    continuousAt_const.prodMk continuousAt_id
  have hmx : IsLocalMax (fun x => u (x, p.2)) p.1 := hm.comp_continuous hx
  have hmy : IsLocalMax (fun y => u (p.1, y)) p.2 := hm.comp_continuous hy
  exact add_nonpos
    (second_deriv_nonpos_at_localMax (hc.comp hx) hmx)
    (second_deriv_nonpos_at_localMax (hc.comp hy) hmy)

/-- At an interior maximum, the exact modular Hodge/Ricci equation forces
the conformal metric ratio below 3/2. The geometric construction of u,
its equation, and cusp control ensuring an interior maximum are separate
obligations; this theorem does not assume the desired metric bound. -/
theorem ricci_ratio_bound_at_localMax
    {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hy : 0 < p.2)
    (hc : ContinuousAt u p) (hm : IsLocalMax u p)
    (heq : coordinateLaplacian u p =
      2 * (Real.exp (u p) - 3 / 2) / p.2 ^ 2) :
    Real.exp (u p) ≤ 3 / 2 := by
  have hlap := coordinateLaplacian_nonpos_at_localMax hc hm
  rw [heq] at hlap
  have hden : 0 < p.2 ^ 2 := sq_pos_of_pos hy
  have hnum := (div_le_iff₀ hden).mp hlap
  linarith

/-- Globalize the local Ricci comparison on a compactification. The ratio
extends continuously by zero on the cusp set and is positive elsewhere.
The supplied coordinate models carry the actual conformal Ricci equation,
not the desired bound. No modular surface or window transfer is assumed to
have been constructed by this generic maximum-principle theorem. -/
theorem ricci_ratio_global_bound
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a : X → ℝ) (ha : Continuous a) (cusps : Set X)
    (hzero : ∀ x ∈ cusps, a x = 0)
    (hpositive : ∀ x, x ∉ cusps → 0 < a x)
    (hmodels : ∀ x, x ∉ cusps →
      ∃ (chart : ℝ × ℝ → X) (p : ℝ × ℝ),
        ContinuousAt chart p ∧ chart p = x ∧ 0 < p.2 ∧
          coordinateLaplacian (fun q => Real.log (a (chart q))) p =
            2 * (a x - 3 / 2) / p.2 ^ 2) :
    ∀ x, a x ≤ 3 / 2 := by
  intro x
  obtain ⟨m, _, hmax⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set X)).exists_isMaxOn
      ⟨x, Set.mem_univ x⟩ ha.continuousOn
  by_cases hm : m ∈ cusps
  · have hx := hmax (Set.mem_univ x)
    rw [hzero m hm] at hx
    change a x ≤ 0 at hx
    linarith
  · obtain ⟨chart, p, hchart, hcenter, hy, heq⟩ := hmodels m hm
    have hc : ContinuousAt (fun q => a (chart q)) p := ha.continuousAt.comp hchart
    have hpa : 0 < a (chart p) := by rw [hcenter]; exact hpositive m hm
    have hlogc : ContinuousAt (fun q => Real.log (a (chart q))) p := hc.log hpa.ne'
    have hlogmax : IsLocalMax (fun q => Real.log (a (chart q))) p := by
      have hnear : ∀ᶠ q in nhds p, 0 < a (chart q) := hc.eventually (lt_mem_nhds hpa)
      filter_upwards [hnear] with q hq
      apply Real.log_le_log hq
      rw [hcenter]
      exact hmax (Set.mem_univ (chart q))
    have heq' : coordinateLaplacian (fun q => Real.log (a (chart q))) p =
        2 * (Real.exp (Real.log (a (chart p))) - 3 / 2) / p.2 ^ 2 := by
      rw [Real.exp_log hpa, hcenter]
      exact heq
    have hbound := ricci_ratio_bound_at_localMax hy hlogc hlogmax heq'
    have hm_bound : a m ≤ 3 / 2 := by
      change Real.exp (Real.log (a (chart p))) ≤ 3 / 2 at hbound
      rw [Real.exp_log hpa, hcenter] at hbound
      exact hbound
    exact (hmax (Set.mem_univ x)).trans hm_bound

end

end RHClose.Verification.RicciSelbergComparison

#print axioms RHClose.Verification.RicciSelbergComparison.variance_le_of_measure_domination
#print axioms RHClose.Verification.RicciSelbergComparison.eighth_gap_after_area_comparison
#print axioms RHClose.Verification.RicciSelbergComparison.second_deriv_log
#print axioms RHClose.Verification.RicciSelbergComparison.hodge_curvature_half_hyperbolic
#print axioms RHClose.Verification.RicciSelbergComparison.second_deriv_nonpos_at_localMax
#print axioms RHClose.Verification.RicciSelbergComparison.coordinateLaplacian
#print axioms RHClose.Verification.RicciSelbergComparison.coordinateLaplacian_nonpos_at_localMax
#print axioms RHClose.Verification.RicciSelbergComparison.ricci_ratio_bound_at_localMax
#print axioms RHClose.Verification.RicciSelbergComparison.ricci_ratio_global_bound
