import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import Vendor.P2M.Theorems.Thm_Bochner_posDef_continuous_extension
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_Bochner_fourierTransform_nonneg -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "BochnerNonneg" -- rule WRAP: the root namespaces the file works in stay open

open MeasureTheory Complex Bochner
open scoped FourierTransform RealInnerProductSpace

namespace BochnerNonneg

/-- Primitive of `G` based at `0`. -/
noncomputable def H (G : ℝ → ℂ) (t : ℝ) : ℂ := ∫ u in (0:ℝ)..t, G u

/-- Weighted primitive `∫₀ᵗ u G u du`. -/
noncomputable def K (G : ℝ → ℂ) (t : ℝ) : ℂ := ∫ u in (0:ℝ)..t, (u : ℂ) * G u

lemma hasDerivAt_H {G : ℝ → ℂ} (hGc : Continuous G) (s : ℝ) :
    HasDerivAt (H G) (G s) s := by
  refine intervalIntegral.integral_hasDerivAt_right
    (hGc.intervalIntegrable _ _) ?_ hGc.continuousAt
  exact (hGc.stronglyMeasurableAtFilter _ _)

lemma hasDerivAt_K {G : ℝ → ℂ} (hGc : Continuous G) (s : ℝ) :
    HasDerivAt (K G) ((s : ℂ) * G s) s := by
  have hc : Continuous fun u : ℝ => (u : ℂ) * G u := by fun_prop
  refine intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) ?_ hc.continuousAt
  exact (hc.stronglyMeasurableAtFilter _ _)

/-- Cauchy's formula for repeated integration, in the form we need. -/
lemma integral_H {G : ℝ → ℂ} (hGc : Continuous G) (T : ℝ) :
    ∫ t in (0:ℝ)..T, H G t = (T : ℂ) * H G T - K G T := by
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) T,
      HasDerivAt (fun s : ℝ => (s : ℂ) * H G s - K G s) (H G s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * H G s)
        (1 * H G s + (s : ℂ) * G s) s := by
      exact (Complex.ofRealCLM.hasDerivAt).mul (hasDerivAt_H hGc s)
    have h2 := hasDerivAt_K hGc s
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * H G s - K G s)
        (1 * H G s + (s : ℂ) * G s - (s : ℂ) * G s) s := h1.sub h2
    simpa using h3
  have hint : IntervalIntegrable (H G) volume 0 T := by
    have hcont : Continuous (H G) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_H hGc s).continuousAt
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [H, K]


lemma H_continuous {G : ℝ → ℂ} (hGc : Continuous G) : Continuous (H G) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_H hGc s).continuousAt

/-- The inner integral over the square, expressed through the primitive. -/
lemma inner_integral {G : ℝ → ℂ} (hGc : Continuous G) (x T : ℝ) :
    (∫ y in (0:ℝ)..T, G (x - y)) = H G x - H G (x - T) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => G u) x]
  simp only [sub_zero]
  rw [H, H, ← intervalIntegral.integral_interval_sub_left
    (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)]

/-- The double integral over the square `[0,T]²`, in terms of the primitives. -/
lemma square_integral {G : ℝ → ℂ} (hGc : Continuous G) (T : ℝ) :
    (∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T, G (x - y))
      = ((T : ℂ) * H G T - K G T) - ((T : ℂ) * H G (-T) + K G (-T)) := by
  have hH : Continuous (H G) := H_continuous hGc
  have hstep : (∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T, G (x - y))
      = ∫ x in (0:ℝ)..T, (H G x - H G (x - T)) :=
    intervalIntegral.integral_congr fun x _ => inner_integral hGc x T
  have hc2 : Continuous fun x : ℝ => H G (x - T) :=
    hH.comp (continuous_id.sub continuous_const)
  rw [hstep, intervalIntegral.integral_sub (hH.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right (fun x => H G x) T]
  simp only [zero_sub, sub_self]
  rw [integral_H hGc T,
    show (∫ t in (-T:ℝ)..0, H G t) = -(∫ t in (0:ℝ)..(-T), H G t) from
      intervalIntegral.integral_symm _ _,
    integral_H hGc (-T)]
  push_cast
  ring


/-- The Fejér-weighted integral, in terms of the same primitives. -/
lemma fejer_integral {G : ℝ → ℂ} (hGc : Continuous G) {T : ℝ} (hT : 0 ≤ T) :
    (∫ u : ℝ, ((max (T - |u|) 0 : ℝ) : ℂ) * G u)
      = ((T : ℂ) * H G T - K G T) - ((T : ℂ) * H G (-T) + K G (-T)) := by
  have hcont : Continuous fun u : ℝ => ((max (T - |u|) 0 : ℝ) : ℂ) * G u := by fun_prop
  have hsupp : ∀ u : ℝ, u ∉ Set.Ioc (-T) T → ((max (T - |u|) 0 : ℝ) : ℂ) * G u = 0 := by
    intro u hu
    have habs : T ≤ |u| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with h | h
      · exact le_trans (by linarith [abs_nonneg u] : T ≤ -u) (neg_le_abs u)
      · exact le_trans h.le (le_abs_self u)
    have : max (T - |u|) 0 = 0 := max_eq_right (by linarith)
    simp [this]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals
      (a := (-T : ℝ)) (b := (0:ℝ)) (c := T)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hleft : (∫ u in (-T:ℝ)..0, ((max (T - |u|) 0 : ℝ) : ℂ) * G u)
      = (T : ℂ) * (H G 0 - H G (-T)) + (K G 0 - K G (-T)) := by
    rw [show (∫ u in (-T:ℝ)..0, ((max (T - |u|) 0 : ℝ) : ℂ) * G u)
        = ∫ u in (-T:ℝ)..0, ((T : ℂ) * G u + (u : ℂ) * G u) from
      intervalIntegral.integral_congr fun u hu => ?_]
    · rw [intervalIntegral.integral_add
        ((hGc.const_mul _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ => (u : ℂ) * G u).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      rw [H, H, K, K]
      rw [show (∫ u in (0:ℝ)..(0:ℝ), G u) = 0 by simp,
        show (∫ u in (0:ℝ)..(0:ℝ), (u : ℂ) * G u) = 0 by simp]
      rw [show (∫ u in (-T:ℝ)..0, G u) = -(∫ u in (0:ℝ)..(-T), G u) from
        intervalIntegral.integral_symm _ _,
        show (∫ u in (-T:ℝ)..0, (u : ℂ) * G u)
          = -(∫ u in (0:ℝ)..(-T), (u : ℂ) * G u) from intervalIntegral.integral_symm _ _]
      ring
    · rw [Set.uIcc_of_le (by linarith : (-T:ℝ) ≤ 0)] at hu
      have hu0 : u ≤ 0 := hu.2
      rw [abs_of_nonpos hu0, max_eq_left (by linarith [hu.1] : (0:ℝ) ≤ T - -u)]
      push_cast
      ring
  have hright : (∫ u in (0:ℝ)..T, ((max (T - |u|) 0 : ℝ) : ℂ) * G u)
      = (T : ℂ) * H G T - K G T := by
    rw [show (∫ u in (0:ℝ)..T, ((max (T - |u|) 0 : ℝ) : ℂ) * G u)
        = ∫ u in (0:ℝ)..T, ((T : ℂ) * G u - (u : ℂ) * G u) from
      intervalIntegral.integral_congr fun u hu => ?_]
    · rw [intervalIntegral.integral_sub
        ((hGc.const_mul _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ => (u : ℂ) * G u).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, H, K]
    · rw [Set.uIcc_of_le hT] at hu
      have hu0 : 0 ≤ u := hu.1
      rw [abs_of_nonneg hu0, max_eq_left (by linarith [hu.2] : (0:ℝ) ≤ T - u)]
      push_cast
      ring
  rw [hleft, hright, H, K]
  simp only [intervalIntegral.integral_same]
  ring


/-- The double integral over `[0,T]²` is the Fejér-weighted integral over the line. -/
lemma square_eq_fejer {G : ℝ → ℂ} (hGc : Continuous G) {T : ℝ} (hT : 0 ≤ T) :
    (∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T, G (x - y))
      = ∫ u : ℝ, ((max (T - |u|) 0 : ℝ) : ℂ) * G u := by
  rw [square_integral hGc T, fejer_integral hGc hT]

/-- Removing the Fejér weight in the limit. -/
lemma fejer_tendsto {G : ℝ → ℂ} (hGc : Continuous G) (hG : Integrable G volume) :
    Filter.Tendsto
      (fun n : ℕ => ∫ u : ℝ, ((max (1 - |u| / ((n : ℝ) + 1)) 0 : ℝ) : ℂ) * G u)
      Filter.atTop (nhds (∫ u : ℝ, G u)) := by
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun u => ‖G u‖) (fun n => by fun_prop) hG.norm ?_ ?_
  · intro n
    refine Filter.Eventually.of_forall fun u => ?_
    have h0 : (0:ℝ) ≤ max (1 - |u| / ((n : ℝ) + 1)) 0 := le_max_right _ _
    have h1 : max (1 - |u| / ((n : ℝ) + 1)) 0 ≤ 1 := by
      refine max_le ?_ zero_le_one
      have : 0 ≤ |u| / ((n : ℝ) + 1) := by positivity
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    nth_rewrite 2 [← one_mul ‖G u‖]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · refine Filter.Eventually.of_forall fun u => ?_
    have hd : Filter.Tendsto (fun n : ℕ => |u| / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |u|)
    have hm : Filter.Tendsto (fun n : ℕ => max (1 - |u| / ((n : ℝ) + 1)) 0)
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 1 - |u| / ((n : ℝ) + 1))
          Filter.atTop (nhds 1) := by simpa using hd.const_sub 1
      have hcm : Continuous fun t : ℝ => max t (0:ℝ) := continuous_id.max continuous_const
      have hcomp := hcm.continuousAt.tendsto.comp h1
      simpa [Function.comp_def] using hcomp
    have := (Complex.continuous_ofReal.continuousAt.tendsto.comp hm).mul_const (G u)
    simpa using this


/-- Child A, granted the continuous extension of positive-definiteness. -/
theorem nonneg_of_extension {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf_pd : Bochner.IsPositiveDefinite f) (ξ : ℝ) :
    0 ≤ Bochner.fourierTransform f ξ := by
  set G : ℝ → ℂ := fun u => Complex.exp (-(2 * Real.pi * Complex.I * ξ * u)) * f u with hG
  have hGc : Continuous G := by fun_prop
  have hGnorm : ∀ u : ℝ, ‖G u‖ = ‖f u‖ := by
    intro u
    rw [hG]
    simp only [norm_mul, Complex.norm_exp]
    norm_num
  have hGint : Integrable G volume :=
    Integrable.mono' hf_int.norm hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => le_of_eq (hGnorm u))
  -- the damped square integrals are nonnegative
  have hsq : ∀ n : ℕ, 0 ≤ (∫ u : ℝ,
      ((max (1 - |u| / ((n : ℝ) + 1)) 0 : ℝ) : ℂ) * G u).re := by
    intro n
    have hTpos : (0:ℝ) < (n : ℝ) + 1 := by positivity
    set φ : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * ξ * x) with hφ
    have hφc : Continuous φ := by fun_prop
    have hkey : ∀ x y : ℝ, (starRingEnd ℂ) (φ x) * φ y * f (x - y) = G (x - y) := by
      intro x y
      rw [hφ, hG]
      simp only [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofNat]
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hext := Bochner.posDef_continuous_extension f hf_cont hf_pd 0 ((n : ℝ) + 1) φ hφc
    have hrw : (∫ x in (0:ℝ)..((n : ℝ) + 1), ∫ y in (0:ℝ)..((n : ℝ) + 1),
        (starRingEnd ℂ) (φ x) * φ y * f (x - y))
        = ∫ x in (0:ℝ)..((n : ℝ) + 1), ∫ y in (0:ℝ)..((n : ℝ) + 1), G (x - y) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      exact intervalIntegral.integral_congr fun y _ => hkey x y
    rw [hrw, square_eq_fejer hGc hTpos.le] at hext
    have hscale : (∫ u : ℝ, ((max (1 - |u| / ((n : ℝ) + 1)) 0 : ℝ) : ℂ) * G u)
        = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
          ∫ u : ℝ, ((max (((n : ℝ) + 1) - |u|) 0 : ℝ) : ℂ) * G u := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have : max (1 - |u| / ((n : ℝ) + 1)) 0
          = ((n : ℝ) + 1)⁻¹ * max (((n : ℝ) + 1) - |u|) 0 := by
        rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ ((n : ℝ) + 1)⁻¹), mul_zero]
        congr 1
        field_simp
      rw [this]
      push_cast
      ring
    rw [hscale]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (by positivity) hext.2
  -- pass to the limit
  have hlim := fejer_tendsto hGc hGint
  have hre : Filter.Tendsto
      (fun n : ℕ => (∫ u : ℝ, ((max (1 - |u| / ((n : ℝ) + 1)) 0 : ℝ) : ℂ) * G u).re)
      Filter.atTop (nhds ((∫ u : ℝ, G u).re)) :=
    (Complex.continuous_re.continuousAt.tendsto).comp hlim
  exact ge_of_tendsto' hre hsq


end BochnerNonneg

open BochnerNonneg

theorem solution
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) (ξ : ℝ) :
    0 ≤ fourierTransform f ξ :=
  nonneg_of_extension hf_cont hf_int hf_pd ξ
