import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_CC
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_ConnectWeil
import Theorems.Thm_RH_Thesis_CC_hasSum_termK
import Theorems.Thm_RH_Thesis_CC_termK_nonneg
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Theorems.Thm_RH_ConnectWeil_archWin_all
import Theorems.Thm_RH_Thesis_LevyEnergy_arch_eq_levy
import Theorems.Thm_RH_Thesis_LevyEnergy_pairing_term
import Theorems.Thm_RH_Thesis_LevyEnergy_sq_sub_autocorr_nonneg
import Theorems.Thm_RH_Hammer_StripCS_autocorr_le_edge

/-!
# Connes–van Suijlekom §4: the archimedean term as the form of a distribution on `[0, L]`

Tom: "Yes, archimedean part".

Reference: A. Connes, W. D. van Suijlekom, *Quadratic forms, real zeros and echoes of the spectral action*,
arXiv:2511.23257 (`literature/papers/connes2025quadraticforms.pdf`), §4: a real distribution `D` on `[0, L]` gives the form
`Q(f, g) = ∫₀^L ((f* ∗ g)(y) + (f* ∗ g)(−y)) D(y) dy`, `(f* ∗ g)(y) = ∫ conj f(x − y) g(x) dx`.

The function side of the archimedean part: with `L = log x` and the Lévy weight `w(u) = 2e^{−u/2}/(1 − e^{−2u})`,
the archimedean term `(1/π)∫₀^∞ ĝ(τ)² k(τ) dτ` of `RH.Thesis.weilForm` is the pairing `archPair L` of the distribution
`D_arch = c_L δ₀ + ½ w(y)(δ₀ − ·)` on `[0, L]` (a finite part at `0`) with `y ↦ (G* ∗ G)(y) + (G* ∗ G)(−y)`, `G = g`.
The same functional applied to `y ↦ (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)` is the archimedean matrix entry.

Intake (not built). Compile from the repository root:
`lake env lean intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean`.
-/

set_option linter.unusedSectionVars false

namespace RH.ConnesVSQuad

open MeasureTheory Filter Topology RH.Thesis RH.Thesis.CC RH.Thesis.LevyEnergy

/-- The Lévy weight `w(u) = 2e^{−u/2}/(1 − e^{−2u})`, equal to `Σ_n 2e^{−(2n+½)u}` for `u > 0`. -/
noncomputable def levyW (u : ℝ) : ℝ := 2 * Real.exp (-u / 2) / (1 - Real.exp (-2 * u))

/-- The archimedean pairing on `[0, L]`: `c_L φ(0) + ½ ∫₀ᴸ w(y)(φ(0) − φ(y)) dy`, `c_L = (k(0) + ∫_L^∞ w)/2`. -/
noncomputable def archPair (L : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi L, levyW u) / 2 * φ 0
    + (1 / 2) * ∫ y in (0:ℝ)..L, levyW y * (φ 0 - φ y)

/-- The convolution `(f* ∗ g)(y) = ∫ conj f(x − y) g(x) dx` over the whole line, with `f*(x) = conj f(−x)`. -/
noncomputable def convStar (f g : ℝ → ℂ) (y : ℝ) : ℂ := ∫ x, star (f (x - y)) * g x

/-! ## 1. The Lévy weight -/

/-- For `u > 0`, `Σ_n 2e^{−(2n+½)u} = w(u)`: the Lévy weight is the sum of the exponential kernels of the terms of
`levyEnergy`, so the series of Lévy terms is one integral against `w`. -/
theorem levyW_hasSum {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)) (levyW u) := by
  have hr : Real.exp (-2 * u) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hr0 : 0 ≤ Real.exp (-2 * u) := (Real.exp_pos _).le
  have hgeo := (hasSum_geometric_of_lt_one hr0 hr).mul_left (2 * Real.exp (-u / 2))
  have hval : levyW u = 2 * Real.exp (-u / 2) * (1 - Real.exp (-2 * u))⁻¹ := by
    unfold levyW
    rw [div_eq_mul_inv]
  have hfun : (fun n : ℕ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u))
      = fun n : ℕ => 2 * Real.exp (-u / 2) * Real.exp (-2 * u) ^ n := by
    funext n
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hval, hfun]
  exact hgeo

/-- `w` is measurable. -/
theorem measurable_levyW : Measurable levyW := by
  unfold levyW
  fun_prop

/-- `0 ≤ w(u)` for `u > 0`. -/
theorem levyW_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ levyW u := by
  unfold levyW
  have : Real.exp (-2 * u) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h1 : 0 < 1 - Real.exp (-2 * u) := by linarith
  positivity

/-- For `L > 0`, `w` is integrable on `(L, ∞)`: the mass `∫_L^∞ w` in `c_L` is finite. -/
theorem integrableOn_levyW_Ioi {L : ℝ} (hL : 0 < L) : IntegrableOn levyW (Set.Ioi L) := by
  have hq : Real.exp (-2 * L) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  set c : ℝ := 1 - Real.exp (-2 * L) with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2) * u)) (Set.Ioi L) :=
    integrableOn_exp_mul_Ioi (by norm_num) L
  refine (hexp.const_mul (2 / c)).mono' measurable_levyW.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := lt_trans hL hu
  rw [Real.norm_eq_abs, abs_of_nonneg (levyW_nonneg hu0)]
  unfold levyW
  have hle : Real.exp (-2 * u) ≤ Real.exp (-2 * L) := by
    rw [Real.exp_le_exp]; linarith [(Set.mem_Ioi.mp hu)]
  have hcu : c ≤ 1 - Real.exp (-2 * u) := by rw [hc]; linarith
  have hE : Real.exp (-u / 2) = Real.exp (-(1 / 2) * u) := by congr 1; ring
  rw [hE, div_le_iff₀ (by linarith), mul_comm (2 / c), mul_assoc]
  have hpos : 0 < Real.exp (-(1 / 2) * u) := Real.exp_pos _
  calc 2 * Real.exp (-(1 / 2) * u) = Real.exp (-(1 / 2) * u) * (2 / c * c) := by
        field_simp
    _ ≤ Real.exp (-(1 / 2) * u) * (2 / c * (1 - Real.exp (-2 * u))) := by
        gcongr
    _ = Real.exp (-(1 / 2) * u) * (2 / c * (1 - Real.exp (-2 * u))) := rfl

/-! ## 2. The autocorrelation of a window -/

/-- `g²` is integrable for a window. -/
theorem integrable_sq_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Integrable (fun w => g w ^ 2) := by
  have hgc : Continuous g := hg.smooth.continuous
  have hsq : HasCompactSupport (fun w => g w ^ 2) :=
    (window_hasCompactSupport hg).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  exact (hgc.pow 2).integrable_of_hasCompactSupport hsq

/-- `A_g(0) = ∫ g²`: the value at `0` of the test function `2A_g` is `2‖g‖²`. -/
theorem autocorr_zero (g : ℝ → ℝ) : autocorr g 0 = ∫ w, g w ^ 2 := by
  unfold autocorr
  congr 1
  funext w
  rw [add_zero, sq]

/-- `A_g` is continuous for a window, so the Lévy integrands are measurable. -/
theorem continuous_autocorr {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Continuous (autocorr g) := by
  have hgc : Continuous g := hg.smooth.continuous
  have hcs : HasCompactSupport g := window_hasCompactSupport hg
  obtain ⟨C, hC⟩ := hgc.bounded_above_of_compact_support hcs
  have hint : Integrable g := hgc.integrable_of_hasCompactSupport hcs
  show Continuous fun t => ∫ w, g w * g (w + t)
  refine continuous_of_dominated (bound := fun w => ‖g w‖ * C) ?_ ?_ (hint.norm.mul_const C) ?_
  · intro t
    exact (hgc.mul (hgc.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · intro t
    filter_upwards with w
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · filter_upwards with w
    exact continuous_const.mul (hgc.comp (continuous_const.add continuous_id))

/-- `|A_g(u)| ≤ ‖g‖²` (from the sealed edge-strip bound), so `‖g‖² − A_g` is bounded. -/
theorem abs_autocorr_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    |autocorr g u| ≤ ∫ w, g w ^ 2 := by
  refine (RH.Hammer.StripCS.autocorr_le_edge hg u).trans ?_
  have h2 := integrable_sq_window hg
  exact integral_mono (h2.indicator measurableSet_Icc) h2
    (Set.indicator_le_self' fun v _ => sq_nonneg (g v))

/-- `A_g(u) = 0` for `u > log x`: beyond `L = log x` the test function `2A_g` vanishes, so the distribution is
only seen on `[0, L]` and the tail of `w` enters through `c_L`. -/
theorem autocorr_eq_zero_of_lt {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {u : ℝ} (hu : Real.log x < u) :
    autocorr g u = 0 := by
  unfold autocorr
  have h : (fun w => g w * g (w + u)) = fun _ => 0 := by
    funext w
    by_cases h1 : Real.log x / 2 < |w|
    · rw [hg.support w h1, zero_mul]
    · push Not at h1
      have h1' := (abs_le.mp h1).1
      have h2 : Real.log x / 2 < |w + u| := by
        rw [lt_abs]; left; linarith
      rw [hg.support _ h2, mul_zero]
  rw [h, integral_zero]

/-! ## 3. Summability of the Lévy terms -/

/-- The Lévy terms of a window are summable, so `levyEnergy g = Σ' n, levyTerm g n` is their sum and the series can be
exchanged with the integral; the partial sums are bounded by `(1/π)∫₀^∞ ĝ²(k − k(0))` through the sealed pairing and
the series of Lorentzian tails. -/
theorem summable_levyTerm {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Summable (fun n : ℕ => levyTerm g n) := by
  have hk := RH.ConnectWeil.archWin_all x g hg
  have hg2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    (integrable_cosTransform_sq hg).integrableOn
  have hdiff : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0))
      (Set.Ioi 0) := by
    refine (hk.sub (hg2.const_mul (archKernel 0))).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.sub_apply]; ring
  have hcont : ∀ n : ℕ, Continuous (termK n) := by
    intro n
    unfold termK
    have hp : ∀ τ : ℝ, ((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2 ≠ 0 := fun τ => by positivity
    exact continuous_const.sub (continuous_const.div (by fun_prop) hp)
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun τ => cosTransform g τ ^ 2 * termK n τ) (Set.Ioi 0) := by
    intro n
    have hbd : ∀ τ : ℝ, termK n τ ≤ 1 / ((n : ℝ) + 1 / 4) := by
      intro τ
      unfold termK
      have : 0 ≤ ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by positivity
      linarith
    have hmul : IntegrableOn (fun τ => termK n τ * cosTransform g τ ^ 2) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := 1 / ((n : ℝ) + 1 / 4)) hg2
        (hcont n).aestronglyMeasurable.restrict ?_
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_of_nonneg (termK_nonneg n τ)]
      exact hbd τ
    exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
  have hpartial : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
    intro N
    rw [← integral_finsetSum _ (fun n _ => hterm_int n)]
    refine setIntegral_mono_on (integrable_finsetSum _ (fun n _ => hterm_int n)) hdiff
      measurableSet_Ioi fun τ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact sum_le_hasSum (Finset.range N) (fun n _ => termK_nonneg n τ) (hasSum_termK τ)
  have hsumInt : Summable (fun n : ℕ =>
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) :=
    summable_of_sum_range_le
      (fun n => setIntegral_nonneg measurableSet_Ioi fun τ _ =>
        mul_nonneg (sq_nonneg _) (termK_nonneg n τ)) hpartial
  have heq : (fun n : ℕ => levyTerm g n) = fun n : ℕ =>
      (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ := by
    funext n
    exact (pairing_term hg n).symm
  rw [heq]
  exact hsumInt.mul_left _

/-! ## 4. The Lévy energy as one integral against `w` -/

/-- The `n`-th Lévy integrand `2e^{−(2n+½)u}(‖g‖² − A_g(u))` is integrable on `(0, ∞)` and nonnegative. -/
theorem integrableOn_levyIntegrand {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    IntegrableOn (fun u => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u))
      (Set.Ioi 0) := by
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hb
  have hb0 : 0 < b := by rw [hb]; positivity
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-b * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hA := continuous_autocorr hg
  refine (hexp.const_mul (2 * (2 * ∫ w, g w ^ 2))).mono' ?_ ?_
  · exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_const.sub hA)).aestronglyMeasurable
  · filter_upwards with u
    have h1 := abs_autocorr_le hg u
    have h2 := sq_sub_autocorr_nonneg hg u
    have hE : 0 < Real.exp (-b * u) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 : (∫ w, g w ^ 2) - autocorr g u ≤ 2 * ∫ w, g w ^ 2 := by
      have := (abs_le.mp h1).1; linarith
    calc 2 * Real.exp (-b * u) * ((∫ w, g w ^ 2) - autocorr g u)
        ≤ 2 * Real.exp (-b * u) * (2 * ∫ w, g w ^ 2) := by gcongr
      _ = 2 * (2 * ∫ w, g w ^ 2) * Real.exp (-b * u) := by ring

/-- The sum of the lower Lebesgue integrals of the Lévy integrands is finite. -/
theorem tsum_lintegral_levyIntegrand_ne_top {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    (∑' n : ℕ, ∫⁻ u in Set.Ioi (0 : ℝ),
      ‖2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)‖ₑ) ≠ ⊤ := by
  have hnn : ∀ (n : ℕ) (u : ℝ),
      0 ≤ 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u) := by
    intro n u
    have := sq_sub_autocorr_nonneg hg u
    positivity
  have heq : ∀ n : ℕ, (∫⁻ u in Set.Ioi (0 : ℝ),
      ‖2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)‖ₑ)
      = ENNReal.ofReal (levyTerm g n) := by
    intro n
    unfold levyTerm
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_levyIntegrand hg n)
      (Filter.Eventually.of_forall (hnn n))]
    refine lintegral_congr fun u => ?_
    rw [Real.enorm_eq_ofReal (hnn n u)]
  simp_rw [heq]
  have hT : ∀ n : ℕ, 0 ≤ levyTerm g n := fun n => by
    unfold levyTerm
    exact setIntegral_nonneg measurableSet_Ioi fun u _ => hnn n u
  rw [← ENNReal.ofReal_tsum_of_nonneg hT (summable_levyTerm hg)]
  exact ENNReal.ofReal_ne_top

/-- `w(u)(‖g‖² − A_g(u))` is integrable on `(0, ∞)`: the singularity `w(u) ~ 1/u` at `0` is absorbed by
`‖g‖² − A_g(u)`, so `½ ∫₀ᴸ w(y)(φ(0) − φ(y)) dy` is a genuine Lebesgue integral for `φ = 2A_g`. -/
theorem integrableOn_levyW_mul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun u => levyW u * ((∫ w, g w ^ 2) - autocorr g u)) (Set.Ioi 0) := by
  set f : ℕ → ℝ → ℝ := fun n u =>
    2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u) with hf
  have hnn : ∀ (n : ℕ) (u : ℝ), 0 ≤ f n u := by
    intro n u
    have := sq_sub_autocorr_nonneg hg u
    simp only [hf]
    positivity
  have hA := continuous_autocorr hg
  refine ⟨(measurable_levyW.mul (continuous_const.sub hA).measurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hlin : (∫⁻ u in Set.Ioi (0 : ℝ), ‖levyW u * ((∫ w, g w ^ 2) - autocorr g u)‖ₑ)
      = ∑' n : ℕ, ∫⁻ u in Set.Ioi (0 : ℝ), ‖f n u‖ₑ := by
    rw [← lintegral_tsum fun n => ((integrableOn_levyIntegrand hg n).aestronglyMeasurable).enorm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hs := (levyW_hasSum hu).mul_right ((∫ w, g w ^ 2) - autocorr g u)
    rw [← hs.tsum_eq]
    rw [Real.enorm_eq_ofReal (tsum_nonneg fun n => hnn n u),
      ENNReal.ofReal_tsum_of_nonneg (fun n => hnn n u) hs.summable]
    exact tsum_congr fun n => (Real.enorm_eq_ofReal (hnn n u)).symm
  rw [hlin]
  exact lt_top_iff_ne_top.mpr (tsum_lintegral_levyIntegrand_ne_top hg)

/-- **The Lévy energy is one integral against the Lévy weight**:
`levyEnergy g = ∫₀^∞ w(u)(‖g‖² − A_g(u)) du`. This turns the sealed archimedean identity `arch_eq_levy` into a
pairing of `2A_g` with a single distribution on `[0, ∞)`. -/
theorem levyEnergy_eq_integral {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    levyEnergy g = ∫ u in Set.Ioi (0 : ℝ), levyW u * ((∫ w, g w ^ 2) - autocorr g u) := by
  set f : ℕ → ℝ → ℝ := fun n u =>
    2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u) with hf
  have hinter : (∫ u in Set.Ioi (0 : ℝ), ∑' n : ℕ, f n u) = ∑' n : ℕ, ∫ u in Set.Ioi (0 : ℝ), f n u :=
    integral_tsum (fun n => (integrableOn_levyIntegrand hg n).aestronglyMeasurable)
      (tsum_lintegral_levyIntegrand_ne_top hg)
  have hpt : Set.EqOn (fun u => ∑' n : ℕ, f n u)
      (fun u => levyW u * ((∫ w, g w ^ 2) - autocorr g u)) (Set.Ioi 0) := fun u hu =>
    ((levyW_hasSum hu).mul_right ((∫ w, g w ^ 2) - autocorr g u)).tsum_eq
  rw [← setIntegral_congr_fun measurableSet_Ioi hpt, hinter]
  rfl

/-! ## 5. Splitting at `L = log x` -/

/-- **The split at `L = log x`**: `levyEnergy g = ∫₀ᴸ w(u)(‖g‖² − A_g(u)) du + ‖g‖² ∫_L^∞ w`, since `A_g = 0`
beyond `L`; the second term is the tail mass of `w` that the distribution `D_arch` carries as part of the Dirac
mass at `0`. -/
theorem levyEnergy_eq_split {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    levyEnergy g = (∫ u in (0:ℝ)..Real.log x, levyW u * ((∫ w, g w ^ 2) - autocorr g u))
      + (∫ w, g w ^ 2) * ∫ u in Set.Ioi (Real.log x), levyW u := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hI := integrableOn_levyW_mul hg
  have hU : Set.Ioi (0 : ℝ) = Set.Ioc 0 (Real.log x) ∪ Set.Ioi (Real.log x) :=
    (Set.Ioc_union_Ioi_eq_Ioi hL.le).symm
  have hI1 : IntegrableOn (fun u => levyW u * ((∫ w, g w ^ 2) - autocorr g u)) (Set.Ioc 0 (Real.log x)) :=
    hI.mono_set (by rw [hU]; exact Set.subset_union_left)
  have hI2 : IntegrableOn (fun u => levyW u * ((∫ w, g w ^ 2) - autocorr g u)) (Set.Ioi (Real.log x)) :=
    hI.mono_set (by rw [hU]; exact Set.subset_union_right)
  rw [levyEnergy_eq_integral hg, hU, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2,
    intervalIntegral.integral_of_le hL.le]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  simp only [autocorr_eq_zero_of_lt hg hu, sub_zero]
  ring

/-! ## 6. The archimedean term as the pairing `archPair` -/

/-- **The archimedean term is the archimedean pairing**: for a window at level `x > 1`,
`(1/π)∫₀^∞ ĝ(τ)² k(τ) dτ = archPair (log x) (2A_g)`. This identifies the archimedean term of `weilForm` with the
form of the distribution `D_arch` on `[0, log x]`, the archimedean part of the kernel whose Fourier-basis matrix is
to satisfy `RH.ConnesVS.SpecialQ` for `RH.ConnesVS.theorem_6_1`. -/
theorem arch_eq_archPair {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archPair (Real.log x) (fun y => 2 * autocorr g y) := by
  rw [arch_eq_levy hg, levyEnergy_eq_split hx hg]
  unfold archPair
  simp only [autocorr_zero]
  have h : (∫ y in (0:ℝ)..Real.log x, levyW y * (2 * (∫ w, g w ^ 2) - 2 * autocorr g y))
      = 2 * ∫ y in (0:ℝ)..Real.log x, levyW y * ((∫ w, g w ^ 2) - autocorr g y) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext y
    ring
  rw [h]
  ring

/-! ## 7. The bridge to the paper's point kernel -/

/-- For a real function `g` and `G = g` as a complex function, `(G* ∗ G)(y) + (G* ∗ G)(−y) = 2A_g(y)`: the point
kernel of the paper's form `(7)` at `f = g = G` is the test function `2A_g` that `archPair` pairs. -/
theorem convStar_add_neg_ofReal (g : ℝ → ℝ) (y : ℝ) :
    convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
        + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)
      = ((2 * autocorr g y : ℝ) : ℂ) := by
  have h1 : convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y = ((autocorr g y : ℝ) : ℂ) := by
    unfold convStar autocorr
    rw [← integral_complex_ofReal,
      ← integral_add_right_eq_self (fun x => star ((g (x - y) : ℝ) : ℂ) * ((g x : ℝ) : ℂ)) y]
    congr 1
    funext w
    simp only [add_sub_cancel_right, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have h2 : convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y) = ((autocorr g y : ℝ) : ℂ) := by
    unfold convStar autocorr
    rw [← integral_complex_ofReal]
    congr 1
    funext w
    simp only [sub_neg_eq_add, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [h1, h2]
  push_cast
  ring

/-- **The archimedean term as the paper's form**: for a window at level `x > 1` and `G = g`,
`(1/π)∫₀^∞ ĝ² k = archPair (log x) (y ↦ Re((G* ∗ G)(y) + (G* ∗ G)(−y)))`: the archimedean term of `weilForm` is the
functional `archPair (log x)` on the point kernel, the same functional that on the basis functions `U_m, U_n` gives the
archimedean matrix entry. -/
theorem arch_eq_archPair_convStar {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archPair (Real.log x) (fun y => (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
          + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)).re) := by
  rw [arch_eq_archPair hx hg]
  congr 1
  funext y
  rw [convStar_add_neg_ofReal, Complex.ofReal_re]

/-! ## 8. The pole and prime parts: `weilForm` as one pairing on `[0, log x]` -/

/-- `A_g(−t) = A_g(t)` for every real `g` (translation invariance). -/
theorem autocorr_neg (g : ℝ → ℝ) (t : ℝ) : autocorr g (-t) = autocorr g t := by
  unfold autocorr
  rw [← integral_add_right_eq_self (fun w => g w * g (w + -t)) t]
  congr 1
  funext w
  simp only [add_neg_cancel_right]
  ring

/-- `A_g` vanishes outside `[−log x, log x]` for a window, so it has compact support. -/
theorem hasCompactSupport_autocorr {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    HasCompactSupport (autocorr g) := by
  refine HasCompactSupport.intro (K := Set.Icc (-Real.log x) (Real.log x)) isCompact_Icc fun t ht => ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht | ht
  · rw [← autocorr_neg, show t = -(-t) by ring, neg_neg]
    exact autocorr_eq_zero_of_lt hg (by linarith)
  · exact autocorr_eq_zero_of_lt hg ht

/-- For an even window, `M₀(g) = ∫ g(w) e^{w/2} dw`. -/
theorem poleMoment_eq_exp_pos {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    poleMoment g = ∫ w, g w * Real.exp (w / 2) := by
  unfold poleMoment
  rw [← integral_neg_eq_self (fun w => g w * Real.exp (-w / 2)) volume]
  congr 1
  funext w
  rw [hg.even, neg_neg]

/-- `M₀(g)² = ∫ A_g(t) e^{t/2} dt` for a window (Fubini on `[−L/2, L/2] × [−L, L]`). -/
theorem poleMoment_sq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    poleMoment g ^ 2 = ∫ t, autocorr g t * Real.exp (t / 2) := by
  have hgc : Continuous g := hg.smooth.continuous
  set a : ℝ := Real.log x / 2 with ha
  set H : ℝ → ℝ → ℝ := fun w t => g w * g (w + t) * Real.exp (t / 2) with hH
  have hHc : Continuous (Function.uncurry H) := by
    simp only [hH]
    fun_prop
  have hHs : HasCompactSupport (Function.uncurry H) := by
    refine HasCompactSupport.intro (K := Set.Icc (-a) a ×ˢ Set.Icc (-(2 * a)) (2 * a))
      (isCompact_Icc.prod isCompact_Icc) fun z hz => ?_
    simp only [Function.uncurry, hH]
    rw [Set.mem_prod, not_and_or] at hz
    by_cases h1 : a < |z.1|
    · rw [hg.support _ h1]; ring
    · push Not at h1
      have hz2 : z.2 ∉ Set.Icc (-(2 * a)) (2 * a) := by
        rcases hz with hz | hz
        · exact absurd (Set.mem_Icc.mpr (abs_le.mp h1)) hz
        · exact hz
      have h3 : 2 * a < |z.2| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz2
        rcases hz2 with h | h
        · rw [lt_abs]; right; linarith
        · rw [lt_abs]; left; linarith
      have h4 : a < |z.1 + z.2| := by
        have := abs_sub_abs_le_abs_sub z.2 (-z.1)
        rw [abs_neg, sub_neg_eq_add, add_comm] at this
        linarith
      rw [hg.support _ h4]; ring
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hHc.integrable_of_hasCompactSupport hHs
  have hMM : poleMoment g ^ 2 = ∫ w, ∫ t, H w t := by
    rw [sq]
    nth_rewrite 2 [poleMoment_eq_exp_pos hg]
    unfold poleMoment
    rw [← integral_mul_const]
    congr 1
    funext w
    rw [← integral_const_mul,
      ← integral_add_right_eq_self (fun v => g w * Real.exp (-w / 2) * (g v * Real.exp (v / 2))) w]
    congr 1
    funext t
    simp only [hH]
    have he : Real.exp (t / 2) = Real.exp (-w / 2) * Real.exp ((w + t) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [add_comm t w, he]
    ring
  rw [hMM, integral_integral_swap hHi]
  congr 1
  funext t
  simp only [hH]
  rw [integral_mul_const]
  rfl

/-- **The pole part as a density on `[0, log x]`**: for a window at level `x > 1`,
`2M₀(g)² = ∫₀ᴸ 2cosh(y/2) · 2A_g(y) dy`. The pole term of `weilForm` is the form of the density `2cosh(y/2)`, the
pole kernel whose Fourier-basis matrix is the hypothesis `RH.ConnesVS.SpecialQ` of `RH.ConnesVS.theorem_6_1`. -/
theorem two_poleMoment_sq {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    2 * poleMoment g ^ 2 = ∫ y in (0:ℝ)..Real.log x, 2 * Real.cosh (y / 2) * (2 * autocorr g y) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hAc := continuous_autocorr hg
  have hAs := hasCompactSupport_autocorr hg
  have hI1 : Integrable (fun t => autocorr g t * Real.exp (t / 2)) :=
    (hAc.mul (by fun_prop)).integrable_of_hasCompactSupport hAs.mul_right
  have hI2 : Integrable (fun t => autocorr g t * Real.exp (-t / 2)) :=
    (hAc.mul (by fun_prop)).integrable_of_hasCompactSupport hAs.mul_right
  have hneg : poleMoment g ^ 2 = ∫ t, autocorr g t * Real.exp (-t / 2) := by
    rw [poleMoment_sq hg, ← integral_neg_eq_self (fun t => autocorr g t * Real.exp (t / 2)) volume]
    congr 1
    funext t
    rw [autocorr_neg]
  have hfull : 2 * poleMoment g ^ 2 = ∫ t, 2 * Real.cosh (t / 2) * autocorr g t := by
    rw [show 2 * poleMoment g ^ 2 = poleMoment g ^ 2 + poleMoment g ^ 2 by ring]
    nth_rewrite 1 [poleMoment_sq hg]
    rw [hneg, ← integral_add hI1 hI2]
    congr 1
    funext t
    rw [Real.cosh_eq, show -t / 2 = -(t / 2) by ring]
    ring
  have heven : (fun t => 2 * Real.cosh (t / 2) * autocorr g t)
      = fun t => 2 * Real.cosh (|t| / 2) * autocorr g |t| := by
    funext t
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, autocorr_neg, neg_div, Real.cosh_neg]
  have hcut : (∫ t in Set.Ioi (0 : ℝ), 2 * Real.cosh (t / 2) * autocorr g t)
      = ∫ t in Set.Ioc 0 (Real.log x), 2 * Real.cosh (t / 2) * autocorr g t := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun t ht => ?_
    have hLt : Real.log x < t := by
      rcases ht with ⟨ht1, ht2⟩
      by_contra hc
      exact ht2 ⟨ht1, not_lt.mp hc⟩
    rw [autocorr_eq_zero_of_lt hg hLt, mul_zero]
  rw [hfull, heven, integral_comp_abs (f := fun t => 2 * Real.cosh (t / 2) * autocorr g t), hcut,
    intervalIntegral.integral_of_le hL.le, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  ring

open scoped ArithmeticFunction in
/-- **The prime part as a Dirac pairing**: `−2 Σ_{n≤x} Λ(n)n^{−½} A_g(log n) = Σ_{n≤x} (−Λ(n)n^{−½}) · 2A_g(log n)`,
the pairing of `2A_g` with the prime comb `−Σ Λ(n)n^{−½} δ_{log n}` on `[0, log x]`, the prime kernel whose
Fourier-basis matrix is the hypothesis `RH.ConnesVS.SpecialQ` of `RH.ConnesVS.theorem_6_1`. -/
theorem neg_two_primeComb (x : ℝ) (g : ℝ → ℝ) :
    -(2 * primeComb x g)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n / Real.sqrt (n : ℝ)) * (2 * autocorr g (Real.log (n : ℝ))) := by
  unfold primeComb
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

open scoped ArithmeticFunction in
/-- **The truncated Weil form as one pairing on `[0, log x]`**: for a window at level `x > 1`, with `φ = 2A_g`,
`W_x(g) = ∫₀ᴸ 2cosh(y/2) φ(y) dy + archPair L φ + Σ_{n≤x} (−Λ(n)n^{−½}) φ(log n)`, `L = log x`: pole density, the
archimedean distribution and the prime comb, the three kernels whose summed Fourier-basis matrix is the hypothesis
`SpecialQ` of `RH.ConnesVS.theorem_6_1`. -/
theorem weilForm_eq_pairing {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = (∫ y in (0:ℝ)..Real.log x, 2 * Real.cosh (y / 2) * (2 * autocorr g y))
      + archPair (Real.log x) (fun y => 2 * autocorr g y)
      + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n / Real.sqrt (n : ℝ)) * (2 * autocorr g (Real.log (n : ℝ))) := by
  unfold weilForm
  rw [two_poleMoment_sq hx hg, arch_eq_archPair hx hg, ← neg_two_primeComb]
  ring

open scoped ArithmeticFunction in
/-- **The truncated Weil form as the paper's form** `(7)` at `f = g = G`, `G = g`: with
`φ(y) = Re((G* ∗ G)(y) + (G* ∗ G)(−y))`, `W_x(g) = ∫₀ᴸ 2cosh(y/2) φ(y) dy + archPair L φ + Σ_{n≤x} (−Λ(n)n^{−½}) φ(log n)`;
the same three functionals on `y ↦ (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)` give the matrix of the Weil kernel. -/
theorem weilForm_eq_pairing_convStar {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g =
      (∫ y in (0:ℝ)..Real.log x, 2 * Real.cosh (y / 2) *
          (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)).re)
      + archPair (Real.log x) (fun y => (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)).re)
      + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n / Real.sqrt (n : ℝ)) *
          (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (Real.log (n : ℝ))
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-Real.log (n : ℝ))).re := by
  simp only [convStar_add_neg_ofReal, Complex.ofReal_re]
  exact weilForm_eq_pairing hx hg

end RH.ConnesVSQuad

#print axioms RH.ConnesVSQuad.levyW_hasSum
#print axioms RH.ConnesVSQuad.measurable_levyW
#print axioms RH.ConnesVSQuad.levyW_nonneg
#print axioms RH.ConnesVSQuad.integrableOn_levyW_Ioi
#print axioms RH.ConnesVSQuad.integrable_sq_window
#print axioms RH.ConnesVSQuad.autocorr_zero
#print axioms RH.ConnesVSQuad.continuous_autocorr
#print axioms RH.ConnesVSQuad.abs_autocorr_le
#print axioms RH.ConnesVSQuad.autocorr_eq_zero_of_lt
#print axioms RH.ConnesVSQuad.summable_levyTerm
#print axioms RH.ConnesVSQuad.integrableOn_levyIntegrand
#print axioms RH.ConnesVSQuad.tsum_lintegral_levyIntegrand_ne_top
#print axioms RH.ConnesVSQuad.integrableOn_levyW_mul
#print axioms RH.ConnesVSQuad.levyEnergy_eq_integral
#print axioms RH.ConnesVSQuad.levyEnergy_eq_split
#print axioms RH.ConnesVSQuad.arch_eq_archPair
#print axioms RH.ConnesVSQuad.convStar_add_neg_ofReal
#print axioms RH.ConnesVSQuad.arch_eq_archPair_convStar
#print axioms RH.ConnesVSQuad.autocorr_neg
#print axioms RH.ConnesVSQuad.hasCompactSupport_autocorr
#print axioms RH.ConnesVSQuad.poleMoment_eq_exp_pos
#print axioms RH.ConnesVSQuad.poleMoment_sq
#print axioms RH.ConnesVSQuad.two_poleMoment_sq
#print axioms RH.ConnesVSQuad.neg_two_primeComb
#print axioms RH.ConnesVSQuad.weilForm_eq_pairing
#print axioms RH.ConnesVSQuad.weilForm_eq_pairing_convStar
