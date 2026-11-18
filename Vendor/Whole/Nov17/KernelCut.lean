-- VENDORED from intake/raw/plans_2026-11-17/real_axis_door/KernelCut.lean@349fc9efd (whole file, sealed as it is; source sha256 7f17a4dbe1ea90a70d0be9f4922bd58426a8fe2d6950af77fe834711aee3085d): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The kernel of `ξ` cut to a window, and the zero side of its pairing with a window (step 3 of `NOTES.md` §8).

The cut `Φ_X = Φ · χ` (`χ` the record's smooth cutoff, `1` on `[−X, X]`, `0` outside `[−(X+1), X+1]`) is a window of
level `e^{2(X+1)}`. By the polarised explicit formula its pairing with a window `h` is a sum over the zeros of `ξ` of
products of the two transforms. The transform of `Φ_X` at a zero tends to that of `Φ`, which is `ξ` at the zero, so
to 0; on the strip it is bounded uniformly in `X`; and the transform of `h` at the zeros decays like `1/‖ρ‖²`. So the
sum tends to 0.

Compiled as a module with the folder's `test.sh` (it imports `LocalisedLimit` and `ZeroSidePolar` by stem).
-/
import Vendor.Whole.Nov17.LocalisedLimit
import Vendor.Whole.Nov17.ZeroSidePolar
import Vendor.Whole.Nov08.Cutoff
import Theorems.Thm_RH_Hardy_analyticOnNhd_PhiC
import Theorems.Thm_RH_Hardy_PhiC_eq_Phi

namespace RH.Connections.NullWindow

open MeasureTheory Set Filter Topology RH.Thesis RH.Thesis.Xi RH.ConnectWeil RH.EFBridge

/-! ### The kernel is smooth; its cut is a window -/

/-- The kernel is smooth: it is twice the restriction to the line of the analytic `RH.Hardy.PhiC`. On the route: its
product with a smooth cutoff is then a window. -/
theorem xiKernel_contDiff : ContDiff ℝ (⊤ : ℕ∞) xiKernel := by
  have h : xiKernel = fun u : ℝ => 2 * (RH.Hardy.PhiC (u : ℂ)).re := by
    funext u
    rw [xiKernel_eq_two_mul_Phi, RH.Hardy.PhiC_eq_Phi, Complex.ofReal_re]
  have key : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (RH.Hardy.PhiC (u : ℂ)).re) := by
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    have hmem : (u : ℂ) ∈ RH.Hardy.PhiStrip := by
      show |(u : ℂ).im| < Real.pi / 4
      rw [Complex.ofReal_im, abs_zero]
      positivity
    have h1 : AnalyticAt ℂ RH.Hardy.PhiC (u : ℂ) := RH.Hardy.analyticOnNhd_PhiC _ hmem
    have h2 : AnalyticAt ℝ RH.Hardy.PhiC (u : ℂ) := h1.restrictScalars
    have h3 : AnalyticAt ℝ (fun t : ℝ => RH.Hardy.PhiC (t : ℂ)) u :=
      AnalyticAt.comp (g := RH.Hardy.PhiC) (f := fun t : ℝ => (t : ℂ)) h2 (Complex.ofRealCLM.analyticAt u)
    have h4 : AnalyticAt ℝ (fun t : ℝ => (RH.Hardy.PhiC (t : ℂ)).re) u :=
      AnalyticAt.comp (g := Complex.re) (f := fun t : ℝ => RH.Hardy.PhiC (t : ℂ))
        (Complex.reCLM.analyticAt _) h3
    exact h4.contDiffAt
  rw [h]
  exact contDiff_const.mul key

/-- The kernel cut by the record's smooth cutoff: equal to the kernel on `[−X, X]`, zero outside `[−(X+1), X+1]`.
On the route: the windows that are null in the limit. -/
noncomputable def xiCut (X : ℝ) (u : ℝ) : ℝ := xiKernel u * RH.LevelThree.cutoff (X + 1) X u

/-- The cut is a window of level `e^{2(X+1)}`. -/
theorem xiCut_isWindow {X : ℝ} (hX : 0 ≤ X) : IsWindow (Real.exp (2 * (X + 1))) (xiCut X) :=
  RH.LevelThree.isWindow_mul_cutoff (x := Real.exp (2 * (X + 1))) (r := X + 1) (s := X)
    xiKernel_contDiff xiKernel_even (by nlinarith) (by linarith) (by rw [Real.log_exp]; linarith)

theorem xiCut_eq {X u : ℝ} (hX : 0 ≤ X) (hu : |u| ≤ X) : xiCut X u = xiKernel u := by
  unfold xiCut
  rw [RH.LevelThree.cutoff_eq_one (by nlinarith) hu, mul_one]

theorem abs_xiCut_le (X u : ℝ) : |xiCut X u| ≤ |xiKernel u| := by
  unfold xiCut
  rw [abs_mul, abs_of_nonneg (RH.LevelThree.cutoff_nonneg _ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (RH.LevelThree.cutoff_le_one _ _ _)

theorem xiCut_measurable (X : ℝ) : Measurable (xiCut X) :=
  xiKernel_measurable.mul (RH.LevelThree.cutoff_contDiff _ _).continuous.measurable

/-- At each point the cut is the kernel from some `X` on. -/
theorem xiCut_tendsto (u : ℝ) : Tendsto (fun X : ℝ => xiCut X u) atTop (𝓝 (xiKernel u)) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (max |u| 0)] with X hX
  exact (xiCut_eq (le_trans (le_max_right _ _) hX) (le_trans (le_max_left _ _) hX)).symm

/-! ### The transforms of the cuts -/

/-- `|Φ(u)| e^{c|u|}` is integrable, for every real `c`. -/
theorem xiKernel_abs_integrable (c : ℝ) : Integrable fun u : ℝ => |xiKernel u| * Real.exp (c * |u|) := by
  refine (xiKernel_integrable_mul_exp_abs c).abs.congr (Eventually.of_forall fun u => ?_)
  show |xiKernel u * Real.exp (c * |u|)| = |xiKernel u| * Real.exp (c * |u|)
  rw [abs_mul, Real.abs_exp]

/-- `∫ |Φ(u)| e^{|u|/2} du`: the bound for the transforms of the cuts on the strip `|Re z| ≤ ½`. -/
noncomputable def xiKernelMass : ℝ := ∫ u : ℝ, |xiKernel u| * Real.exp (1 / 2 * |u|)

theorem xiKernelMass_nonneg : 0 ≤ xiKernelMass :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

theorem norm_cut_term_le (X : ℝ) (z : ℂ) (u : ℝ) :
    ‖(xiCut X u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤ |xiKernel u| * Real.exp (|z.re| * |u|) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (z * (u : ℂ)).re = z.re * u := by simp [Complex.mul_re]
  rw [hre]
  have h1 : z.re * u ≤ |z.re| * |u| := by
    calc z.re * u ≤ |z.re * u| := le_abs_self _
      _ = |z.re| * |u| := abs_mul _ _
  exact mul_le_mul (abs_xiCut_le X u) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le (abs_nonneg _)

/-- The transform of the cut tends to the transform of the kernel, at every complex `z`. -/
theorem cTransform_xiCut_tendsto (z : ℂ) :
    Tendsto (fun X : ℝ => cTransform (xiCut X) z) atTop (𝓝 (cTransform xiKernel z)) := by
  unfold cTransform
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => |xiKernel u| * Real.exp (|z.re| * |u|)) ?_ ?_ (xiKernel_abs_integrable _) ?_
  · refine Eventually.of_forall fun X => ?_
    have hm := xiCut_measurable X
    exact (by fun_prop :
      Measurable fun u : ℝ => (xiCut X u : ℂ) * Complex.exp (z * (u : ℂ))).aestronglyMeasurable
  · exact Eventually.of_forall fun X => Eventually.of_forall fun u => norm_cut_term_le X z u
  · refine Eventually.of_forall fun u => ?_
    exact ((Complex.continuous_ofReal.tendsto _).comp (xiCut_tendsto u)).mul_const _

/-- On the strip `|Re z| ≤ ½` the transforms of the cuts are bounded by `∫ |Φ| e^{|u|/2}`, uniformly in the cut. -/
theorem norm_cTransform_xiCut_le (X : ℝ) {z : ℂ} (hz : |z.re| ≤ 1 / 2) :
    ‖cTransform (xiCut X) z‖ ≤ xiKernelMass := by
  unfold cTransform xiKernelMass
  calc ‖∫ u : ℝ, (xiCut X u : ℂ) * Complex.exp (z * (u : ℂ))‖
      ≤ ∫ u : ℝ, ‖(xiCut X u : ℂ) * Complex.exp (z * (u : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, |xiKernel u| * Real.exp (1 / 2 * |u|) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg _)
          (xiKernel_abs_integrable _) (Eventually.of_forall fun u => ?_)
        refine (norm_cut_term_le X z u).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz (abs_nonneg _))) (abs_nonneg _)

/-! ### The parts at the zeros -/

theorem coshPart_eq_re {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : ℂ) :
    coshPart g ρ = (cTransform g (ρ - 1 / 2)).re := (mellinWindow_re hg ρ).symm

theorem sinhPart_eq_im {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : ℂ) :
    sinhPart g ρ = (cTransform g (ρ - 1 / 2)).im := (mellinWindow_im hg ρ).symm

/-- On the critical line the cosh part is the cosine transform. -/
theorem cosTransform_eq_coshPart (g : ℝ → ℝ) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    cosTransform g ρ.im = coshPart g ρ := by
  unfold cosTransform coshPart
  rw [hρ]
  simp

/-- A zero of `ξ`, moved by `−½`, lies in the strip `|Re z| ≤ ½`. -/
theorem xiZero_re_abs (u : XiZeros) : |(u.val - 1 / 2 : ℂ).re| ≤ 1 / 2 := by
  obtain ⟨_, h0, h1⟩ := (xi_zero_iff u.val).mp u.property
  have h : (u.val - 1 / 2 : ℂ).re = u.val.re - 1 / 2 := by simp
  rw [h, abs_le]
  constructor <;> linarith

/-- **The decay of a window's transform at the zeros, in norm.** For a window `g` there is `K ≥ 0` with
`‖∫ g(t) e^{(ρ − ½)t} dt‖ ≤ K/‖ρ‖²` at every zero `ρ` of `ξ`. On the route: the summable factor of the zero side. -/
theorem transform_decay {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : XiZeros, ‖cTransform g (u.val - 1 / 2)‖ ≤ K / ‖u.val‖ ^ 2 := by
  set a : ℝ := Real.log x / 2 with ha
  set C0 : ℝ := Real.exp (a / 2) * ∫ t, |g t| with hC0
  set C2 : ℝ := Real.exp (a / 2) * ∫ t, |deriv (deriv g) t| with hC2
  have hC0n : 0 ≤ C0 := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun t => abs_nonneg _)
  have hC2n : 0 ≤ C2 := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun t => abs_nonneg _)
  have hd1 := contDiff_infty_iff_deriv.mp hg.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hs2 : ∀ t, a < |t| → deriv (deriv g) t = 0 :=
    deriv_zero_of_support (deriv_zero_of_support hg.support)
  refine ⟨2 * C0 + 2 * C2, by linarith, fun u => ?_⟩
  set ρ : ℂ := u.val with hρ
  obtain ⟨_, hre0, hre1⟩ := (xi_zero_iff ρ).mp u.property
  set z : ℂ := ρ - 1 / 2 with hzdef
  have hzre : z.re = ρ.re - 1 / 2 := by simp [hzdef]
  have hzim : z.im = ρ.im := by simp [hzdef]
  have hzabs : |z.re| ≤ 1 / 2 := by rw [hzre, abs_le]; constructor <;> linarith
  set T : ℂ := cTransform g z with hT
  have hT0 : ‖T‖ ≤ C0 := norm_cTransform_le hg.smooth.continuous hg.support hzabs
  have hρn : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hρpos : 0 < ‖ρ‖ ^ 2 := by rw [hρn]; nlinarith [sq_nonneg ρ.im]
  rw [le_div_iff₀ hρpos]
  by_cases hbig : ‖ρ‖ ^ 2 ≤ 2
  · have h1 := mul_le_mul_of_nonneg_left hbig (norm_nonneg T)
    linarith
  · have hbig' : 2 < ‖ρ‖ ^ 2 := not_le.mp hbig
    have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hzlow : ‖ρ‖ ^ 2 / 2 ≤ ‖z‖ ^ 2 := by
      rw [hzn, hzim, hρn]; nlinarith [sq_nonneg z.re]
    have hzpos : 0 < ‖z‖ ^ 2 := by linarith
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0] at hzpos; simp at hzpos
    have hT2 : ‖T‖ * ‖z‖ ^ 2 ≤ C2 := by
      rw [hT, cTransform_eq_deriv2 hg hz0, norm_mul, norm_div, norm_one, norm_pow]
      have h3 : ‖cTransform (deriv (deriv g)) z‖ ≤ C2 :=
        norm_cTransform_le hd2.2.continuous hs2 hzabs
      rw [one_div, mul_comm, ← mul_assoc, mul_inv_cancel₀ hzpos.ne', one_mul]
      exact h3
    have h4 : ‖T‖ * ‖ρ‖ ^ 2 ≤ 2 * C2 := by nlinarith [norm_nonneg T]
    linarith

/-- The transform of the cut at a zero of `ξ` tends to 0: its limit is the transform of the kernel, which is `ξ` at
the zero. -/
theorem cTransform_xiCut_zero_tendsto (u : XiZeros) :
    Tendsto (fun X : ℝ => cTransform (xiCut X) (u.val - 1 / 2)) atTop (𝓝 0) := by
  have h := cTransform_xiCut_tendsto (u.val - 1 / 2)
  have h0 : cTransform xiKernel (u.val - 1 / 2) = 0 := kernelTransform_eq_zero u.property
  rwa [h0] at h

theorem coshPart_xiCut_tendsto (u : XiZeros) :
    Tendsto (fun X : ℝ => coshPart (xiCut X) u.val) atTop (𝓝 0) := by
  have hre : Tendsto (fun X : ℝ => (cTransform (xiCut X) (u.val - 1 / 2)).re) atTop (𝓝 (0 : ℂ).re) :=
    (Complex.continuous_re.tendsto 0).comp (cTransform_xiCut_zero_tendsto u)
  rw [Complex.zero_re] at hre
  refine Tendsto.congr' ?_ hre
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  exact (coshPart_eq_re (xiCut_isWindow hX) u.val).symm

theorem sinhPart_xiCut_tendsto (u : XiZeros) :
    Tendsto (fun X : ℝ => sinhPart (xiCut X) u.val) atTop (𝓝 0) := by
  have him : Tendsto (fun X : ℝ => (cTransform (xiCut X) (u.val - 1 / 2)).im) atTop (𝓝 (0 : ℂ).im) :=
    (Complex.continuous_im.tendsto 0).comp (cTransform_xiCut_zero_tendsto u)
  rw [Complex.zero_im] at him
  refine Tendsto.congr' ?_ him
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  exact (sinhPart_eq_im (xiCut_isWindow hX) u.val).symm

theorem abs_coshPart_xiCut_le {X : ℝ} (hX : 0 ≤ X) (u : XiZeros) :
    |coshPart (xiCut X) u.val| ≤ xiKernelMass := by
  rw [coshPart_eq_re (xiCut_isWindow hX)]
  exact (Complex.abs_re_le_norm _).trans (norm_cTransform_xiCut_le X (xiZero_re_abs u))

theorem abs_sinhPart_xiCut_le {X : ℝ} (hX : 0 ≤ X) (u : XiZeros) :
    |sinhPart (xiCut X) u.val| ≤ xiKernelMass := by
  rw [sinhPart_eq_im (xiCut_isWindow hX)]
  exact (Complex.abs_im_le_norm _).trans (norm_cTransform_xiCut_le X (xiZero_re_abs u))

/-! ### The zero side tends to 0 -/

/-- A sum over the zeros whose terms tend to 0 under a summable bound tends to 0. -/
theorem tsum_tendsto_zero_of_dominated {F : ℝ → XiZeros → ℝ} {bound : XiZeros → ℝ} (hb : Summable bound)
    (hF : ∀ u, Tendsto (fun X => F X u) atTop (𝓝 0)) (hle : ∀ᶠ X in atTop, ∀ u, |F X u| ≤ bound u) :
    Tendsto (fun X => ∑' u, F X u) atTop (𝓝 0) := by
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := F) (g := fun _ => (0 : ℝ)) hb hF
    (by simpa only [Real.norm_eq_abs] using hle)
  simpa using key

/-- **The pairing of the cut kernel with a window tends to 0.** For a window `h`, the form of level `e^{2(X+1)}` on
the pair (the cut `Φ_X`, `h`) tends to 0 as `X → ∞`. On the route: the zero side of the explicit formula for the
kernel of `ξ` is zero, read as a limit over its cuts. -/
theorem weilB_xiCut_tendsto_zero {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) :
    Tendsto (fun X : ℝ => weilB (Real.exp (2 * (X + 1))) (xiCut X) h) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := transform_decay hh
  have hM0 : 0 ≤ xiKernelMass := xiKernelMass_nonneg
  have hhA : ∀ u : XiZeros, |coshPart h u.val| ≤ K / ‖u.val‖ ^ 2 := fun u => by
    rw [coshPart_eq_re hh]; exact (Complex.abs_re_le_norm _).trans (hK u)
  have hhB : ∀ u : XiZeros, |sinhPart h u.val| ≤ K / ‖u.val‖ ^ 2 := fun u => by
    rw [sinhPart_eq_im hh]; exact (Complex.abs_im_le_norm _).trans (hK u)
  have hm0 : ∀ u : XiZeros, (0 : ℝ) ≤ xiDivisor u.val := fun u => xiDivisor_nonneg u.val
  have hq0 : ∀ u : XiZeros, 0 ≤ (xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2 := fun u =>
    div_nonneg (hm0 u) (sq_nonneg _)
  have hMK : 0 ≤ xiKernelMass * K := mul_nonneg hM0 hK0
  have hbs : Summable fun u : XiZeros => (xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2 * (2 * (xiKernelMass * K)) :=
    xiZeros_summable_divisor_inv_sq.mul_right _
  -- the part on the line
  have hon : Tendsto (fun X : ℝ => ∑' u : XiZeros,
      (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
        (cosTransform (xiCut X) u.val.im * cosTransform h u.val.im)) atTop (𝓝 0) := by
    refine tsum_tendsto_zero_of_dominated hbs (fun u => ?_) ?_
    · by_cases hu : u.val.re = 1 / 2
      · have h1 : Tendsto (fun X : ℝ => cosTransform (xiCut X) u.val.im) atTop (𝓝 0) :=
          (coshPart_xiCut_tendsto u).congr fun X => (cosTransform_eq_coshPart _ hu).symm
        have h2 := (h1.mul_const (cosTransform h u.val.im)).const_mul
          (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0)
        rwa [zero_mul, mul_zero] at h2
      · simp only [if_neg hu, zero_mul]
        exact tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX u
      by_cases hu : u.val.re = 1 / 2
      · rw [if_pos hu, abs_mul, abs_mul, abs_of_nonneg (hm0 u), cosTransform_eq_coshPart _ hu,
          cosTransform_eq_coshPart _ hu]
        calc (xiDivisor u.val : ℝ) * (|coshPart (xiCut X) u.val| * |coshPart h u.val|)
            ≤ (xiDivisor u.val : ℝ) * (xiKernelMass * (K / ‖u.val‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (abs_coshPart_xiCut_le hX u) (hhA u) (abs_nonneg _) hM0) (hm0 u)
          _ = (xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2 * (xiKernelMass * K) := by ring
          _ ≤ (xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2 * (2 * (xiKernelMass * K)) :=
              mul_le_mul_of_nonneg_left (by linarith) (hq0 u)
      · rw [if_neg hu, zero_mul, abs_zero]
        exact mul_nonneg (hq0 u) (by linarith)
  -- the part off the line
  have hoff : Tendsto (fun X : ℝ => ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else
      (xiDivisor u.val : ℝ) * (coshPart (xiCut X) u.val * coshPart h u.val
        - sinhPart (xiCut X) u.val * sinhPart h u.val)) atTop (𝓝 0) := by
    refine tsum_tendsto_zero_of_dominated hbs (fun u => ?_) ?_
    · by_cases hu : u.val.re = 1 / 2
      · simp only [if_pos hu]
        exact tendsto_const_nhds
      · simp only [if_neg hu]
        have h2 := (((coshPart_xiCut_tendsto u).mul_const (coshPart h u.val)).sub
          ((sinhPart_xiCut_tendsto u).mul_const (sinhPart h u.val))).const_mul (xiDivisor u.val : ℝ)
        have e : (xiDivisor u.val : ℝ) * (0 * coshPart h u.val - 0 * sinhPart h u.val) = 0 := by ring
        rwa [e] at h2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX u
      by_cases hu : u.val.re = 1 / 2
      · rw [if_pos hu, abs_zero]
        exact mul_nonneg (hq0 u) (by linarith)
      · rw [if_neg hu, abs_mul, abs_of_nonneg (hm0 u)]
        have t1 : |coshPart (xiCut X) u.val * coshPart h u.val| ≤ xiKernelMass * (K / ‖u.val‖ ^ 2) := by
          rw [abs_mul]
          exact mul_le_mul (abs_coshPart_xiCut_le hX u) (hhA u) (abs_nonneg _) hM0
        have t2 : |sinhPart (xiCut X) u.val * sinhPart h u.val| ≤ xiKernelMass * (K / ‖u.val‖ ^ 2) := by
          rw [abs_mul]
          exact mul_le_mul (abs_sinhPart_xiCut_le hX u) (hhB u) (abs_nonneg _) hM0
        calc (xiDivisor u.val : ℝ) * |coshPart (xiCut X) u.val * coshPart h u.val
              - sinhPart (xiCut X) u.val * sinhPart h u.val|
            ≤ (xiDivisor u.val : ℝ) * (xiKernelMass * (K / ‖u.val‖ ^ 2)
                + xiKernelMass * (K / ‖u.val‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add t1 t2)) (hm0 u)
          _ = (xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2 * (2 * (xiKernelMass * K)) := by ring
  have hsum := hon.add hoff
  rw [add_zero] at hsum
  refine Tendsto.congr' ?_ hsum
  filter_upwards [eventually_ge_atTop (max 0 (Real.log y / 2))] with X hX
  have hX0 : 0 ≤ X := le_trans (le_max_left _ _) hX
  have hXy : Real.log y / 2 ≤ X := le_trans (le_max_right _ _) hX
  have hx1 : 1 < Real.exp (2 * (X + 1)) := Real.one_lt_exp_iff.mpr (by linarith)
  have hhx : IsWindow (Real.exp (2 * (X + 1))) h :=
    ⟨hh.smooth, hh.even, fun w hw => hh.support w (by rw [Real.log_exp] at hw; linarith)⟩
  exact (weilB_eq_zeroSide hx1 (xiCut_isWindow hX0) hhx).symm

/-- **The whole-line form of the cut kernel against a window tends to 0.** For a window `h` of a level `y > 1`,
`B_∞(Φ_X, h) → 0` as `X → ∞`. On the route: with the convergence `B_∞(Φ_X, h) → B_∞(Φ, h)` it gives that the kernel
of `ξ` is a null vector of the whole-line form. -/
theorem weilBInf_xiCut_tendsto_zero {y : ℝ} (hy : 1 < y) {h : ℝ → ℝ} (hh : IsWindow y h) :
    Tendsto (fun X : ℝ => weilBInf (xiCut X) h) atTop (𝓝 0) := by
  refine Tendsto.congr' ?_ (weilB_xiCut_tendsto_zero hh)
  filter_upwards [eventually_ge_atTop (max 0 (Real.log y / 2))] with X hX
  have hX0 : 0 ≤ X := le_trans (le_max_left _ _) hX
  have hXy : Real.log y / 2 ≤ X := le_trans (le_max_right _ _) hX
  have hyx : y ≤ Real.exp (2 * (X + 1)) := by
    have h1 : Real.log y ≤ 2 * (X + 1) := by linarith
    calc y = Real.exp (Real.log y) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (2 * (X + 1)) := Real.exp_le_exp.mpr h1
  exact (weilBInf_eq_weilB hy hyx (xiCut_isWindow hX0).support hh.support).symm

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.xiKernel_contDiff
#print axioms RH.Connections.NullWindow.xiCut_isWindow
#print axioms RH.Connections.NullWindow.xiCut_eq
#print axioms RH.Connections.NullWindow.abs_xiCut_le
#print axioms RH.Connections.NullWindow.xiCut_measurable
#print axioms RH.Connections.NullWindow.xiCut_tendsto
#print axioms RH.Connections.NullWindow.xiKernel_abs_integrable
#print axioms RH.Connections.NullWindow.xiKernelMass_nonneg
#print axioms RH.Connections.NullWindow.norm_cut_term_le
#print axioms RH.Connections.NullWindow.cTransform_xiCut_tendsto
#print axioms RH.Connections.NullWindow.norm_cTransform_xiCut_le
#print axioms RH.Connections.NullWindow.coshPart_eq_re
#print axioms RH.Connections.NullWindow.sinhPart_eq_im
#print axioms RH.Connections.NullWindow.cosTransform_eq_coshPart
#print axioms RH.Connections.NullWindow.xiZero_re_abs
#print axioms RH.Connections.NullWindow.transform_decay
#print axioms RH.Connections.NullWindow.cTransform_xiCut_zero_tendsto
#print axioms RH.Connections.NullWindow.coshPart_xiCut_tendsto
#print axioms RH.Connections.NullWindow.sinhPart_xiCut_tendsto
#print axioms RH.Connections.NullWindow.abs_coshPart_xiCut_le
#print axioms RH.Connections.NullWindow.abs_sinhPart_xiCut_le
#print axioms RH.Connections.NullWindow.tsum_tendsto_zero_of_dominated
#print axioms RH.Connections.NullWindow.weilB_xiCut_tendsto_zero
#print axioms RH.Connections.NullWindow.weilBInf_xiCut_tendsto_zero
