import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_Thesis_Xi_xi_eq_completed
import Theorems.Thm_RH_Thesis_Reflection_xi_one_sub
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.ContinuousMap.Compact

set_option maxHeartbeats 4000000

/-!
# Pólya's identity `H 0 = Ξ/4`, the heat flow, and its bridges (unit 26, 2026-11-01)

Tom: "seal it and bridge it", "h_zero feel like a big deal".

**What it says.**  One Gaussian `e^{-π x²}`, summed over `ℤ`, is the Jacobi theta function `θ(t) = Σ_n e^{-π n² t}`; under the
dilation flow `x ↦ e^{u} x` (`t = e^{2u}`: the throat's flow, whose Mellin side is the archimedean Gamma factor
`π^{-s/2} Γ(s/2)`) the twice-differentiated theta function becomes Pólya's kernel
`Φ(u) = Σ_n (2π²n⁴e^{9u/2} − 3πn²e^{5u/2}) e^{-πn²e^{2u}}`, and its cosine transform is Riemann's `Ξ`:
`H 0 z = ∫_{u>0} Φ(u) cos(z u) du = ¼ Ξ(z)`, `Ξ(z) = ξ(½ + i z)` (`H_zero`).  Evenness `Φ(-u) = Φ(u)` is the theta
functional equation `θ(1/t) = √t θ(t)` differentiated twice (`HZero.polya_even`).

**Layout** (one module assembled from two committed intake files; no statement changed):
* `doors/door3/Door3.lean` §A (the real-zero door `rh_of_realRooted_approximants` and its scalar form) and §B (the definitions
  `xiLine`, `Phi`, `H`, `RealRooted`; the analytic estimates; `H_differentiable`, `H_jointContinuous`;
  `tendstoLocallyUniformly_H`; `rh_of_realRooted_times`), verbatim.  Left out: its two open statements `H_zero` (proved
  below) and `realRooted_near_zero` (`Λ ≤ 0`, RH-strength), `door3_deBruijnNewman` (which uses the latter), and §C, §D.
* `doors/hzero/HZero.lean` §1–§3 (namespace `RH.Door3.HZero`) and the final `H_zero`, verbatim.  Its §0, a verbatim copy of
  Door3's definitions and estimates kept so that file compiled alone, is the one duplicate and is not repeated (its NOTES.md).
* New: the bridges at the end (`xiLine_eq_xi`, `xiLine_eq_completed`, `xiLine_neg`, the moment identity
  `iteratedDeriv_xiLine_even` / `iteratedDeriv_xiLine_odd`, and `rh_of_realRooted_near_zero`).
-/

namespace RH.Door3

open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-! ## §A  the real-zero door (proved) -/

/-- Pólya's `Ξ(t) = ξ(1/2 + i t)`. -/
noncomputable def xiLine (t : ℂ) : ℂ := xi (1 / 2 + t * I)

/-- `s ↦ -i (s - 1/2)`, the inverse of `t ↦ 1/2 + i t`. -/
noncomputable def toT (s : ℂ) : ℂ := -I * (s - 1 / 2)

theorem toT_continuous : Continuous toT := by unfold toT; fun_prop

theorem affine_inverse (ρ : ℂ) : (1 : ℂ) / 2 + toT ρ * I = ρ := by
  unfold toT
  have h : (-I * (ρ - 1 / 2)) * I = -(I * I) * (ρ - 1 / 2) := by ring
  rw [h, Complex.I_mul_I]; ring

theorem toT_im (ρ : ℂ) : (toT ρ).im = 1 / 2 - ρ.re := by
  simp [toT, Complex.mul_im, Complex.sub_im, Complex.sub_re]

theorem xiLine_toT (s : ℂ) : xiLine (toT s) = xi s := by
  unfold xiLine; rw [affine_inverse]

theorem xi_two_ne_zero : xi 2 ≠ 0 := by
  rw [Ne, RH.Thesis.Xi.xi_zero_iff]
  rintro ⟨-, -, h⟩
  norm_num at h

theorem xi_eq_zero_of_zeta_zero {s : ℂ} (hs : 1 / 2 < s.re) (hz : riemannZeta s = 0) : xi s = 0 := by
  rw [RH.Thesis.Xi.xi_zero_iff]
  refine ⟨hz, by linarith, ?_⟩
  by_contra h
  push_neg at h
  exact riemannZeta_ne_zero_of_one_le_re h hz

/-- **The real-zero door** (copied from `RealZeroDoor.rh_of_realRooted_approximants`). -/
theorem rh_of_realRooted_approximants (F : ℕ → ℂ → ℂ) (hF : ∀ k, Differentiable ℂ (F k))
    (hreal : ∀ k z, F k z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly F xiLine atTop) :
    _root_.RiemannHypothesis := by
  have hG : TendstoLocallyUniformly (fun k => F k ∘ toT) (xiLine ∘ toT) atTop :=
    hconv.comp toT toT_continuous
  have hxi : (xiLine ∘ toT) = xi := funext xiLine_toT
  rw [hxi] at hG
  refine RH.Hurwitz.riemannHypothesis_of_zeroFree_limit xi
    (fun s _ => RH.Thesis.Xi.xi_differentiable.analyticAt s) xi_two_ne_zero
    (fun s hs _ hz => xi_eq_zero_of_zeta_zero hs hz) (fun k => F k ∘ toT)
    (fun k => ((hF k).comp (by unfold toT; fun_prop : Differentiable ℂ toT)).differentiableOn)
    ?_ (hG.tendstoLocallyUniformlyOn)
  intro k s hs h0
  have := hreal k _ h0
  rw [toT_im] at this
  linarith

/-- Scaling the target by a nonzero constant is harmless. -/
theorem rh_of_realRooted_approximants_smul (c : ℂ) (hc : c ≠ 0) (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, Differentiable ℂ (F k)) (hreal : ∀ k z, F k z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly F (fun z => c * xiLine z) atTop) :
    _root_.RiemannHypothesis := by
  refine rh_of_realRooted_approximants (fun k z => c⁻¹ * F k z) (fun k => (hF k).const_mul _)
    (fun k z hz => hreal k z ?_) ?_
  · simpa [hc] using hz
  · have hg : UniformContinuous (fun w : ℂ => c⁻¹ * w) :=
      (LipschitzWith.uniformContinuous (K := ‖c⁻¹‖₊) (by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
        simp))
    have h := hg.comp_tendstoLocallyUniformly hconv
    have hfun : ((fun w : ℂ => c⁻¹ * w) ∘ fun z => c * xiLine z) = xiLine := by
      funext z; simp [Function.comp, ← mul_assoc, inv_mul_cancel₀ hc]
    rw [hfun] at h
    exact h

/-! ## §B  the de Bruijn–Newman heat flow (thesis normalisation) -/

section DeBruijnNewman

/-- Pólya's kernel in the thesis normalisation (`RiemannHypothesis.PolyaKernel.Phi`). -/
noncomputable def Phi (u : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

/-- **The de Bruijn–Newman flow** `H t z = ∫_{u>0} e^{t u²} Φ(u) cos(z u) du` (thesis `RHClose.DeBruijnNewman.H`). -/
noncomputable def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)

/-- `H t` has only real zeros. -/
def RealRooted (t : ℝ) : Prop := ∀ z : ℂ, H t z = 0 → z.im = 0

/-! ### The analytic estimates (B1, B2 proved)
-/

section Analytic

open MeasureTheory

theorem poly_le_exp_two_mul (t L : ℝ) :
    ∀ᶠ u : ℝ in Filter.atTop, t * u ^ 2 + L * u ≤ Real.pi * Real.exp (2 * u) := by
  have h2 : (fun x : ℝ => x ^ 2) =o[Filter.atTop] fun x => Real.exp (2 * x) :=
    isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0:ℝ) < 2)
  have hεpos : (0:ℝ) < Real.pi / (2 * (|t| + 2)) := by positivity
  have hev := Asymptotics.isLittleO_iff.mp h2 hεpos
  filter_upwards [hev, Filter.eventually_ge_atTop (max 3 |L|)] with u hu huL
  have hu3 : (3:ℝ) ≤ u := le_trans (le_max_left _ _) huL
  have huL' : |L| ≤ u := le_trans (le_max_right _ _) huL
  have hu2' : u ^ 2 ≤ (Real.pi / (2 * (|t| + 2))) * Real.exp (2 * u) := by
    have habs : ‖(u:ℝ) ^ 2‖ ≤ (Real.pi / (2 * (|t| + 2))) * ‖Real.exp (2 * u)‖ := hu
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u),
      abs_of_pos (Real.exp_pos (2 * u))] at habs
  have hpos : (0:ℝ) < 2 * (|t| + 2) := by positivity
  have key : (2 * (|t| + 2)) * u ^ 2 ≤ Real.pi * Real.exp (2 * u) := by
    have hmul := mul_le_mul_of_nonneg_left hu2' hpos.le
    have hRHS : (2 * (|t| + 2)) * ((Real.pi / (2 * (|t| + 2))) * Real.exp (2 * u))
        = Real.pi * Real.exp (2 * u) := by
      field_simp
    rwa [hRHS] at hmul
  have hLu : L * u ≤ u ^ 2 := by nlinarith [le_abs_self L, huL', sq_nonneg u]
  have htu : t * u ^ 2 ≤ |t| * u ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg u)
  nlinarith [key, hLu, htu, sq_nonneg u, abs_nonneg t]

/-- `exp (A u² + L u - π e^{2u})` is integrable on `(0, ∞)`. -/
theorem integrableOn_gauss_dexp (A L : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (A * u ^ 2 + L * u - Real.pi * Real.exp (2 * u))) (Set.Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos (by fun_prop) ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [poly_le_exp_two_mul A (L + 1)] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), one_mul]
  apply Real.exp_le_exp.mpr
  linarith

/-- the bound on `Φ` for `u ≥ 0`. -/
theorem Phi_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
    |Phi u| ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) := by
  set c : ℕ → ℝ := fun n => Real.exp Real.pi * (2 * Real.pi ^ 2 * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * n))
      + 3 * Real.pi * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n))) with hc
  have hcs : Summable c := by
    have h4 := Real.summable_pow_mul_exp_neg_nat_mul 4 Real.pi_pos
    have h2 := Real.summable_pow_mul_exp_neg_nat_mul 2 Real.pi_pos
    exact ((h4.mul_left (2 * Real.pi ^ 2)).add (h2.mul_left (3 * Real.pi))).mul_left (Real.exp Real.pi)
  have hc0 : ∀ n, 0 ≤ c n := fun n => by
    simp only [hc]; positivity
  refine ⟨∑' n, c n, tsum_nonneg hc0, fun u hu => ?_⟩
  have hsum : HasSum (fun n => c n * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)))
      ((∑' n, c n) * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) :=
    hcs.hasSum.mul_right _
  unfold Phi
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hsum (fun n => ?_)
  rw [Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hc]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  have hexp : Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) ≤
      Real.exp Real.pi * Real.exp (-Real.pi * n) * Real.exp (-(Real.pi * Real.exp (2 * u))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : ((n : ℝ) ^ 2 - 1) * 1 ≤ ((n : ℝ) ^ 2 - 1) * Real.exp (2 * u) :=
      mul_le_mul_of_nonneg_left hE (by nlinarith)
    have : (n : ℝ) ^ 2 * Real.exp (2 * u) ≥ Real.exp (2 * u) + (n - 1) := by nlinarith
    nlinarith [Real.pi_pos]
  have e1 : Real.exp (5 * u / 2) ≤ Real.exp (9 * u / 2) := Real.exp_le_exp.mpr (by linarith)
  have hn2 : (0:ℝ) ≤ (n:ℝ) ^ 2 := by positivity
  have hn4 : (0:ℝ) ≤ (n:ℝ) ^ 4 := by positivity
  have hA : |2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)| ≤
      (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) * Real.exp (9 * u / 2) := by
    rw [abs_le]
    have := Real.pi_pos
    have hb : 0 ≤ 3 * Real.pi * (n : ℝ) ^ 2 := by positivity
    have ha : 0 ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 := by positivity
    have m1 := mul_nonneg hb (sub_nonneg.mpr e1)
    have m2 := mul_nonneg ha (Real.exp_pos (9 * u / 2)).le
    have m3 := mul_nonneg hb (Real.exp_pos (5 * u / 2)).le
    have m4 := mul_nonneg hb (Real.exp_pos (9 * u / 2)).le
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hp := Real.pi_pos
  calc _ ≤ ((2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) * Real.exp (9 * u / 2)) *
        (Real.exp Real.pi * Real.exp (-Real.pi * n) * Real.exp (-(Real.pi * Real.exp (2 * u)))) := by
        apply mul_le_mul hA hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by
        simp only [hc, sub_eq_add_neg, Real.exp_add]
        ring

theorem norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    have := Complex.abs_im_le_norm w
    have := neg_abs_le w.im
    linarith
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    have := Complex.abs_im_le_norm w
    have := le_abs_self w.im
    linarith
  calc ‖(Complex.exp (w * I) + Complex.exp (-w * I)) / 2‖ = ‖Complex.exp (w * I) + Complex.exp (-w * I)‖ / 2 := by simp
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    have := Complex.abs_im_le_norm w
    have := le_abs_self w.im
    linarith
  have h2 : ‖Complex.exp (w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    have := Complex.abs_im_le_norm w
    have := neg_abs_le w.im
    linarith
  calc ‖(Complex.exp (-w * I) - Complex.exp (w * I)) * I / 2‖
      = ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ / 2 := by simp
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by gcongr; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

/-- the integrand of `H`. -/
noncomputable def Fi (p : ℝ × ℂ) (u : ℝ) : ℂ :=
  ((Real.exp (p.1 * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (p.2 * u)

theorem Phi_measurable : Measurable Phi := by
  unfold Phi
  exact Measurable.tsum (fun n => by fun_prop)

theorem Fi_meas (p : ℝ × ℂ) : AEStronglyMeasurable (Fi p) (volume.restrict (Set.Ioi (0:ℝ))) := by
  unfold Fi
  have := Phi_measurable
  exact (by fun_prop : Measurable fun u : ℝ => ((Real.exp (p.1 * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (p.2 * u)).aestronglyMeasurable

/-- the majorant. -/
theorem Fi_bound {C : ℝ} (hC : ∀ u : ℝ, 0 ≤ u → |Phi u| ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)))
    {T R : ℝ} {p : ℝ × ℂ} (hT : p.1 ≤ T) (hR : ‖p.2‖ ≤ R) {u : ℝ} (hu : 0 < u) :
    ‖Fi p u‖ ≤ C * Real.exp (T * u ^ 2 + (9 / 2 + R) * u - Real.pi * Real.exp (2 * u)) := by
  unfold Fi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (p.1 * u ^ 2) ≤ Real.exp (T * u ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT (sq_nonneg u))
  have h2 : ‖Complex.cos (p.2 * u)‖ ≤ Real.exp (R * u) := by
    refine (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_right hR hu.le
  have h3 := hC u hu.le
  have hC0 : 0 ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) := (abs_nonneg _).trans h3
  calc Real.exp (p.1 * u ^ 2) * |Phi u| * ‖Complex.cos (p.2 * u)‖
      ≤ Real.exp (T * u ^ 2) * (C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) * Real.exp (R * u) := by
        gcongr
    _ = _ := by
        rw [mul_comm (Real.exp (T * u ^ 2)), mul_assoc, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

theorem H_jointContinuous' : Continuous (fun p : ℝ × ℂ => ∫ u in Set.Ioi (0:ℝ), Fi p u) := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  rw [continuous_iff_continuousAt]
  intro p0
  refine continuousAt_of_dominated (bound := fun u => C * Real.exp ((|p0.1| + 1) * u ^ 2 +
      (9 / 2 + (‖p0.2‖ + 1)) * u - Real.pi * Real.exp (2 * u))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall Fi_meas
  · have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 p0, p.1 ≤ |p0.1| + 1 ∧ ‖p.2‖ ≤ ‖p0.2‖ + 1 := by
      have a1 : ∀ᶠ p : ℝ × ℂ in 𝓝 p0, |p.1 - p0.1| < 1 :=
        (continuous_fst.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const (by simp)
      have a2 : ∀ᶠ p : ℝ × ℂ in 𝓝 p0, ‖p.2 - p0.2‖ < 1 :=
        (continuous_snd.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by simp)
      filter_upwards [a1, a2] with p h1 h2
      refine ⟨?_, ?_⟩
      · have := abs_lt.mp h1; have := le_abs_self p0.1; linarith
      · have := norm_le_norm_add_norm_sub' p.2 p0.2; linarith
    filter_upwards [h1] with p hp
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun u hu => Fi_bound hC hp.1 hp.2 hu
  · exact (integrableOn_gauss_dexp _ _).const_mul C
  · refine Eventually.of_forall fun u => ?_
    unfold Fi
    exact (by fun_prop : Continuous fun p : ℝ × ℂ => ((Real.exp (p.1 * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (p.2 * u)).continuousAt

/-- the `z`-derivative of the integrand. -/
noncomputable def Fi' (t : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-(Complex.sin (z * u)) * u)

theorem Fi'_bound {C : ℝ} (hC : ∀ u : ℝ, 0 ≤ u → |Phi u| ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)))
    {t R : ℝ} {z : ℂ} (hR : ‖z‖ ≤ R) {u : ℝ} (hu : 0 < u) :
    ‖Fi' t z u‖ ≤ C * Real.exp (t * u ^ 2 + (9 / 2 + (R + 1)) * u - Real.pi * Real.exp (2 * u)) := by
  unfold Fi'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), norm_mul,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  have h2 : ‖Complex.sin (z * u)‖ ≤ Real.exp (R * u) := by
    refine (norm_sin_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_right hR hu.le
  have h4 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h3 := hC u hu.le
  have hC0 : 0 ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) := (abs_nonneg _).trans h3
  calc Real.exp (t * u ^ 2) * |Phi u| * (‖Complex.sin (z * u)‖ * u)
      ≤ Real.exp (t * u ^ 2) * (C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) *
          (Real.exp (R * u) * Real.exp u) := by
        gcongr
    _ = _ := by
        rw [mul_comm (Real.exp (t * u ^ 2)), mul_assoc, mul_assoc C, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add]
        congr 2; ring

theorem H_differentiable' (t : ℝ) : Differentiable ℂ (fun z : ℂ => ∫ u in Set.Ioi (0:ℝ), Fi (t, z) u) := by
  intro z0
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  have hint : ∀ z : ℂ, Integrable (Fi (t, z)) (volume.restrict (Set.Ioi (0:ℝ))) := by
    intro z
    refine Integrable.mono' ((integrableOn_gauss_dexp t (9 / 2 + ‖z‖)).const_mul C) (Fi_meas _) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun u hu => Fi_bound hC (le_refl t) (le_refl ‖z‖) hu
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Set.Ioi (0:ℝ))) (s := Metric.ball z0 1) (x₀ := z0)
    (F := fun z u => Fi (t, z) u) (F' := fun z u => Fi' t z u)
    (bound := fun u => C * Real.exp (t * u ^ 2 + (9 / 2 + ((‖z0‖ + 1) + 1)) * u - Real.pi * Real.exp (2 * u)))
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall fun z => Fi_meas _) (hint z0)
    (by
      unfold Fi'
      have := Phi_measurable
      exact (by fun_prop : Measurable fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-(Complex.sin (z0 * u)) * u)).aestronglyMeasurable)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu x hx => Fi'_bound hC ?_ hu
      have := Metric.mem_ball.mp hx
      rw [dist_eq_norm] at this
      have := norm_le_norm_add_norm_sub' x z0
      linarith [Metric.mem_ball.mp hx, dist_eq_norm x z0])
    ((integrableOn_gauss_dexp _ _).const_mul C)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu x _ => ?_
      unfold Fi Fi'
      have h1 : HasDerivAt (fun z : ℂ => z * (u : ℂ)) (u : ℂ) x := by
        simpa using (hasDerivAt_id x).mul_const (u : ℂ)
      have h2 := (Complex.hasDerivAt_cos (x * u)).comp x h1
      have h3 := h2.const_mul (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ))
      exact h3)
  exact key.2.differentiableAt

/-- **B1 (analytic, standard; PROVED).** `H t` is entire for every real `t`. -/
theorem H_differentiable (t : ℝ) : Differentiable ℂ (H t) := H_differentiable' t

/-- **B2 (analytic, standard; PROVED).** `(t, z) ↦ H t z` is jointly continuous. -/
theorem H_jointContinuous : Continuous (fun p : ℝ × ℂ => H p.1 p.2) := H_jointContinuous'

end Analytic

end DeBruijnNewman

end RH.Door3

namespace RH.Door3.HZero

open Complex Filter Topology MeasureTheory
open RH.Thesis.Xi (xi)

/-! ## 1. Evenness of `Φ`, from Mathlib's Jacobi theta transformation (thesis `PolyaKernelSchwartz`) -/

/-- A general summability fact: `(A n⁴ + B n²)·exp(-πδn²)` is summable for `A, B ≥ 0`, `δ > 0` —
via `n² ≥ n` and `Real.summable_pow_mul_exp_neg_nat_mul`. -/
private theorem summable_poly4_2_mul_exp_neg_sq {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 < δ) :
    Summable (fun n : ℕ => (A * (n : ℝ) ^ 4 + B * (n : ℝ) ^ 2) *
      Real.exp (-Real.pi * (n : ℝ) ^ 2 * δ)) := by
  have hπδ : 0 < Real.pi * δ := by positivity
  have h4 : Summable (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-(Real.pi * δ) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 4 hπδ
  have h2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-(Real.pi * δ) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 hπδ
  have hsum : Summable (fun n : ℕ =>
      A * ((n : ℝ) ^ 4 * Real.exp (-(Real.pi * δ) * n))
        + B * ((n : ℝ) ^ 2 * Real.exp (-(Real.pi * δ) * n))) :=
    (h4.mul_left A).add (h2.mul_left B)
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hstep : Real.exp (-Real.pi * (n : ℝ) ^ 2 * δ) ≤ Real.exp (-(Real.pi * δ) * n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hnn) hδ.le, Real.pi_pos]
  calc (A * (n : ℝ) ^ 4 + B * (n : ℝ) ^ 2) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * δ)
      ≤ (A * (n : ℝ) ^ 4 + B * (n : ℝ) ^ 2) * Real.exp (-(Real.pi * δ) * n) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = A * ((n : ℝ) ^ 4 * Real.exp (-(Real.pi * δ) * n))
          + B * ((n : ℝ) ^ 2 * Real.exp (-(Real.pi * δ) * n)) := by ring

/-! ## §2. Evenness — via the Jacobi theta transformation applied to `ψ`

`ψ(t) := ∑'_{n:ℕ} exp(-π(n+1)²t)` is a REAL function of a REAL variable `t > 0`; the
transformation law `ψ(1/t) = √t·ψ(t) + (√t-1)/2` is obtained from Mathlib's `jacobiTheta_S_smul`
at `τ = I·t` — no complex differentiation anywhere. Differentiating this real identity twice
(real chain/product rule) and substituting `t = e^{2u}` gives `Φ(-u) = Φ(u)`. -/

/-- `ψ(t) := Σ_{n≥1} exp(-πn²t)`, reindexed over `n:ℕ` as `n+1` (matches `jacobiTheta_eq_tsum_nat`'s
own indexing). -/
noncomputable def psi (t : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)

/-- **`jacobiTheta (I·t) = 1 + 2ψ(t)`** for `t > 0` — `jacobiTheta_eq_tsum_nat` specialized to
the imaginary axis. -/
theorem jacobiTheta_I_mul_eq (t : ℝ) (ht : 0 < t) :
    jacobiTheta (Complex.I * (t : ℂ)) = 1 + 2 * (psi t : ℂ) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact ht
  rw [jacobiTheta_eq_tsum_nat him]
  congr 1
  unfold psi
  rw [Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro n
  have hexp : (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * (t : ℂ))
      = ((-Real.pi * ((n : ℝ) + 1) ^ 2 * t : ℝ) : ℂ) := by
    have h : (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * (t : ℂ))
        = (Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * (t : ℂ) * (Complex.I * Complex.I) := by ring
    rw [h, Complex.I_mul_I]
    push_cast; ring
  rw [hexp, Complex.ofReal_exp]

/-- **The un-differentiated transformation law**: `ψ(1/t) = √t·ψ(t) + (√t-1)/2` for `t > 0` —
`jacobiTheta_S_smul` at `τ = I·t` (`UpperHalfPlane.modular_S_smul` gives `↑(S•τ) = -1/τ = I/t`),
combined with `jacobiTheta_I_mul_eq` at both `t` and `1/t`. -/
theorem psi_S_transform (t : ℝ) (ht : 0 < t) :
    psi (1 / t) = Real.sqrt t * psi t + (Real.sqrt t - 1) / 2 := by
  have htau_im : 0 < (Complex.I * (t : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact ht
  set τ : UpperHalfPlane := UpperHalfPlane.mk (Complex.I * (t : ℂ)) htau_im with hτdef
  have hτcoe : (τ : ℂ) = Complex.I * (t : ℂ) := UpperHalfPlane.coe_mk _ _
  have hStau : (↑(ModularGroup.S • τ) : ℂ) = Complex.I * ((1 / t : ℝ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, hτcoe]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    apply inv_eq_of_mul_eq_one_right
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  have hkey := jacobiTheta_S_smul τ
  rw [hStau, hτcoe] at hkey
  have hpow : (-Complex.I * (Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) = (Real.sqrt t : ℂ) := by
    have h1 : -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ) := by
      rw [show -Complex.I * (Complex.I * (t:ℂ)) = -(Complex.I * Complex.I) * (t:ℂ) from by ring,
        Complex.I_mul_I]
      ring
    rw [h1, Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
    norm_num
  rw [hpow] at hkey
  rw [jacobiTheta_I_mul_eq (1 / t) (by positivity), jacobiTheta_I_mul_eq t ht] at hkey
  have hcast : ((1 + 2 * psi (1 / t) : ℝ) : ℂ) = ((Real.sqrt t * (1 + 2 * psi t) : ℝ) : ℂ) := by
    push_cast
    linear_combination hkey
  have hreal := Complex.ofReal_injective hcast
  linarith [hreal]

/-! ### `ψ`'s own derivatives, by term-by-term differentiation -/

/-- `ψ`'s first derivative, as a series (matches `deriv psi` on `t > 0`, proved below). -/
noncomputable def psiD1 (t : ℝ) : ℝ :=
  ∑' n : ℕ, (-Real.pi * ((n : ℝ) + 1) ^ 2) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)

/-- `ψ`'s second derivative, as a series (matches `deriv psiD1` on `t > 0`, proved below). -/
noncomputable def psiD2 (t : ℝ) : ℝ :=
  ∑' n : ℕ, (Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)

private theorem hasDerivAt_psi_term (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * s))
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) t := by
  have h := ((hasDerivAt_id t).const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)).exp
  simpa [mul_comm] using h

private theorem hasDerivAt_psiD1_term (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (-Real.pi * ((n : ℝ) + 1) ^ 2) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * s))
      ((Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) t := by
  have h := (hasDerivAt_psi_term n t).const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)
  have heq : -Real.pi * ((n : ℝ) + 1) ^ 2 *
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t))
      = (Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) := by ring
  rwa [heq] at h

/-- A single-power analogue of `polyaMajorant`/`summable_poly4_2_mul_exp_neg_sq`:
`n^k·exp(-πcn²)` is summable for `c > 0`. -/
private theorem summable_pow_mul_exp_neg_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-Real.pi * (n : ℝ) ^ 2 * c)) := by
  have hπc : 0 < Real.pi * c := by positivity
  have hk : Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-(Real.pi * c) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul k hπc
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hk
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hstep : Real.exp (-Real.pi * (n : ℝ) ^ 2 * c) ≤ Real.exp (-(Real.pi * c) * n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hnn) hc.le, Real.pi_pos]
  exact mul_le_mul_of_nonneg_left hstep (by positivity)

/-- The `(n+1)`-shifted family, summable for `c > 0` (`summable_nat_add_iff` shifts the index). -/
private theorem summable_psi_deriv_family (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * c)) := by
  have h := summable_pow_mul_exp_neg_sq k hc
  have hshift := (summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ k *
    Real.exp (-Real.pi * (m : ℝ) ^ 2 * c)) 1).mpr h
  apply hshift.congr
  intro n
  push_cast
  ring_nf

/-- **`ψ` has derivative `psiD1 t`** at every `t > 0` — term-by-term differentiation via
`hasDerivAt_tsum_of_isPreconnected` on `Set.Ioo (t/2) (2t)`. -/
theorem hasDerivAt_psi (t : ℝ) (ht : 0 < t) : HasDerivAt psi (psiD1 t) t := by
  have hSc : IsPreconnected (Set.Ioo (t / 2) (2 * t)) := (convex_Ioo (t / 2) (2 * t)).isPreconnected
  have hmem : t ∈ Set.Ioo (t / 2) (2 * t) := by constructor <;> linarith
  have hu : Summable (fun n : ℕ =>
      Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2))) := by
    have h := (summable_psi_deriv_family 2 (by linarith : (0:ℝ) < t / 2)).mul_left Real.pi
    simpa [mul_assoc] using h
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (t / 2) (2 * t) →
      ‖(-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) : ℝ)‖
        ≤ Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2)) := by
    intro n y hy
    have h1 : -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) ≤ 0 := by
      have hexp := Real.exp_pos (-Real.pi * ((n : ℝ) + 1) ^ 2 * y)
      have hnn : (0:ℝ) ≤ Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) :=
        mul_nonneg (by positivity) hexp.le
      nlinarith [hnn]
    rw [Real.norm_eq_abs, abs_of_nonpos h1]
    have heq : -(-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y))
        = Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) := by ring
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ Real.pi * ((n : ℝ) + 1) ^ 2)
      (by linarith [hy.1] : (0:ℝ) ≤ y - t / 2)]
  have hg0 : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    simpa using summable_psi_deriv_family 0 ht
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo hSc
    (fun (n : ℕ) (y : ℝ) _ => hasDerivAt_psi_term n y) hg' hmem hg0 hmem

/-- **`ψ`'s derivative `psiD1` has derivative `psiD2 t`** at every `t > 0` — the same
term-by-term technique, one order up. -/
theorem hasDerivAt_psiD1 (t : ℝ) (ht : 0 < t) : HasDerivAt psiD1 (psiD2 t) t := by
  have hSc : IsPreconnected (Set.Ioo (t / 2) (2 * t)) := (convex_Ioo (t / 2) (2 * t)).isPreconnected
  have hmem : t ∈ Set.Ioo (t / 2) (2 * t) := by constructor <;> linarith
  have hu : Summable (fun n : ℕ =>
      (Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2))) := by
    have h : Summable (fun n : ℕ =>
        Real.pi ^ 2 * (((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2)))) :=
      (summable_psi_deriv_family 4 (by linarith : (0:ℝ) < t / 2)).mul_left (Real.pi ^ 2)
    apply h.congr
    intro n; ring
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (t / 2) (2 * t) →
      ‖((Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) : ℝ)‖
        ≤ (Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2)) := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ Real.pi * ((n : ℝ) + 1) ^ 2)
      (by linarith [hy.1] : (0:ℝ) ≤ y - t / 2)]
  have hg0 : Summable (fun n : ℕ => -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    have h := (summable_psi_deriv_family 2 ht).mul_left (-Real.pi)
    simpa [mul_assoc] using h
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo hSc
    (fun (n : ℕ) (y : ℝ) _ => hasDerivAt_psiD1_term n y) hg' hmem hg0 hmem

/-! ### The algebraic bridge: `Φ(u) = 3t^{5/4}ψ'(t) + 2t^{9/4}ψ''(t)`, `t = e^{2u}` -/

/-- Φ's series is summable at every `u : ℝ` (no `u ≥ 0` restriction needed — `exp(2u) > 0` always). -/
private theorem summable_phi_term (u : ℝ) :
    Summable (fun n : ℕ => (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2))
      * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))) := by
  have hmaj := summable_poly4_2_mul_exp_neg_sq (A := 2 * Real.pi ^ 2 * Real.exp (9 * u / 2))
    (B := 3 * Real.pi * Real.exp (5 * u / 2)) (by positivity) (by positivity) (Real.exp_pos (2 * u))
  apply hmaj.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs : |2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)|
      ≤ 2 * Real.pi ^ 2 * Real.exp (9 * u / 2) * (n : ℝ) ^ 4
        + 3 * Real.pi * Real.exp (5 * u / 2) * (n : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;>
      nlinarith [Real.exp_pos (9 * u / 2), Real.exp_pos (5 * u / 2), sq_nonneg (n : ℝ),
        mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi ^ 2)
          (Real.exp_pos (9 * u / 2)).le) (by positivity : (0:ℝ) ≤ (n:ℝ)^4),
        mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 3 * Real.pi)
          (Real.exp_pos (5 * u / 2)).le) (by positivity : (0:ℝ) ≤ (n:ℝ)^2)]
  calc |2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)| * Real.exp (-(Real.pi * (n:ℝ)^2*Real.exp (2*u)))
      ≤ (2 * Real.pi ^ 2 * Real.exp (9 * u / 2) * (n : ℝ) ^ 4
          + 3 * Real.pi * Real.exp (5 * u / 2) * (n : ℝ) ^ 2)
        * Real.exp (-(Real.pi * (n:ℝ)^2*Real.exp (2*u))) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ = (2 * Real.pi ^ 2 * Real.exp (9 * u / 2) * (n : ℝ) ^ 4
          + 3 * Real.pi * Real.exp (5 * u / 2) * (n : ℝ) ^ 2)
        * Real.exp (-Real.pi * (n:ℝ)^2*Real.exp (2*u)) := by ring_nf

/-- **The algebraic bridge**: `Φ(u) = 3·t^{5/4}·ψ'(t) + 2·t^{9/4}·ψ''(t)` where `t = e^{2u}` — a
reindexing (`Summable.tsum_eq_zero_add`, Φ's `n=0` term is `0`) plus a termwise match against
`psiD1`/`psiD2`'s own series (`Real.exp_mul` for `t^{5/4} = e^{5u/2}`, `t^{9/4} = e^{9u/2}`). -/
theorem phi_eq_psiD (u : ℝ) :
    Phi u = 3 * Real.exp (2 * u) ^ (5 / 4 : ℝ) * psiD1 (Real.exp (2 * u))
          + 2 * Real.exp (2 * u) ^ (9 / 4 : ℝ) * psiD2 (Real.exp (2 * u)) := by
  set t := Real.exp (2 * u) with htdef
  have ht : 0 < t := Real.exp_pos _
  have hshift : Phi u = ∑' n : ℕ,
      (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u / 2))
        * Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    unfold Phi
    rw [(summable_phi_term u).tsum_eq_zero_add]
    rw [htdef]
    norm_num
  have e94 : t ^ (9 / 4 : ℝ) = Real.exp (9 * u / 2) := by
    rw [htdef, ← Real.exp_mul]; congr 1; ring
  have e54 : t ^ (5 / 4 : ℝ) = Real.exp (5 * u / 2) := by
    rw [htdef, ← Real.exp_mul]; congr 1; ring
  have hsummable1 : Summable (fun n : ℕ =>
      -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    have h := (summable_psi_deriv_family 2 ht).mul_left (-Real.pi)
    simpa [mul_assoc] using h
  have hsummable2 : Summable (fun n : ℕ =>
      (Real.pi * ((n : ℝ) + 1) ^ 2) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    have h := (summable_psi_deriv_family 4 ht).mul_left (Real.pi ^ 2)
    apply h.congr; intro n; ring
  rw [hshift]
  unfold psiD1 psiD2
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hsummable1.mul_left (3 * t ^ (5 / 4 : ℝ)))
      (hsummable2.mul_left (2 * t ^ (9 / 4 : ℝ)))]
  apply tsum_congr
  intro n
  rw [← e94, ← e54]
  ring_nf

/-! ### Differentiating the transformation law once: `ψ(1/t)`'s derivative both ways -/

/-- The chain-rule value of `d/dt[ψ(1/t)]`. -/
noncomputable def psiInv1 (t : ℝ) : ℝ := psiD1 (1 / t) * (-(t ^ 2)⁻¹)

/-- The product-rule value of `d/dt[√t·ψ(t) + (√t-1)/2]`. -/
noncomputable def psiRHS1 (t : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt t)) * psi t + Real.sqrt t * psiD1 t + (1 / (2 * Real.sqrt t)) / 2

theorem hasDerivAt_psi_inv (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => psi (1 / s)) (psiInv1 t) t := by
  have hinv0 := (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht.ne'
  have hinv : HasDerivAt (fun s : ℝ => 1 / s) (-1 / t ^ 2) t := by
    have heq1 : ((fun _ : ℝ => (1:ℝ)) / id) = (fun s : ℝ => 1 / s) := by
      funext s; simp [Pi.div_apply]
    rw [heq1] at hinv0
    simp only [id_eq] at hinv0
    have heq2 : (0 * t - 1 * 1 : ℝ) / t ^ 2 = -1 / t ^ 2 := by ring
    rwa [heq2] at hinv0
  have hcomp := (hasDerivAt_psi (1 / t) (by positivity)).comp t hinv
  have hval : psiInv1 t = psiD1 (1 / t) * (-1 / t ^ 2) := by
    simp only [psiInv1]; ring
  rw [hval]
  exact hcomp

theorem hasDerivAt_psiRHS (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.sqrt s * psi s + (Real.sqrt s - 1) / 2) (psiRHS1 t) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.sqrt s * psi s)
      ((1 / (2 * Real.sqrt t)) * psi t + Real.sqrt t * psiD1 t) t :=
    (Real.hasDerivAt_sqrt ht.ne').mul (hasDerivAt_psi t ht)
  have h2 : HasDerivAt (fun s : ℝ => (Real.sqrt s - 1) / 2) ((1 / (2 * Real.sqrt t)) / 2) t :=
    ((Real.hasDerivAt_sqrt ht.ne').sub_const 1).div_const 2
  exact h1.add h2

/-- **EQ1**: `ψ(1/t)`'s two derivative computations agree — the differentiated transformation
law, first order. -/
theorem psiInv1_eq (t : ℝ) (ht : 0 < t) : psiInv1 t = psiRHS1 t := by
  have heq : (fun s : ℝ => psi (1 / s)) =ᶠ[nhds t]
      (fun s => Real.sqrt s * psi s + (Real.sqrt s - 1) / 2) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) (fun s hs => psi_S_transform s hs)
  have h1 := hasDerivAt_psi_inv t ht
  have h2 := (hasDerivAt_psiRHS t ht).congr_of_eventuallyEq heq
  exact h1.unique h2

/-! ### Differentiating a second time -/

private theorem hasDerivAt_one_div (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / s) (-1 / t ^ 2) t := by
  have hinv0 := (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht
  have heq1 : ((fun _ : ℝ => (1:ℝ)) / id) = (fun s : ℝ => 1 / s) := by
    funext s; simp [Pi.div_apply]
  rw [heq1] at hinv0
  simp only [id_eq] at hinv0
  have heq2 : (0 * t - 1 * 1 : ℝ) / t ^ 2 = -1 / t ^ 2 := by ring
  rwa [heq2] at hinv0

/-- The chain-rule value of `d/dt[psiInv1 t]` (`d²/dt²[ψ(1/t)]`). -/
theorem hasDerivAt_psiInv1 (t : ℝ) (ht : 0 < t) :
    HasDerivAt psiInv1
      (psiD2 (1 / t) * (-1 / t ^ 2) * (-(t ^ 2)⁻¹) + psiD1 (1 / t) * (2 * t / (t ^ 2) ^ 2)) t := by
  have hA : HasDerivAt (fun s : ℝ => psiD1 (1 / s)) (psiD2 (1 / t) * (-1 / t ^ 2)) t :=
    (hasDerivAt_psiD1 (1 / t) (by positivity)).comp t (hasDerivAt_one_div t ht.ne')
  have hB : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) (2 * t / (t ^ 2) ^ 2) t := by
    have hss : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (1 * t + t * 1) t := by
      have hfun : (fun s : ℝ => s * s) = (fun s : ℝ => s ^ 2) := by funext s; ring
      rwa [hfun] at hss
    have h1 := hsq.inv (by positivity : (t:ℝ) ^ 2 ≠ 0)
    have h2 := h1.neg
    have hfun2 : (-(fun s : ℝ => s ^ 2)⁻¹) = (fun s : ℝ => -(s ^ 2)⁻¹) := by funext s; rfl
    rw [hfun2] at h2
    have hval : -(-(1 * t + t * 1) / (t ^ 2) ^ 2) = 2 * t / (t ^ 2) ^ 2 := by ring
    rwa [hval] at h2
  have hmul := hA.mul hB
  have hfun : (fun s : ℝ => psiD1 (1 / s)) * (fun s : ℝ => -(s ^ 2)⁻¹) = psiInv1 := by
    funext s; simp [psiInv1]
  rwa [hfun] at hmul

/-- The product/chain-rule value of `d/dt[psiRHS1 t]` (`d/dt[(1/(2√t))ψ(t) + √t·ψ'(t) +
(1/(2√t))/2]`). -/
theorem hasDerivAt_psiRHS1 (t : ℝ) (ht : 0 < t) :
    HasDerivAt psiRHS1
      ((-(1 / (4 * t * Real.sqrt t)) * psi t + (1 / (2 * Real.sqrt t)) * psiD1 t)
        + ((1 / (2 * Real.sqrt t)) * psiD1 t + Real.sqrt t * psiD2 t)
        + (-(1 / (4 * t * Real.sqrt t))) / 2) t := by
  have hden : HasDerivAt (fun s : ℝ => 2 * Real.sqrt s) (2 * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul 2
  have hp0 := (hasDerivAt_const t (1:ℝ)).div hden (by positivity : (2:ℝ) * Real.sqrt t ≠ 0)
  have hp : HasDerivAt (fun s : ℝ => 1 / (2 * Real.sqrt s)) (-(1 / (4 * t * Real.sqrt t))) t := by
    have hfun1 : ((fun _ : ℝ => (1:ℝ)) / (fun s : ℝ => 2 * Real.sqrt s))
        = (fun s : ℝ => 1 / (2 * Real.sqrt s)) := by funext s; simp [Pi.div_apply]
    rw [hfun1] at hp0
    have hsqrt_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    have hval : (0 * (2 * Real.sqrt t) - 1 * (2 * (1 / (2 * Real.sqrt t)))) / (2 * Real.sqrt t) ^ 2
        = -(1 / (4 * t * Real.sqrt t)) := by
      have hsne : Real.sqrt t ≠ 0 := by positivity
      field_simp
      nlinarith [hsqrt_sq]
    rwa [hval] at hp0
  have h1 : HasDerivAt (fun s : ℝ => (1 / (2 * Real.sqrt s)) * psi s)
      (-(1 / (4 * t * Real.sqrt t)) * psi t + (1 / (2 * Real.sqrt t)) * psiD1 t) t :=
    hp.mul (hasDerivAt_psi t ht)
  have h2 : HasDerivAt (fun s : ℝ => Real.sqrt s * psiD1 s)
      ((1 / (2 * Real.sqrt t)) * psiD1 t + Real.sqrt t * psiD2 t) t :=
    (Real.hasDerivAt_sqrt ht.ne').mul (hasDerivAt_psiD1 t ht)
  have h3 : HasDerivAt (fun s : ℝ => (1 / (2 * Real.sqrt s)) / 2)
      ((-(1 / (4 * t * Real.sqrt t))) / 2) t := hp.div_const 2
  have hsum := (h1.add h2).add h3
  have hfun2 : ((fun s : ℝ => (1 / (2 * Real.sqrt s)) * psi s) + (fun s : ℝ => Real.sqrt s * psiD1 s))
        + (fun s : ℝ => (1 / (2 * Real.sqrt s)) / 2) = psiRHS1 := by
    funext s; simp [psiRHS1]
  rwa [hfun2] at hsum

/-- **EQ2**: `d²/dt²[ψ(1/t)]`'s two computations agree — the differentiated transformation law,
second order. -/
theorem psiInv1_deriv_eq (t : ℝ) (ht : 0 < t) :
    psiD2 (1 / t) * (-1 / t ^ 2) * (-(t ^ 2)⁻¹) + psiD1 (1 / t) * (2 * t / (t ^ 2) ^ 2)
      = (-(1 / (4 * t * Real.sqrt t)) * psi t + (1 / (2 * Real.sqrt t)) * psiD1 t)
        + ((1 / (2 * Real.sqrt t)) * psiD1 t + Real.sqrt t * psiD2 t)
        + (-(1 / (4 * t * Real.sqrt t))) / 2 := by
  have heq : psiInv1 =ᶠ[nhds t] psiRHS1 :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) (fun s hs => psiInv1_eq s hs)
  have h1 := hasDerivAt_psiInv1 t ht
  have h2 := (hasDerivAt_psiRHS1 t ht).congr_of_eventuallyEq heq
  exact h1.unique h2

/-! ### The final assembly: `Φ(-u) = Φ(u)` -/

/-- `w^4 = w^(4·q)`-shaped rpow bridge, `w > 0`: converts an rpow at a positive-integer-power
base back to an integer power of `w`. -/
private theorem rpow_pow4 (w : ℝ) (hw : 0 < w) (q : ℝ) :
    ((w : ℝ) ^ (4 : ℕ)) ^ q = w ^ (4 * q) := by
  rw [← Real.rpow_natCast w 4, ← Real.rpow_mul hw.le]
  congr 1

/-- **Item 2**: Φ is even, `Φ(-u) = Φ(u)` — the Jacobi theta transformation, differentiated
twice (`psiInv1_eq`, `psiInv1_deriv_eq`) and combined with the algebraic bridge
(`phi_eq_psiD`). -/
theorem polya_even (u : ℝ) : Phi (-u) = Phi u := by
  have ht : (0:ℝ) < Real.exp (2 * u) := Real.exp_pos _
  set t := Real.exp (2 * u) with htdef
  set w := Real.exp (u / 2) with hwdef
  have hw : 0 < w := Real.exp_pos _
  have hw4 : w ^ (4:ℕ) = t := by
    rw [hwdef, htdef, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ht_neg : Real.exp (2 * (-u)) = t⁻¹ := by
    rw [htdef, ← Real.exp_neg]
    congr 1
    ring
  -- Powers of `t` as powers of `w`
  have ht54 : t ^ (5/4 : ℝ) = w ^ (5:ℕ) := by
    rw [← hw4, rpow_pow4 w hw (5/4)]
    norm_num
  have ht94 : t ^ (9/4 : ℝ) = w ^ (9:ℕ) := by
    rw [← hw4, rpow_pow4 w hw (9/4)]
    norm_num
  have htinv54 : (t⁻¹) ^ (5/4 : ℝ) = (w ^ (5:ℕ))⁻¹ := by
    rw [Real.inv_rpow ht.le, ht54]
  have htinv94 : (t⁻¹) ^ (9/4 : ℝ) = (w ^ (9:ℕ))⁻¹ := by
    rw [Real.inv_rpow ht.le, ht94]
  have hsqrtt : Real.sqrt t = w ^ (2:ℕ) := by
    rw [Real.sqrt_eq_rpow, ← hw4, rpow_pow4 w hw (1/2)]
    norm_num
  have ht2 : t ^ 2 = w ^ (8:ℕ) := by rw [← hw4]; ring
  -- Assemble Φ(-u), Φ(u)
  have hPhi_neg := phi_eq_psiD (-u)
  rw [ht_neg] at hPhi_neg
  have hPhi_pos := phi_eq_psiD u
  rw [← htdef] at hPhi_pos
  rw [hPhi_neg, hPhi_pos, htinv54, htinv94, ht54, ht94]
  -- EQ1, EQ2 at `t`, normalized `1/t = t⁻¹`, `√t = w²`, `t² = w⁸`
  have hE1 := psiInv1_eq t ht
  have hE2 := psiInv1_deriv_eq t ht
  simp only [one_div, psiInv1, psiRHS1] at hE1
  simp only [one_div] at hE2
  rw [hsqrtt, ht2] at hE1 hE2
  rw [← hw4] at hE1 hE2 ⊢
  have hwne : (w:ℝ) ≠ 0 := hw.ne'
  field_simp at hE1 hE2 ⊢
  linear_combination (w ^ 4 / 4) * hE1 + (1/4 : ℝ) * hE2

/-! ## 2. The Mellin side (thesis `PolyaTransform`) -/

/-- The window's Mellin root (verbatim from the thesis `ExplicitFormulaWindows`). -/
noncomputable def mellinWindow (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))

private theorem polyaT_exp2_image : (fun w : ℝ => Real.exp (2 * w)) '' Set.univ = Set.Ioi (0 : ℝ) := by
  ext t
  simp only [Set.image_univ, Set.mem_range, Set.mem_Ioi]
  constructor
  · rintro ⟨w, rfl⟩; positivity
  · intro ht
    exact ⟨Real.log t / 2, by
      show Real.exp (2 * (Real.log t / 2)) = t
      rw [show (2 : ℝ) * (Real.log t / 2) = Real.log t from by ring, Real.exp_log ht]⟩

private theorem polyaT_exp2_injOn : Set.InjOn (fun w : ℝ => Real.exp (2 * w)) Set.univ := by
  intro w1 _ w2 _ h
  simp only at h
  have h2 : (2 : ℝ) * w1 = 2 * w2 := Real.exp_injective h
  linarith

private theorem polyaT_hderiv : ∀ w ∈ (Set.univ : Set ℝ),
    HasDerivWithinAt (fun w : ℝ => Real.exp (2 * w)) (Real.exp (2 * w) * 2) Set.univ w :=
  fun w _ => ((hasDerivAt_const_mul (2 : ℝ) (x := w)).exp).hasDerivWithinAt

/-! ## §3. The unconditional substitution identity `mellinWindow Φ ρ = (1/2)·mellin PhiLog s(ρ)`

Standing on `MeasureTheory.integral_image_eq_integral_abs_deriv_smul` again (the SAME
`w ↦ exp(2w)` substitution §2 uses), applied ONCE to the whole `Phi`, not per Gamma-integral
term — this identity does not depend on Φ's internal series structure at all, and is
UNCONDITIONAL (holds for every `ρ : ℂ`, no `Re ρ > 1` hypothesis). -/

/-- A general cpow-of-positive-real-base identity: `(x:ℂ)^z = exp(z·log x)` for `x > 0`,
`z : ℂ` — the complex-exponent generalization of `Real.rpow_def_of_pos`. -/
private theorem polyaT_cpow_real_pos (x : ℝ) (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp (z * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

/-- Φ recast as a function of the Mellin variable `t = e^{2w}` — Mathlib's ONE-SIDED `mellin`
sees Φ through this. -/
noncomputable def PhiLog (t : ℝ) : ℂ := (Phi (Real.log t / 2) : ℂ)

/-- **The substitution identity**, unconditional (for EVERY `ρ : ℂ`): `mellinWindow Φ ρ =
(1/2)·mellin PhiLog ((ρ-1/2)/2)`. -/
theorem mellinWindow_eq_mellin (ρ : ℂ) :
    mellinWindow Phi ρ = (1 / 2 : ℂ) * mellin PhiLog ((ρ - 1 / 2) / 2) := by
  set s : ℂ := (ρ - 1 / 2) / 2 with hsdef
  set g : ℝ → ℂ := fun t => (1 / 2 : ℂ) * (t : ℂ) ^ (s - 1) * PhiLog t with hgdef
  have hkey := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ polyaT_hderiv polyaT_exp2_injOn g
  rw [polyaT_exp2_image] at hkey
  have hLHS : (∫ t : ℝ in Set.Ioi 0, g t) = (1 / 2 : ℂ) * mellin PhiLog s := by
    unfold mellin
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext t
    rw [hgdef]
    simp only [smul_eq_mul]
    ring
  have hRHS : (∫ w : ℝ in Set.univ, |Real.exp (2 * w) * 2| • g (Real.exp (2 * w)))
      = mellinWindow Phi ρ := by
    rw [MeasureTheory.setIntegral_univ]
    unfold mellinWindow
    congr 1
    funext w
    have hlog : Real.log (Real.exp (2 * w)) / 2 = w := by rw [Real.log_exp]; ring
    have hphilog : PhiLog (Real.exp (2 * w)) = (Phi w : ℂ) := by
      unfold PhiLog; rw [hlog]
    have hcpow : (Real.exp (2 * w) : ℂ) ^ (s - 1) = Complex.exp ((s - 1) * (2 * w : ℂ)) := by
      rw [polyaT_cpow_real_pos _ (Real.exp_pos _), Real.log_exp]
      congr 1
      push_cast
      ring
    have hexpcast : (Real.exp (2 * w) : ℂ) = Complex.exp (2 * (w:ℂ)) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hcombine : Complex.exp (2 * (w:ℂ)) * Complex.exp ((s - 1) * (2 * w : ℂ))
        = Complex.exp ((ρ - 1 / 2) * (w:ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hsdef]
      ring
    rw [hgdef]
    dsimp only
    rw [Complex.real_smul, abs_of_pos (by positivity : (0:ℝ) < Real.exp (2 * w) * 2),
      hphilog, hcpow]
    calc ((Real.exp (2 * w) * 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * Complex.exp ((s - 1) * (2 * w : ℂ)) * (Phi w : ℂ))
        = (((Real.exp (2 * w) : ℝ) : ℂ) * 2 * (1 / 2 : ℂ)) *
            Complex.exp ((s - 1) * (2 * w : ℂ)) * (Phi w : ℂ) := by push_cast; ring
      _ = (Real.exp (2 * w) : ℂ) * Complex.exp ((s - 1) * (2 * w : ℂ)) * (Phi w : ℂ) := by ring
      _ = Complex.exp (2 * (w:ℂ)) * Complex.exp ((s - 1) * (2 * w : ℂ)) * (Phi w : ℂ) := by
          rw [hexpcast]
      _ = Complex.exp ((ρ - 1 / 2) * (w:ℂ)) * (Phi w : ℂ) := by rw [hcombine]
      _ = (Phi w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w:ℂ)) := by ring
  rw [hLHS, hRHS] at hkey
  exact hkey.symm

/-! ## §4. The Dirichlet-series value of `mellin PhiLog s`, `Re ρ > 1`

Standing on `Mathlib.NumberTheory.LSeries.MellinEqDirichlet.hasSum_mellin_pi_mul` — Mathlib's
own "Mellin transform of a power series in `exp(-πqt)` is a Dirichlet series" engine — applied
separately to the two pure theta-type pieces `polyaA`, `polyaB` that `PhiLog` decomposes into
(the `t^{9/4}`, `t^{5/4}` prefactors are absorbed via `mellin_cpow_smul`, unconditional). -/

private theorem polyaT_summable_pow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) := by
  have hπt : 0 < Real.pi * t := by positivity
  have hk : Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-(Real.pi * t) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul k hπt
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hk
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hstep : Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) ≤ Real.exp (-(Real.pi * t) * n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hnn) ht.le, Real.pi_pos]
  exact mul_le_mul_of_nonneg_left hstep (by positivity)

/-- `A(t) := Σ_{n≥0} n⁴·e^{-πn²t}` — the `n⁴`-weighted theta series (`n=0` term is `0`). -/
noncomputable def polyaA (t : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ 4 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)

/-- `B(t) := Σ_{n≥0} n²·e^{-πn²t}` — the `n²`-weighted theta series (`n=0` term is `0`). -/
noncomputable def polyaB (t : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)

private theorem hasSum_polyaA {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (n : ℂ) ^ 4 * ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) : ℝ) : ℂ))
      ((polyaA t : ℝ) : ℂ) := by
  have hreal : HasSum (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) (polyaA t) :=
    (polyaT_summable_pow 4 ht).hasSum
  have hmap := hreal.mapL Complex.ofRealCLM
  simp only [Complex.ofRealCLM_apply] at hmap
  convert hmap using 2 with n
  push_cast
  ring

private theorem hasSum_polyaB {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (n : ℂ) ^ 2 * ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) : ℝ) : ℂ))
      ((polyaB t : ℝ) : ℂ) := by
  have hreal : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) (polyaB t) :=
    (polyaT_summable_pow 2 ht).hasSum
  have hmap := hreal.mapL Complex.ofRealCLM
  simp only [Complex.ofRealCLM_apply] at hmap
  convert hmap using 2 with n
  push_cast
  ring

/-- The termwise match between the Gamma-integral series and the Dirichlet series `n^{-ρ}`:
`(n:ℂ)^k / ((n:ℝ)^2 : ℝ)^((ρ+k)/2) = 1/(n:ℂ)^ρ` (the `r_i^2` in the theta exponent is ALWAYS
the square; only the front weight `k` varies between `A`, `B`, so only the Mellin SHIFT
`(ρ+k)/2` varies). -/
private theorem polyaT_zeta_term_eq (n : ℕ) (hn : 0 < n) (k : ℕ) (ρ : ℂ) :
    (n : ℂ) ^ k / (((n : ℝ) ^ 2 : ℝ) : ℂ) ^ ((ρ + k) / 2) = 1 / (n : ℂ) ^ ρ := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnsqR : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [polyaT_cpow_real_pos _ hnsqR ((ρ + k) / 2), Real.log_pow]
  have hnk : (n : ℂ) ^ k = Complex.exp ((k:ℂ) * (Real.log (n:ℝ) : ℂ)) := by
    rw [show ((k:ℂ)) = ((k:ℕ):ℂ) from rfl, ← Complex.cpow_natCast (n:ℂ) k,
      show ((n:ℂ)) = ((n:ℝ):ℂ) from by push_cast; ring, polyaT_cpow_real_pos _ hnR (k:ℂ)]
  have hnrho : (n : ℂ) ^ ρ = Complex.exp (ρ * (Real.log (n:ℝ) : ℂ)) :=
    polyaT_cpow_real_pos _ hnR ρ
  rw [hnk, hnrho, eq_div_iff (Complex.exp_ne_zero _), div_mul_eq_mul_div, ← Complex.exp_add,
    ← Complex.exp_sub, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- **`A`'s Mellin transform**: `mellin (A:ℝ→ℂ) ((ρ+4)/2) = π^{-(ρ+4)/2}·Γ((ρ+4)/2)·ζ(ρ)`, for
`1 < ρ.re`. -/
theorem mellin_polyaA_eq (ρ : ℂ) (hρ : 1 < ρ.re) :
    mellin (fun t => (polyaA t : ℂ)) ((ρ + 4) / 2)
      = (Real.pi : ℂ) ^ (-((ρ + 4) / 2)) * Complex.Gamma ((ρ + 4) / 2) * riemannZeta ρ := by
  have hs : (0 : ℝ) < ((ρ + 4) / 2).re := by
    have h : ((ρ + 4) / 2).re = (ρ.re + 4) / 2 := by simp
    rw [h]; linarith
  have hq : ∀ n : ℕ, (n : ℂ) ^ 4 = 0 ∨ 0 < (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · left; simp
    · right; positivity
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => (n : ℂ) ^ 4 * ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) : ℝ) : ℂ))
        ((polyaA t : ℝ) : ℂ) := fun t ht => hasSum_polyaA ht
  have h_sum : Summable (fun n : ℕ => ‖(n : ℂ) ^ 4‖ / ((n : ℝ) ^ 2) ^ ((ρ + 4) / 2).re) := by
    have heq : ((ρ + 4) / 2).re = (ρ.re + 4) / 2 := by simp
    rw [heq]
    have hexp : ∀ n : ℕ, ‖(n : ℂ) ^ 4‖ / ((n : ℝ) ^ 2) ^ ((ρ.re + 4) / 2) = (n : ℝ) ^ (-ρ.re) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
        rw [Real.zero_rpow (by linarith : -ρ.re ≠ 0)]
      · have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have h1 : ‖(n:ℂ)^4‖ = (n:ℝ)^4 := by rw [norm_pow, Complex.norm_natCast]
        rw [h1, ← Real.rpow_natCast (n:ℝ) 2, ← Real.rpow_mul hnpos.le, ← Real.rpow_natCast (n:ℝ) 4,
          ← Real.rpow_sub hnpos]
        congr 1
        ring
    simp_rw [hexp]
    apply Real.summable_nat_rpow.mpr
    linarith
  have hmain := hasSum_mellin_pi_mul hq hs hF h_sum
  rw [← hmain.tsum_eq, zeta_eq_tsum_one_div_nat_cpow hρ, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρ; norm_num at hρ
    simp [Complex.zero_cpow hρ0]
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hkey := polyaT_zeta_term_eq n hn' 4 ρ
    simp only [Nat.cast_ofNat] at hkey
    rw [mul_div_assoc, hkey]

/-- **`B`'s Mellin transform**: `mellin (B:ℝ→ℂ) ((ρ+2)/2) = π^{-(ρ+2)/2}·Γ((ρ+2)/2)·ζ(ρ)`, for
`1 < ρ.re`. -/
theorem mellin_polyaB_eq (ρ : ℂ) (hρ : 1 < ρ.re) :
    mellin (fun t => (polyaB t : ℂ)) ((ρ + 2) / 2)
      = (Real.pi : ℂ) ^ (-((ρ + 2) / 2)) * Complex.Gamma ((ρ + 2) / 2) * riemannZeta ρ := by
  have hs : (0 : ℝ) < ((ρ + 2) / 2).re := by
    have h : ((ρ + 2) / 2).re = (ρ.re + 2) / 2 := by simp
    rw [h]; linarith
  have hq : ∀ n : ℕ, (n : ℂ) ^ 2 = 0 ∨ 0 < (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · left; simp
    · right; positivity
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => (n : ℂ) ^ 2 * ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) : ℝ) : ℂ))
        ((polyaB t : ℝ) : ℂ) := fun t ht => hasSum_polyaB ht
  have h_sum : Summable (fun n : ℕ => ‖(n : ℂ) ^ 2‖ / ((n : ℝ) ^ 2) ^ ((ρ + 2) / 2).re) := by
    have heq : ((ρ + 2) / 2).re = (ρ.re + 2) / 2 := by simp
    rw [heq]
    have hexp : ∀ n : ℕ, ‖(n : ℂ) ^ 2‖ / ((n : ℝ) ^ 2) ^ ((ρ.re + 2) / 2) = (n : ℝ) ^ (-ρ.re) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
        rw [Real.zero_rpow (by linarith : -ρ.re ≠ 0)]
      · have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have h1 : ‖(n:ℂ)^2‖ = (n:ℝ)^(2:ℝ) := by
          rw [norm_pow, Complex.norm_natCast, ← Real.rpow_natCast (n:ℝ) 2]
          norm_num
        have h2 : ((n:ℝ)^2 : ℝ) = (n:ℝ)^(2:ℝ) := by
          rw [← Real.rpow_natCast (n:ℝ) 2]; norm_num
        rw [h1, h2, ← Real.rpow_mul hnpos.le, ← Real.rpow_sub hnpos]
        congr 1
        ring
    simp_rw [hexp]
    apply Real.summable_nat_rpow.mpr
    linarith
  have hmain := hasSum_mellin_pi_mul hq hs hF h_sum
  rw [← hmain.tsum_eq, zeta_eq_tsum_one_div_nat_cpow hρ, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρ; norm_num at hρ
    simp [Complex.zero_cpow hρ0]
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hkey := polyaT_zeta_term_eq n hn' 2 ρ
    simp only [Nat.cast_ofNat] at hkey
    rw [mul_div_assoc, hkey]

/-! ## §5. `PhiLog`'s decomposition into `polyaA`, `polyaB`, and the closed form for `Re ρ > 1` -/

/-- **`PhiLog`'s decomposition**, for `t > 0`: `PhiLog t = 2π²t^{9/4}A(t) - 3πt^{5/4}B(t)` —
Φ's own series (§1) rewritten at `w = log t / 2` and regrouped by weight (`n⁴` vs `n²`). -/
theorem phiLog_eq_combination {t : ℝ} (ht : 0 < t) :
    PhiLog t = 2 * (Real.pi:ℂ)^2 * (t:ℂ) ^ (9/4:ℂ) * (polyaA t : ℂ)
      - 3 * (Real.pi:ℂ) * (t:ℂ) ^ (5/4:ℂ) * (polyaB t : ℂ) := by
  unfold PhiLog
  set w : ℝ := Real.log t / 2 with hwdef
  have he2w : Real.exp (2 * w) = t := by
    rw [hwdef, show 2 * (Real.log t / 2) = Real.log t from by ring, Real.exp_log ht]
  have he9w2 : Real.exp (9 * w / 2) = t ^ (9/4 : ℝ) := by
    rw [Real.rpow_def_of_pos ht, hwdef]; congr 1; ring
  have he5w2 : Real.exp (5 * w / 2) = t ^ (5/4 : ℝ) := by
    rw [Real.rpow_def_of_pos ht, hwdef]; congr 1; ring
  have hPhi_eq : Phi w = ∑' n : ℕ,
      (2 * Real.pi^2 * (n:ℝ)^4 * t^(9/4:ℝ) - 3 * Real.pi * (n:ℝ)^2 * t^(5/4:ℝ))
        * Real.exp (-(Real.pi * (n:ℝ)^2 * t)) := by
    unfold Phi
    rw [he9w2, he5w2, he2w]
  have hsplit : (∑' n : ℕ,
      (2 * Real.pi^2 * (n:ℝ)^4 * t^(9/4:ℝ) - 3 * Real.pi * (n:ℝ)^2 * t^(5/4:ℝ))
        * Real.exp (-(Real.pi * (n:ℝ)^2 * t)))
      = 2 * Real.pi^2 * t^(9/4:ℝ) * polyaA t - 3 * Real.pi * t^(5/4:ℝ) * polyaB t := by
    have hexpeq : ∀ n : ℕ, Real.exp (-(Real.pi * (n:ℝ)^2 * t)) = Real.exp (-Real.pi * (n:ℝ)^2 * t) :=
      fun n => by congr 1; ring
    simp only [hexpeq]
    unfold polyaA polyaB
    have hsA : Summable (fun n : ℕ => 2 * Real.pi^2 * t^(9/4:ℝ) * ((n:ℝ)^4 * Real.exp (-Real.pi * (n:ℝ)^2 * t))) :=
      (polyaT_summable_pow 4 ht).mul_left _
    have hsB : Summable (fun n : ℕ => 3 * Real.pi * t^(5/4:ℝ) * ((n:ℝ)^2 * Real.exp (-Real.pi * (n:ℝ)^2 * t))) :=
      (polyaT_summable_pow 2 ht).mul_left _
    rw [← tsum_mul_left, ← tsum_mul_left, ← hsA.tsum_sub hsB]
    apply tsum_congr
    intro n
    ring
  rw [hPhi_eq, hsplit]
  have hcast9 : ((t^(9/4:ℝ) : ℝ) : ℂ) = (t:ℂ) ^ (9/4:ℂ) := by
    rw [Complex.ofReal_cpow ht.le]; norm_num
  have hcast5 : ((t^(5/4:ℝ) : ℝ) : ℂ) = (t:ℂ) ^ (5/4:ℂ) := by
    rw [Complex.ofReal_cpow ht.le]; norm_num
  push_cast [hcast9, hcast5]
  ring

/-! ## §6. `mellinWindow Phi ρ = (1/2)·xi ρ` for `Re ρ > 1` (Steps 1–4 of the mandate) -/

/-- Integrability-from-nonzero-value: if a Mellin transform's VALUE is known and nonzero, the
transform is convergent — `MeasureTheory.integral_undef`'s contrapositive, no separate
majorant argument needed. -/
private theorem polyaT_mellinConvergent_of_ne_zero {f : ℝ → ℂ} {s : ℂ} (hval : mellin f s ≠ 0) :
    MellinConvergent f s := by
  by_contra h
  exact hval (MeasureTheory.integral_undef h)

private theorem polyaT_Gamma_ne_zero {w : ℂ} (hw : 0 < w.re) : Complex.Gamma w ≠ 0 :=
  Complex.Gamma_ne_zero (fun m hm => by
    have hre : w.re = -(m:ℝ) := by rw [hm]; simp
    linarith [Nat.cast_nonneg (α := ℝ) m])

private theorem polyaT_cpow_ne_zero {w : ℂ} : (Real.pi:ℂ) ^ w ≠ 0 :=
  fun h => (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.cpow_eq_zero_iff _ _ |>.mp h).1

/-- **`polyaA`'s Mellin transform is convergent** at `(ρ+4)/2`, `Re ρ > 1`. -/
theorem mellinConvergent_polyaA (ρ : ℂ) (hρ : 1 < ρ.re) :
    MellinConvergent (fun t => (polyaA t : ℂ)) ((ρ + 4) / 2) := by
  apply polyaT_mellinConvergent_of_ne_zero
  rw [mellin_polyaA_eq ρ hρ]
  have hΓ : Complex.Gamma ((ρ+4)/2) ≠ 0 := by
    apply polyaT_Gamma_ne_zero
    have : ((ρ+4)/2).re = (ρ.re + 4)/2 := by simp
    rw [this]; linarith
  exact mul_ne_zero (mul_ne_zero polyaT_cpow_ne_zero hΓ) (riemannZeta_ne_zero_of_one_lt_re hρ)

/-- **`polyaB`'s Mellin transform is convergent** at `(ρ+2)/2`, `Re ρ > 1`. -/
theorem mellinConvergent_polyaB (ρ : ℂ) (hρ : 1 < ρ.re) :
    MellinConvergent (fun t => (polyaB t : ℂ)) ((ρ + 2) / 2) := by
  apply polyaT_mellinConvergent_of_ne_zero
  rw [mellin_polyaB_eq ρ hρ]
  have hΓ : Complex.Gamma ((ρ+2)/2) ≠ 0 := by
    apply polyaT_Gamma_ne_zero
    have : ((ρ+2)/2).re = (ρ.re + 2)/2 := by simp
    rw [this]; linarith
  exact mul_ne_zero (mul_ne_zero polyaT_cpow_ne_zero hΓ) (riemannZeta_ne_zero_of_one_lt_re hρ)

/-- **`mellin PhiLog s` splits** into the `polyaA`/`polyaB` combination — the pointwise
decomposition (`phiLog_eq_combination`) integrated, split via `MeasureTheory.integral_sub`
(licensed by `mellinConvergent_polyaA`/`_polyaB` — the nonzero-value trick above). -/
theorem mellin_phiLog_eq_combination (ρ : ℂ) (hρ : 1 < ρ.re) :
    mellin PhiLog ((ρ - 1/2) / 2)
      = 2 * (Real.pi:ℂ)^2 * mellin (fun t => (polyaA t : ℂ)) ((ρ + 4) / 2)
        - 3 * (Real.pi:ℂ) * mellin (fun t => (polyaB t : ℂ)) ((ρ + 2) / 2) := by
  set s : ℂ := (ρ - 1/2) / 2 with hsdef
  have hsA : s + 9/4 = (ρ + 4) / 2 := by rw [hsdef]; ring
  have hsB : s + 5/4 = (ρ + 2) / 2 := by rw [hsdef]; ring
  rw [← hsA, ← hsB]
  have hMCA : MellinConvergent (fun t => (polyaA t : ℂ)) (s + 9/4) := by
    rw [hsA]; exact mellinConvergent_polyaA ρ hρ
  have hMCB : MellinConvergent (fun t => (polyaB t : ℂ)) (s + 5/4) := by
    rw [hsB]; exact mellinConvergent_polyaB ρ hρ
  unfold mellin
  rw [show (∫ t in Set.Ioi (0:ℝ), (t:ℂ) ^ (s - 1) • PhiLog t)
      = ∫ t in Set.Ioi (0:ℝ), (t:ℂ) ^ (s - 1) •
          (2 * (Real.pi:ℂ)^2 * (t:ℂ) ^ (9/4:ℂ) * (polyaA t : ℂ)
            - 3 * (Real.pi:ℂ) * (t:ℂ) ^ (5/4:ℂ) * (polyaB t : ℂ))
      from MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
        by rw [phiLog_eq_combination ht])]
  have hpt : ∀ t ∈ Set.Ioi (0:ℝ), (t:ℂ) ^ (s - 1) •
        (2 * (Real.pi:ℂ)^2 * (t:ℂ) ^ (9/4:ℂ) * (polyaA t : ℂ)
          - 3 * (Real.pi:ℂ) * (t:ℂ) ^ (5/4:ℂ) * (polyaB t : ℂ))
      = 2 * (Real.pi:ℂ)^2 * ((t:ℂ) ^ ((s + 9/4) - 1) • (polyaA t : ℂ))
        - 3 * (Real.pi:ℂ) * ((t:ℂ) ^ ((s + 5/4) - 1) • (polyaB t : ℂ)) := by
    intro t ht
    have htne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    simp only [smul_eq_mul]
    rw [show (t:ℂ) ^ ((s + 9/4) - 1) = (t:ℂ) ^ (s - 1) * (t:ℂ) ^ (9/4:ℂ) from by
        rw [← Complex.cpow_add _ _ htne]; congr 1; ring,
      show (t:ℂ) ^ ((s + 5/4) - 1) = (t:ℂ) ^ (s - 1) * (t:ℂ) ^ (5/4:ℂ) from by
        rw [← Complex.cpow_add _ _ htne]; congr 1; ring]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt,
    MeasureTheory.integral_sub (hMCA.const_mul _) (hMCB.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- **Steps 1–4, closed**: `mellinWindow Φ ρ = (1/2)·xi ρ`, unconditionally on `Re ρ > 1`. -/
theorem mellinWindow_phi_eq_half_xi_ge1 (ρ : ℂ) (hρ : 1 < ρ.re) :
    mellinWindow Phi ρ = (1/2 : ℂ) * xi ρ := by
  have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρ; norm_num at hρ
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hρ; norm_num at hρ
  have hz0 : ρ/2 ≠ 0 := by intro h; apply hρ0; linear_combination 2*h
  have hz1 : ρ/2 + 1 ≠ 0 := by
    intro h
    have hρeq : ρ = -2 := by linear_combination 2*h
    rw [hρeq] at hρ; norm_num at hρ
  have hGamma2 : Complex.Gamma ((ρ+4)/2) = (ρ/2+1)*(ρ/2)*Complex.Gamma (ρ/2) := by
    have step1 : Complex.Gamma ((ρ+4)/2) = Complex.Gamma ((ρ/2+1)+1) := by congr 1; ring
    rw [step1, Complex.Gamma_add_one _ hz1, Complex.Gamma_add_one _ hz0]
    ring
  have hGamma1 : Complex.Gamma ((ρ+2)/2) = (ρ/2)*Complex.Gamma (ρ/2) := by
    have step1 : Complex.Gamma ((ρ+2)/2) = Complex.Gamma ((ρ/2)+1) := by congr 1; ring
    rw [step1, Complex.Gamma_add_one _ hz0]
  have hpine : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi2 : (Real.pi:ℂ)^2 * (Real.pi:ℂ) ^ (-((ρ+4)/2)) = (Real.pi:ℂ) ^ (-ρ/2) := by
    rw [← Complex.cpow_natCast (Real.pi:ℂ) 2, ← Complex.cpow_add _ _ hpine]
    congr 1; push_cast; ring
  have hpi1 : (Real.pi:ℂ) * (Real.pi:ℂ) ^ (-((ρ+2)/2)) = (Real.pi:ℂ) ^ (-ρ/2) := by
    nth_rewrite 1 [show (Real.pi:ℂ) = (Real.pi:ℂ) ^ (1:ℂ) from (Complex.cpow_one _).symm]
    rw [← Complex.cpow_add _ _ hpine]
    congr 1; ring
  have hcompleted : completedRiemannZeta ρ = (Real.pi:ℂ) ^ (-ρ/2) * Complex.Gamma (ρ/2) * riemannZeta ρ := by
    rw [completedZeta_eq_tsum_of_one_lt_re hρ, zeta_eq_tsum_one_div_nat_cpow hρ]
  rw [mellinWindow_eq_mellin ρ, mellin_phiLog_eq_combination ρ hρ, mellin_polyaA_eq ρ hρ,
    mellin_polyaB_eq ρ hρ, hGamma2, hGamma1, RH.Thesis.Xi.xi_eq_completed hρ0 hρ1, hcompleted]
  linear_combination (Complex.Gamma (ρ/2) * riemannZeta ρ * (ρ/2+1) * (ρ/2)) * hpi2
    - (Complex.Gamma (ρ/2) * riemannZeta ρ * (3/2) * (ρ/2)) * hpi1

/-! ## 3. The identity: `H 0 z = (1/4) Ξ(z)`

`H 0 z = ∫_{u>0} Φ(u) cos(zu) du = ½ ∫_ℝ Φ(w) e^{i z w} dw` (Φ even, §1) `= ½ mellinWindow Φ (½ + i z)`
`= ¼ ξ(½ + i z)` for `Im z < -½` (§2), and both sides are entire. -/

/-- `Φ(x) e^{a x}` is integrable on `(0, ∞)` for every complex `a` (the bound `Phi_bound` of `Door3`). -/
theorem integrableOn_Phi_exp (a : ℂ) :
    IntegrableOn (fun x : ℝ => (Phi x : ℂ) * Complex.exp (a * (x : ℂ))) (Set.Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  have hmeas : Measurable fun x : ℝ => (Phi x : ℂ) * Complex.exp (a * (x : ℂ)) := by
    have := Phi_measurable
    fun_prop
  refine Integrable.mono' ((integrableOn_gauss_dexp 0 (9 / 2 + ‖a‖)).const_mul C)
    hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun x hx => ?_
  have hx : (0 : ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have h1 : (a * (x : ℂ)).re ≤ ‖a‖ * x := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (Complex.re_le_norm a) hx.le
  have h3 := hC x hx.le
  calc |Phi x| * Real.exp (a * (x : ℂ)).re
      ≤ (C * Real.exp (9 * x / 2 - Real.pi * Real.exp (2 * x))) * Real.exp (‖a‖ * x) :=
        mul_le_mul h3 (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le ((abs_nonneg _).trans h3)
    _ = C * Real.exp (0 * x ^ 2 + (9 / 2 + ‖a‖) * x - Real.pi * Real.exp (2 * x)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring

/-- Folding the two half-lines together (evenness of `Φ`). -/
theorem integral_Phi_exp_split (a : ℂ) :
    ∫ w : ℝ, (Phi w : ℂ) * Complex.exp (a * (w : ℂ))
      = ∫ x in Set.Ioi (0 : ℝ),
          (Phi x : ℂ) * (Complex.exp (a * (x : ℂ)) + Complex.exp (-a * (x : ℂ))) := by
  set f : ℝ → ℂ := fun w => (Phi w : ℂ) * Complex.exp (a * (w : ℂ)) with hf
  have hR : IntegrableOn f (Set.Ioi 0) := integrableOn_Phi_exp a
  have hneg : ∀ x : ℝ, f (-x) = (Phi x : ℂ) * Complex.exp (-a * (x : ℂ)) := by
    intro x
    simp only [hf, polya_even, Complex.ofReal_neg]
    congr 2; ring
  have hL' : IntegrableOn (fun x : ℝ => f (-x)) (Set.Ioi 0) := by
    refine (integrableOn_Phi_exp (-a)).congr_fun (fun x _ => ?_) measurableSet_Ioi
    exact (hneg x).symm
  have hL : IntegrableOn f (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, Set.neg_preimage, Set.neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hL'
  rw [← intervalIntegral.integral_Iic_add_Ioi hL hR]
  have hLeft : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
    rw [integral_comp_neg_Ioi, neg_zero]
  rw [hLeft, ← integral_add hL' hR]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [hneg x]
  simp only [hf]
  ring

/-- `H 0 z = ½ ∫_ℝ Φ(w) e^{i z w} dw`. -/
theorem H_zero_eq_half_integral (z : ℂ) :
    H 0 z = (1 / 2 : ℂ) * ∫ w : ℝ, (Phi w : ℂ) * Complex.exp ((z * I) * (w : ℂ)) := by
  rw [integral_Phi_exp_split, H, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have h2 := Complex.two_cos (z * (x : ℂ))
  have h3 : Complex.exp ((z * I) * (x : ℂ)) + Complex.exp (-(z * I) * (x : ℂ))
      = 2 * Complex.cos (z * (x : ℂ)) := by
    rw [h2]; congr 2 <;> ring
  rw [h3]
  simp only [zero_mul, Real.exp_zero, one_mul]
  ring

/-- **Pólya's identity on `Im z < -1/2`**, from `mellinWindow Φ ρ = ½ ξ(ρ)` for `Re ρ > 1`. -/
theorem H_zero_of_im_lt (z : ℂ) (hz : z.im < -(1 / 2)) :
    H 0 z = (1 / 4 : ℂ) * (xi (1 / 2 + z * I)) := by
  have hρ : 1 < ((1 / 2 : ℂ) + z * I).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_sub]
    norm_num
    linarith
  have h := mellinWindow_phi_eq_half_xi_ge1 _ hρ
  have hsub : ((1 / 2 : ℂ) + z * I - 1 / 2) = z * I := by ring
  unfold mellinWindow at h
  rw [hsub] at h
  rw [H_zero_eq_half_integral, h]
  ring

end RH.Door3.HZero

namespace RH.Door3

open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- **B3 (Pólya 1926): `H 0 = Ξ / 4`.**  Both sides are entire and agree on `Im z < -1/2`. -/
theorem H_zero (z : ℂ) : H 0 z = (1 / 4 : ℂ) * xiLine z := by
  have hf : AnalyticOnNhd ℂ (H 0) Set.univ := fun w _ => (H_differentiable 0).analyticAt w
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => (1 / 4 : ℂ) * xiLine w) Set.univ := by
    intro w _
    have : Differentiable ℂ (fun w : ℂ => (1 / 4 : ℂ) * xiLine w) := by
      unfold xiLine
      exact (RH.Thesis.Xi.xi_differentiable.comp
        (by fun_prop : Differentiable ℂ fun w : ℂ => 1 / 2 + w * I)).const_mul _
    exact this.analyticAt w
  have hU : IsOpen {w : ℂ | w.im < -(1 / 2)} := isOpen_lt Complex.continuous_im continuous_const
  have hmem : (-I : ℂ) ∈ {w : ℂ | w.im < -(1 / 2)} := by
    simp only [Set.mem_ofPred_eq, Complex.neg_im, Complex.I_im]
    norm_num
  have heq : H 0 =ᶠ[nhds (-I)] (fun w : ℂ => (1 / 4 : ℂ) * xiLine w) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hmem) (fun w hw => HZero.H_zero_of_im_lt w hw)
  exact congrFun (hf.eq_of_eventuallyEq hg heq) z

/-- Joint continuity gives locally uniform convergence of the flow along any `t_k → 0`. -/
theorem tendstoLocallyUniformly_H {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun k z => H (t k) z) (H 0) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h1 : Continuous (fun p : ℝ × K => H p.1 (p.2 : ℂ)) :=
    H_jointContinuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h2 := Continuous.tendstoUniformly (fun (s : ℝ) (x : K) => H s (x : ℂ)) h1 0
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  intro u hu
  exact ht.eventually (h2 u hu)

/-- **From a real-rooted sequence of times tending to 0 to RH** (proved from B1–B3 + the door). -/
theorem rh_of_realRooted_times {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hrr : ∀ k, RealRooted (t k)) :
    _root_.RiemannHypothesis := by
  refine rh_of_realRooted_approximants_smul (1 / 4 : ℂ) (by norm_num) (fun k z => H (t k) z)
    (fun k => H_differentiable (t k)) (fun k z hz => hrr k z hz) ?_
  have h := tendstoLocallyUniformly_H ht
  have hfun : H 0 = fun z => (1 / 4 : ℂ) * xiLine z := funext H_zero
  rw [hfun] at h
  exact h

/-- **RH from the heat flow, end to end.**  If `H t` is real-rooted at times `t ≥ 0` arbitrarily close to `0` (de Bruijn–Newman
`Λ ≤ 0`), Mathlib's `RiemannHypothesis` holds.  Pólya's `H_zero` is proved, so this hypothesis is the only one left
(the proof of Door 3's `door3_deBruijnNewman`, with its open input `realRooted_near_zero` made a hypothesis). -/
theorem rh_of_realRooted_near_zero (h : ∀ ε > 0, ∃ t : ℝ, 0 ≤ t ∧ t < ε ∧ RealRooted t) :
    _root_.RiemannHypothesis := by
  choose t ht0 htε hrr using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  refine rh_of_realRooted_times (t := t) ?_ hrr
  refine squeeze_zero ht0 (fun k => (htε k).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-! ## Bridges (new): `xiLine` and the sealed `ξ`; the moments of `Φ` -/

section Bridges

open MeasureTheory

/-- **`Ξ` is the sealed `ξ` on the critical line**: `Ξ(z) = ξ(1/2 + i z)`, `ξ = RH.Thesis.Xi.xi` (frozen, unit 11). -/
theorem xiLine_eq_xi (z : ℂ) : xiLine z = xi (1 / 2 + I * z) := by
  unfold xiLine
  rw [mul_comm z I]

/-- **`Ξ` and Mathlib's completed zeta**: off `z = ±i/2`, `Ξ(z) = -(z² + 1/4)/2 · Λ(1/2 + i z)`, `Λ = completedRiemannZeta`
(the sealed `xi_eq_completed`). -/
theorem xiLine_eq_completed (z : ℂ) (hz : z ^ 2 + 1 / 4 ≠ 0) :
    xiLine z = -(z ^ 2 + 1 / 4) / 2 * completedRiemannZeta (1 / 2 + I * z) := by
  have hprod : (1 / 2 + I * z) * (1 / 2 + I * z - 1) = -(z ^ 2 + 1 / 4) := by
    linear_combination z ^ 2 * Complex.I_sq
  have h0 : (1 / 2 + I * z) ≠ 0 := by
    intro h0; apply hz; rw [← neg_eq_zero, ← hprod, h0, zero_mul]
  have h1 : (1 / 2 + I * z) ≠ 1 := by
    intro h1; apply hz; rw [← neg_eq_zero, ← hprod, h1, sub_self, mul_zero]
  rw [xiLine_eq_xi, RH.Thesis.Xi.xi_eq_completed h0 h1, hprod]

/-- **`Ξ` is even**: `Ξ(-z) = Ξ(z)`, the sealed reflection `ξ(1 - s) = ξ(s)` read on the critical line. -/
theorem xiLine_neg (z : ℂ) : xiLine (-z) = xiLine z := by
  unfold xiLine
  rw [← RH.Thesis.Reflection.xi_one_sub (1 / 2 + z * I)]
  congr 1
  ring

/-- The `k`-th derivative of `cos`: `cosD k w = (i^k e^{iw} + (-i)^k e^{-iw})/2`. -/
noncomputable def cosD (k : ℕ) (w : ℂ) : ℂ :=
  (I ^ k * Complex.exp (w * I) + (-I) ^ k * Complex.exp (-w * I)) / 2

theorem cosD_zero (w : ℂ) : cosD 0 w = Complex.cos w := by
  simp [cosD, Complex.cos]

theorem hasDerivAt_cosD (k : ℕ) (w : ℂ) : HasDerivAt (cosD k) (cosD (k + 1) w) w := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.exp (w * I)) (Complex.exp (w * I) * I) w :=
    ((hasDerivAt_id w).mul_const I).cexp.congr_deriv (by simp)
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * I)) (Complex.exp (-w * I) * (-I)) w :=
    (((hasDerivAt_id w).neg).mul_const I).cexp.congr_deriv (by simp)
  have h := ((h1.const_mul (I ^ k)).add (h2.const_mul ((-I) ^ k))).div_const 2
  refine h.congr_deriv ?_
  simp only [cosD, pow_succ]
  ring

theorem cosD_zero_even (n : ℕ) : cosD (2 * n) 0 = (-1) ^ n := by
  simp only [cosD, zero_mul, neg_zero, Complex.exp_zero, mul_one, pow_mul, Complex.I_sq, neg_sq]
  ring

theorem cosD_zero_odd (n : ℕ) : cosD (2 * n + 1) 0 = 0 := by
  simp only [cosD, zero_mul, neg_zero, Complex.exp_zero, mul_one, pow_succ, pow_mul]
  ring

theorem norm_cosD_le (k : ℕ) (w : ℂ) : ‖cosD k w‖ ≤ Real.exp ‖w‖ := by
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    have := Complex.abs_im_le_norm w
    have := neg_abs_le w.im
    linarith
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    have := Complex.abs_im_le_norm w
    have := le_abs_self w.im
    linarith
  have hI : ∀ m : ℕ, ‖I ^ m‖ = 1 := fun m => by rw [norm_pow, Complex.norm_I, one_pow]
  have hnI : ∀ m : ℕ, ‖(-I) ^ m‖ = 1 := fun m => by rw [norm_pow, norm_neg, Complex.norm_I, one_pow]
  unfold cosD
  calc ‖(I ^ k * Complex.exp (w * I) + (-I) ^ k * Complex.exp (-w * I)) / 2‖
      = ‖I ^ k * Complex.exp (w * I) + (-I) ^ k * Complex.exp (-w * I)‖ / 2 := by simp
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hI, one_mul]; exact h1
        · rw [norm_mul, hnI, one_mul]; exact h2
    _ = _ := by ring

/-- The integrand of the `k`-th `z`-derivative of `H 0`. -/
noncomputable def momentIntegrand (k : ℕ) (z : ℂ) (u : ℝ) : ℂ :=
  ((Phi u * u ^ k : ℝ) : ℂ) * cosD k (z * u)

theorem momentIntegrand_meas (k : ℕ) (z : ℂ) :
    AEStronglyMeasurable (momentIntegrand k z) (volume.restrict (Set.Ioi (0:ℝ))) := by
  have := Phi_measurable
  have hc : Continuous (fun u : ℝ => cosD k (z * u)) := by unfold cosD; fun_prop
  unfold momentIntegrand
  exact ((by fun_prop : Measurable fun u : ℝ => ((Phi u * u ^ k : ℝ) : ℂ)).mul hc.measurable).aestronglyMeasurable

theorem momentIntegrand_bound {C : ℝ}
    (hC : ∀ u : ℝ, 0 ≤ u → |Phi u| ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)))
    (k : ℕ) {R : ℝ} {z : ℂ} (hR : ‖z‖ ≤ R) {u : ℝ} (hu : 0 < u) :
    ‖momentIntegrand k z u‖ ≤
      C * k.factorial * Real.exp (0 * u ^ 2 + (9 / 2 + (R + 1)) * u - Real.pi * Real.exp (2 * u)) := by
  unfold momentIntegrand
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.le k)]
  have h2 : ‖cosD k (z * u)‖ ≤ Real.exp (R * u) := by
    refine (norm_cosD_le _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_right hR hu.le
  have h4 : u ^ k ≤ k.factorial * Real.exp u := by
    have := Real.pow_div_factorial_le_exp u hu.le k
    rw [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at this
    linarith
  have h3 := hC u hu.le
  have hC0 : 0 ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) := (abs_nonneg _).trans h3
  calc |Phi u| * u ^ k * ‖cosD k (z * u)‖
      ≤ (C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) * (k.factorial * Real.exp u) *
          Real.exp (R * u) := by
        gcongr
    _ = _ := by
        rw [show C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) * (k.factorial * Real.exp u) *
            Real.exp (R * u) = C * k.factorial * (Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) *
              Real.exp u * Real.exp (R * u)) by ring, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

theorem integrable_momentIntegrand (k : ℕ) (z : ℂ) :
    Integrable (momentIntegrand k z) (volume.restrict (Set.Ioi (0:ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  refine Integrable.mono' ((integrableOn_gauss_dexp 0 (9 / 2 + (‖z‖ + 1))).const_mul (C * k.factorial))
    (momentIntegrand_meas _ _) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu => ?_
  exact momentIntegrand_bound hC k (le_refl _) hu

/-- `z ↦ ∫_{u>0} Φ(u) u^k cos^{(k)}(z u) du` has derivative the same integral at `k + 1`. -/
theorem hasDerivAt_moment (k : ℕ) (z0 : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ u in Set.Ioi (0:ℝ), momentIntegrand k z u)
      (∫ u in Set.Ioi (0:ℝ), momentIntegrand (k + 1) z0 u) z0 := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Set.Ioi (0:ℝ))) (s := Metric.ball z0 1) (x₀ := z0)
    (F := fun z u => momentIntegrand k z u) (F' := fun z u => momentIntegrand (k + 1) z u)
    (bound := fun u => C * (k + 1).factorial *
      Real.exp (0 * u ^ 2 + (9 / 2 + ((‖z0‖ + 1) + 1)) * u - Real.pi * Real.exp (2 * u)))
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall fun z => momentIntegrand_meas _ _)
    (integrable_momentIntegrand k z0) (momentIntegrand_meas _ _)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu x hx => momentIntegrand_bound hC (k + 1) ?_ hu
      have := Metric.mem_ball.mp hx
      rw [dist_eq_norm] at this
      have := norm_le_norm_add_norm_sub' x z0
      linarith)
    ((integrableOn_gauss_dexp _ _).const_mul _)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu x _ => ?_
      unfold momentIntegrand
      have h1 : HasDerivAt (fun z : ℂ => z * (u : ℂ)) (u : ℂ) x := by
        simpa using (hasDerivAt_id x).mul_const (u : ℂ)
      have h2 := ((hasDerivAt_cosD k (x * u)).comp x h1).const_mul ((Phi u * u ^ k : ℝ) : ℂ)
      refine h2.congr_deriv ?_
      push_cast
      ring)
  exact key.2

/-- The `k`-th derivative of `Ξ` is `4 ∫_{u>0} Φ(u) u^k cos^{(k)}(z u) du` (from `H_zero`). -/
theorem iteratedDeriv_xiLine (k : ℕ) :
    iteratedDeriv k xiLine = fun z => 4 * ∫ u in Set.Ioi (0:ℝ), momentIntegrand k z u := by
  induction k with
  | zero =>
    funext z
    rw [iteratedDeriv_zero]
    have h := H_zero z
    have hH : H 0 z = ∫ u in Set.Ioi (0:ℝ), momentIntegrand 0 z u := by
      unfold H
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp [momentIntegrand, cosD_zero]
    rw [← hH, h]
    ring
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    exact ((hasDerivAt_moment k z).const_mul 4).deriv

/-- **The moment identity (route 1's start)**: the even Taylor coefficients of `Ξ` at `0` are the moments of Pólya's kernel,
`Ξ^{(2n)}(0) = 4 (-1)^n ∫_0^∞ u^{2n} Φ(u) du`. -/
theorem iteratedDeriv_xiLine_even (n : ℕ) :
    iteratedDeriv (2 * n) xiLine 0 =
      4 * (-1) ^ n * ((∫ u in Set.Ioi (0:ℝ), u ^ (2 * n) * Phi u : ℝ) : ℂ) := by
  rw [iteratedDeriv_xiLine]
  simp only [momentIntegrand, zero_mul, cosD_zero_even]
  rw [integral_mul_const, ← integral_complex_ofReal]
  have : (fun u : ℝ => ((Phi u * u ^ (2 * n) : ℝ) : ℂ)) = fun u : ℝ => ((u ^ (2 * n) * Phi u : ℝ) : ℂ) := by
    funext u; rw [mul_comm]
  rw [this]
  ring

/-- **The odd Taylor coefficients of `Ξ` at `0` vanish**: `Ξ^{(2n+1)}(0) = 0`. -/
theorem iteratedDeriv_xiLine_odd (n : ℕ) : iteratedDeriv (2 * n + 1) xiLine 0 = 0 := by
  rw [iteratedDeriv_xiLine]
  simp only [momentIntegrand, zero_mul, cosD_zero_odd, mul_zero, integral_zero]

end Bridges

end RH.Door3
#print axioms RH.Door3.H_zero
#print axioms RH.Door3.xiLine_eq_xi
#print axioms RH.Door3.xiLine_eq_completed
#print axioms RH.Door3.xiLine_neg
#print axioms RH.Door3.iteratedDeriv_xiLine_even
#print axioms RH.Door3.iteratedDeriv_xiLine_odd
#print axioms RH.Door3.H_differentiable
#print axioms RH.Door3.H_jointContinuous
#print axioms RH.Door3.tendstoLocallyUniformly_H
#print axioms RH.Door3.rh_of_realRooted_near_zero
#print axioms RH.Door3.HZero.polya_even
#print axioms RH.Door3.rh_of_realRooted_times
