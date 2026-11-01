import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Theorems.Thm_RH_Thesis_BanachWiden_riemannHypothesis_of_banach_approx
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Door 3 (2026-11-01): real-rooted / Lee–Yang convergence to Ξ, and the Banach approximants

Skeleton, intake only (not built, not sealed).  `sorry` is allowed here; every `sorry` is listed in `LEDGER.md` with its
exact statement and a verdict (analytic-standard / RH-strength / unknown).

Shape.
* §A  The real-zero door (copied from `connect_leeyang/RealZeroDoor.lean`, sealed inputs only): entire `F k` with only
  real zeros and `F k → Ξ` locally uniformly force Mathlib's `RiemannHypothesis`.  PROVED.
* §B  The de Bruijn–Newman heat flow `H t`.  `H_differentiable` and `H_jointContinuous` are PROVED (dominated convergence);
  one analytic-standard sorry (`H_zero`, Pólya's `H 0 = Ξ/4`) and ONE RH-strength sorry (`realRooted_near_zero`, i.e. `Λ ≤ 0`).
  The chain from them to RH is proved.
* §C  Lee–Yang face: self-inversive / zero-free-in-disc approximants; one RH-strength hypothesis.
* §D  Banach face: Gram-form approximants (positivity free), one RH-strength hypothesis.
* The Lee–Yang spine (coupled primon gas, gauge law, no-go for scalar gauges) is in `Door3Gas.lean` (imports the intake ruelle build).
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

/-- **B3 (analytic, standard; Pólya 1926 / Jacobi theta).** `H 0 = Ξ / 4` (thesis `H_zero_eq_XiLine` ∘
`polyaTransform_holds`: `mellinWindow Φ ρ = ½ ξ ρ`). -/
theorem H_zero (z : ℂ) : H 0 z = (1 / 4 : ℂ) * xiLine z := by
  sorry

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

/-- **B4 (RH-STRENGTH; this is `Λ ≤ 0` in the de Bruijn–Newman sense).**  Real-rooted times accumulate at `0`.
Equivalent to RH given Newman's monotonicity (and then `Λ = 0` by Rodgers–Tao).  True iff RH. -/
theorem realRooted_near_zero : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧ t < ε ∧ RealRooted t := by
  sorry

/-- **Door 3, the de Bruijn–Newman chain**: RH from `Λ ≤ 0`. -/
theorem door3_deBruijnNewman : _root_.RiemannHypothesis := by
  choose t ht0 htε hrr using fun k : ℕ => realRooted_near_zero (1 / ((k : ℝ) + 1)) (by positivity)
  refine rh_of_realRooted_times (t := t) ?_ hrr
  refine squeeze_zero ht0 (fun k => (htε k).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end DeBruijnNewman

/-! ## §C  Lee–Yang face -/

section LeeYang

/-- **Circle exclusion** (`RealZeroDoor.zeros_on_circle`): no zero in the open unit disc plus the reflection
`z ↦ 1/conj z` of zeros forces every zero onto `|z| = 1`. -/
theorem zeros_on_circle {P : ℂ → ℂ}
    (hLY : ∀ z : ℂ, ‖z‖ < 1 → P z ≠ 0)
    (hSI : ∀ z : ℂ, z ≠ 0 → P z = 0 → P ((starRingEnd ℂ z)⁻¹) = 0)
    {z : ℂ} (hz : P z = 0) : ‖z‖ = 1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hLY 0 (by simp) hz
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exact absurd hz (hLY z h)
  · exact h
  · exfalso
    have hw : ‖(starRingEnd ℂ z)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ h
    exact hLY _ hw (hSI z hz0 hz)

/-- `z = e^{iσt}`, `σ > 0`: zeros of `c · P(e^{iσt})` are real. -/
theorem realZeros_of_leeYang {P : ℂ → ℂ} {c : ℂ} {σ : ℝ} (hσ : 0 < σ) (hc : c ≠ 0)
    (hLY : ∀ z : ℂ, ‖z‖ < 1 → P z ≠ 0)
    (hSI : ∀ z : ℂ, z ≠ 0 → P z = 0 → P ((starRingEnd ℂ z)⁻¹) = 0)
    (t : ℂ) (ht : c * P (Complex.exp (I * (σ : ℂ) * t)) = 0) : t.im = 0 := by
  have hz : P (Complex.exp (I * (σ : ℂ) * t)) = 0 := (mul_eq_zero.mp ht).resolve_left hc
  have h1 := zeros_on_circle hLY hSI hz
  have hnorm : ‖Complex.exp (I * (σ : ℂ) * t)‖ = Real.exp (-(σ * t.im)) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hnorm] at h1
  have h2 : -(σ * t.im) = 0 := (Real.exp_eq_one_iff _).mp h1
  have h3 : σ * t.im = 0 := by linarith
  exact (mul_eq_zero.mp h3).resolve_left hσ.ne'

/-- **Lee–Yang approximants into the door** (`RealZeroDoor.rh_of_leeYang_approximants`). -/
theorem rh_of_leeYang_approximants (P : ℕ → ℂ → ℂ) (hPd : ∀ k, Differentiable ℂ (P k))
    (c : ℕ → ℂ) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hLY : ∀ k z, ‖z‖ < 1 → P k z ≠ 0)
    (hSI : ∀ k z, z ≠ 0 → P k z = 0 → P k ((starRingEnd ℂ z)⁻¹) = 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => c k * P k (Complex.exp (I * (σ k : ℂ) * t))) xiLine atTop) :
    _root_.RiemannHypothesis := by
  refine rh_of_realRooted_approximants _ (fun k => ?_) (fun k t ht => ?_) hconv
  · have hexp : Differentiable ℂ (fun t : ℂ => Complex.exp (I * (σ k : ℂ) * t)) :=
      Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
    exact ((hPd k).comp hexp).const_mul (c k)
  · exact realZeros_of_leeYang (hσ k) (hc k) (hLY k) (hSI k) t ht

/-- **C1 (RH-STRENGTH, and strictly stronger than RH: not known from RH).**  A Lee–Yang family converging to Ξ. -/
def LeeYangFamilyConverges : Prop :=
  ∃ (P : ℕ → ℂ → ℂ) (c : ℕ → ℂ) (σ : ℕ → ℝ),
    (∀ k, Differentiable ℂ (P k)) ∧ (∀ k, 0 < σ k) ∧ (∀ k, c k ≠ 0) ∧
    (∀ k z, ‖z‖ < 1 → P k z ≠ 0) ∧
    (∀ k z, z ≠ 0 → P k z = 0 → P k ((starRingEnd ℂ z)⁻¹) = 0) ∧
    TendstoLocallyUniformly (fun k t => c k * P k (Complex.exp (I * (σ k : ℂ) * t))) xiLine atTop

theorem rh_of_leeYangFamilyConverges (h : LeeYangFamilyConverges) : _root_.RiemannHypothesis := by
  obtain ⟨P, c, σ, h1, h2, h3, h4, h5, h6⟩ := h
  exact rh_of_leeYang_approximants P h1 c σ h2 h3 h4 h5 h6

end LeeYang

/-! ## §D  Banach face: Gram-form approximants -/

section Banach

open RH.Thesis

/-- **Gram approximants: positivity is free.**  If `Q n k g` is a finite sum of squares of linear-or-not real
functionals of `g`, the hypothesis `hpos` of the sealed Banach route holds, and only the contraction remains. -/
theorem rh_of_gram_banach_approx {ι : ℕ → ℕ → Type} [∀ n k, Fintype (ι n k)]
    (L : ∀ n k, ι n k → (ℝ → ℝ) → ℝ)
    (hbanach : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
        ∀ k, |(∑ i, L n (k + 1) i g ^ 2) - weilForm (n : ℝ) g| ≤
              κ * |(∑ i, L n k i g ^ 2) - weilForm (n : ℝ) g|) :
    _root_.RiemannHypothesis :=
  RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx (fun n k g => ∑ i, L n k i g ^ 2)
    (fun n _ _ g _ _ k => Finset.sum_nonneg fun i _ => sq_nonneg _) hbanach

end Banach

end RH.Door3
