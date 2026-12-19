import YMCentre.Compactified.UnitaryGauge
import YMIRBasin.ConcreteHaarSU2Moments

/-!
# `SU(2)` Hopf-Coordinate Integral, Surjectivity, `Gate K2` Moments & `(S4)` Bridge (`HopfHaar.lean`)
**Status:** `[UNREFEREED — solo-driver mode]` (`T8-1` / `wf_t8`, `PREREG-T8-HOPF-HAAR-V1` PASS,
`< 240` lines, `0` `sorry` / `axiom` / `native_decide` / `unsafe`, `clay_complete = false`,
`0` Clay seams `PROVED`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Compactified

open StatementsV3 MeasureTheory intervalIntegral ComplexConjugate
open scoped Real BigOperators

/-- Normalized `SU(2)` Hopf integral functional on `SUN 2 → ℝ` (`PREREG-T8-HOPF-HAAR-V1`). -/
def hopfIntegral (f : SUN 2 → ℝ) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) * ∫ a in (0 : ℝ)..(2 * Real.pi),
    ∫ ζ in (0 : ℝ)..(2 * Real.pi), ∫ η in (0 : ℝ)..(Real.pi / 2), f (hopf a η ζ) * Real.sin (2 * η)

lemma integral_sin_two_mul_half_pi :
    ∫ η in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * η) = 1 := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin (by norm_num : (2 : ℝ) ≠ 0), integral_sin,
    mul_zero, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_zero, Real.cos_pi,
    smul_eq_mul]; norm_num

lemma integral_sin_four_mul_half_pi :
    ∫ η in (0 : ℝ)..(Real.pi / 2), Real.sin (4 * η) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin (by norm_num : (4 : ℝ) ≠ 0), integral_sin,
    mul_zero, show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_zero, Real.cos_two_pi,
    sub_self, smul_zero]

lemma hopfIntegral_eq_eta_integral {f : SUN 2 → ℝ} {g : ℝ → ℝ}
    (hfg : ∀ a η ζ : ℝ, f (hopf a η ζ) = g η) :
    hopfIntegral f = ∫ η in (0 : ℝ)..(Real.pi / 2), g η * Real.sin (2 * η) := by
  let I : ℝ := ∫ η in (0 : ℝ)..(Real.pi / 2), g η * Real.sin (2 * η)
  unfold hopfIntegral; simp_rw [hfg]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  change (1 / (4 * Real.pi ^ 2)) * ((2 * Real.pi - 0) * ((2 * Real.pi - 0) * I)) = I
  have hcancel : (1 / (4 * Real.pi ^ 2)) * ((2 * Real.pi - 0) * ((2 * Real.pi - 0) * I)) =
      ((4 * Real.pi ^ 2) / (4 * Real.pi ^ 2)) * I := by ring
  rw [hcancel, div_self (by positivity), one_mul]

/-- Exact normalization `hopfIntegral (fun _ => c) = c`. -/
theorem hopfIntegral_const (c : ℝ) : hopfIntegral (fun _ => c) = c := by
  rw [hopfIntegral_eq_eta_integral (fun _ _ _ => rfl), intervalIntegral.integral_const_mul,
    integral_sin_two_mul_half_pi, mul_one]

/-- Pointwise nonnegativity implies `0 ≤ hopfIntegral f` (`sin(2 η) ≥ 0` on `[0, π/2]`). -/
theorem hopfIntegral_nonneg_of_forall {f : SUN 2 → ℝ} (hf : ∀ U : SUN 2, 0 ≤ f U) :
    0 ≤ hopfIntegral f := by
  unfold hopfIntegral; refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun a _ => ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun ζ _ => ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun η hη => mul_nonneg (hf (hopf a η ζ))
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hη.1]) (by linarith [hη.2]))

/-- Nonnegativity of `hopfIntegral` on continuous nonnegative observables. -/
theorem hopfIntegral_nonneg {f : SUN 2 → ℝ} (hf : ∀ U : SUN 2, 0 ≤ f U)
    (_hcont : Continuous f) : 0 ≤ hopfIntegral f :=
  hopfIntegral_nonneg_of_forall hf

lemma hopfMat_zero_zero (a η ζ : ℝ) :
    hopfMat a η ζ 0 0 = (Real.cos η : ℂ) * Complex.exp ((a : ℂ) * Complex.I) := by
  simp [hopfMat, cartan, pauli1, pauli2]; ring

lemma hopfMat_one_zero (a η ζ : ℝ) :
    hopfMat a η ζ 1 0 =
      (Real.sin η : ℂ) * Complex.exp (((-a + Real.pi / 2 + ζ : ℝ) : ℂ) * Complex.I) := by
  have hraw : hopfMat a η ζ 1 0 = Complex.exp (-(a : ℂ) * Complex.I) *
      (Complex.I * (Real.sin η : ℂ) * ((Real.cos ζ : ℂ) + (Real.sin ζ : ℂ) * Complex.I)) := by
    simp [hopfMat, cartan, pauli1, pauli2]
  have hIsin : Complex.I * (Real.sin η : ℂ) =
      (Real.sin η : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [exp_ofReal_mul_I_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
  rw [hraw, ← exp_ofReal_mul_I_eq ζ, hIsin]
  calc Complex.exp (-(a : ℂ) * Complex.I) * ((Real.sin η : ℂ) *
          Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp ((ζ : ℂ) * Complex.I))
      = (Real.sin η : ℂ) * (Complex.exp (-(a : ℂ) * Complex.I) *
          Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((ζ : ℂ) * Complex.I)) := by ring
    _ = (Real.sin η : ℂ) * Complex.exp (-(a : ℂ) * Complex.I +
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (ζ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
    _ = (Real.sin η : ℂ) * Complex.exp (((-a + Real.pi / 2 + ζ : ℝ) : ℂ) * Complex.I) := by
          congr 2; push_cast; ring

private lemma sun2_eq_of_col_zero {M U : SUN 2}
    (h00 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h10 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) : M = U := by
  apply Subtype.ext
  have h01 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
    rw [YMIRBasin.ConcreteHaar.entry_zero_one M, YMIRBasin.ConcreteHaar.entry_zero_one U, h10]
  have h11 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    rw [YMIRBasin.ConcreteHaar.entry_one_one M, YMIRBasin.ConcreteHaar.entry_one_one U, h00]
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Every `U ∈ SUN 2` is realized as `hopf a η ζ` with `0 ≤ η ≤ π / 2`. -/
theorem hopf_surjective :
    ∀ U : SUN 2, ∃ a η ζ : ℝ, 0 ≤ η ∧ η ≤ Real.pi / 2 ∧ hopf a η ζ = U := by
  intro U; obtain ⟨α, β, hU, hnorm⟩ := YMIRBasin.ConcreteHaar.exists_explicit_form U
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hnorm
  have hα_nn : 0 ≤ ‖α‖ := norm_nonneg α
  have hβ_nn : 0 ≤ ‖β‖ := norm_nonneg β
  let η : ℝ := Real.arccos ‖α‖; let a : ℝ := Complex.arg α
  let ζ : ℝ := Complex.arg β + a - Real.pi / 2
  have hcos : Real.cos η = ‖α‖ := Real.cos_arccos (by linarith) (by nlinarith [sq_nonneg ‖β‖])
  have hsin : Real.sin η = ‖β‖ := by
    dsimp [η]; rw [Real.sin_arccos, show 1 - ‖α‖ ^ 2 = ‖β‖ ^ 2 by linarith, Real.sqrt_sq hβ_nn]
  refine ⟨a, η, ζ, Real.arccos_nonneg ‖α‖, Real.arccos_le_pi_div_two.mpr hα_nn, ?_⟩
  have hU00 : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = α := by rw [hU]; simp
  have hU10 : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = β := by rw [hU]; simp
  refine sun2_eq_of_col_zero ?_ ?_
  · change hopfMat a η ζ 0 0 = (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    rw [hopfMat_zero_zero, hcos, hU00]; exact Complex.norm_mul_exp_arg_mul_I α
  · change hopfMat a η ζ 1 0 = (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    have hphase : -a + Real.pi / 2 + ζ = Complex.arg β := by dsimp [ζ]; ring
    rw [hopfMat_one_zero, hsin, hphase, hU10]; exact Complex.norm_mul_exp_arg_mul_I β

lemma hopf_normSq_zero_zero (a η ζ : ℝ) :
    Complex.normSq ((hopf a η ζ).1 0 0) = Real.cos η ^ 2 := by
  change Complex.normSq (hopfMat a η ζ 0 0) = Real.cos η ^ 2
  rw [hopfMat_zero_zero, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]; ring

lemma hopf_normSq_zero_one (a η ζ : ℝ) :
    Complex.normSq ((hopf a η ζ).1 0 1) = Real.sin η ^ 2 := by
  have hrow := YMIRBasin.ConcreteHaar.normSq_row (hopf a η ζ)
  rw [hopf_normSq_zero_zero] at hrow; linarith [Real.sin_sq η]

private lemma continuous_sin_const_mul (k : ℝ) : Continuous (fun η : ℝ => Real.sin (k * η)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

lemma integral_cos_sq_mul_sin_two_mul :
    ∫ η in (0 : ℝ)..(Real.pi / 2), Real.cos η ^ 2 * Real.sin (2 * η) = 1 / 2 := by
  have hid : (fun η : ℝ => Real.cos η ^ 2 * Real.sin (2 * η)) =
      fun η => (1 / 2 : ℝ) * Real.sin (2 * η) + (1 / 4 : ℝ) * Real.sin (4 * η) := by
    ext η; rw [show (4 : ℝ) * η = 2 * (2 * η) by ring, Real.sin_two_mul (2 * η),
      Real.cos_two_mul η]; ring
  have hi2 : IntervalIntegrable (fun η : ℝ => (1 / 2 : ℝ) * Real.sin (2 * η)) volume 0 (Real.pi / 2) :=
    (continuous_const.mul (continuous_sin_const_mul 2)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun η : ℝ => (1 / 4 : ℝ) * Real.sin (4 * η)) volume 0 (Real.pi / 2) :=
    (continuous_const.mul (continuous_sin_const_mul 4)).intervalIntegrable _ _
  rw [hid, intervalIntegral.integral_add hi2 hi4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_two_mul_half_pi, integral_sin_four_mul_half_pi]; norm_num

lemma integral_sin_sq_mul_sin_two_mul :
    ∫ η in (0 : ℝ)..(Real.pi / 2), Real.sin η ^ 2 * Real.sin (2 * η) = 1 / 2 := by
  have hid : (fun η : ℝ => Real.sin η ^ 2 * Real.sin (2 * η)) =
      fun η => Real.sin (2 * η) - Real.cos η ^ 2 * Real.sin (2 * η) := by
    ext η; rw [Real.sin_sq]; ring
  have hi1 : IntervalIntegrable (fun η : ℝ => Real.sin (2 * η)) volume 0 (Real.pi / 2) :=
    (continuous_sin_const_mul 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun η : ℝ => Real.cos η ^ 2 * Real.sin (2 * η)) volume 0 (Real.pi / 2) :=
    ((Real.continuous_cos.pow 2).mul (continuous_sin_const_mul 2)).intervalIntegrable _ _
  rw [hid, intervalIntegral.integral_sub hi1 hi2,
    integral_sin_two_mul_half_pi, integral_cos_sq_mul_sin_two_mul]; norm_num

/-- `Gate K2` moment matching (`|U_{00}|² = 1 / 2`): `hopfIntegral` agrees with `sunHaar 2`. -/
theorem hopfIntegral_normSq_entry_zero_zero :
    hopfIntegral (fun U => Complex.normSq (U.1 0 0)) = ∫ U, Complex.normSq (U.1 0 0) ∂(sunHaar 2) :=
  (hopfIntegral_eq_eta_integral hopf_normSq_zero_zero).trans
    (integral_cos_sq_mul_sin_two_mul.trans YMIRBasin.ConcreteHaar.integral_normSq_entry_zero_zero.symm)

/-- `Gate K2` moment matching (`|U_{01}|² = 1 / 2`): `hopfIntegral` agrees with `sunHaar 2`. -/
theorem hopfIntegral_normSq_entry_zero_one :
    hopfIntegral (fun U => Complex.normSq (U.1 0 1)) = ∫ U, Complex.normSq (U.1 0 1) ∂(sunHaar 2) :=
  (hopfIntegral_eq_eta_integral hopf_normSq_zero_one).trans
    (integral_sin_sq_mul_sin_two_mul.trans (YMIRBasin.ConcreteHaar.integral_normSq_entry 0 1).symm)

/-- Unitary-gauge single-link temporal `EAV` weight under `hopfIntegral` on `η ∈ [0, π / 2]`. -/
theorem hopfIntegral_unitary_temporalPlaq_eav (b : ℝ) :
    hopfIntegral (fun U => eavWeight b (U * iPauli3 * U⁻¹ * iPauli3⁻¹)) =
      ∫ η in (0 : ℝ)..(Real.pi / 2), villain b (2 * η) * Real.sin (2 * η) := by
  have heta : ∀ a η ζ : ℝ, eavWeight b (hopf a η ζ * iPauli3 * (hopf a η ζ)⁻¹ * iPauli3⁻¹) =
      villain b (Real.arccos (Real.cos (2 * η))) := by
    intro a η ζ; unfold eavWeight classAngle; rw [unitary_temporalPlaq_halfReTr]
  rw [hopfIntegral_eq_eta_integral heta]; refine intervalIntegral.integral_congr fun η hη => ?_
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hη
  rw [Real.arccos_cos (by linarith [hη.1]) (by linarith [hη.2])]

lemma shiftSite_addSite {L : ℕ} (x z : Site3 L) (μ : Fin 3) :
    shiftSite (addSite x z) μ = addSite (shiftSite x μ) z := by
  ext i; simp only [shiftSite, addSite, Pi.add_apply, add_right_comm]

theorem shiftGGConfig_ggGaugeAct {L : ℕ} (z : Site3 L) (g : Site3 L → SUN 2) (cfg : GGConfig L) :
    shiftGGConfig z (ggGaugeAct g cfg) = ggGaugeAct (fun x => g (addSite x z)) (shiftGGConfig z cfg) := by
  refine Prod.ext (funext fun _ => ?_) (funext fun _ => rfl)
  dsimp [shiftGGConfig, ggGaugeAct]; rw [shiftSite_addSite]

lemma shiftGGConfig_continuous {L : ℕ} (z : Site3 L) : Continuous (shiftGGConfig z) := by
  unfold shiftGGConfig; refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun e => (continuous_apply (addSite e.1 z, e.2)).comp continuous_fst
  · exact continuous_pi fun x => (continuous_apply (addSite x z)).comp continuous_snd

theorem shiftObs_gauge_inv {L : ℕ} (z : Site3 L) (G : LocalGaugeInvObs)
    (g : Site3 L → SUN 2) (cfg : GGConfig L) : shiftObs z G (ggGaugeAct g cfg) = shiftObs z G cfg := by
  unfold shiftObs; rw [shiftGGConfig_ggGaugeAct, G.gauge_inv L]

lemma shiftObs_continuous {L : ℕ} (z : Site3 L) {G : LocalGaugeInvObs}
    (hG : Continuous (G.eval L)) : Continuous (shiftObs z G) := hG.comp (shiftGGConfig_continuous z)

theorem shiftObs_unitaryGGConfig {L : ℕ} (z : Site3 L) (G : LocalGaugeInvObs) (U : Link3 L → SUN 2) :
    shiftObs z G (unitaryGGConfig U) = G.eval L (unitaryGGConfig (fun e => U (addSite e.1 z, e.2))) := rfl

/-- **Unitary-Gauge Connected Correlator Reduction (closes Scope Note `(S4)`):** -/
theorem ggConn_localObs_eq_unitary (L : ℕ) [NeZero L] {b : ℝ} (hb : 0 < b)
    (F G : LocalGaugeInvObs) (hF : Continuous (F.eval L)) (hG : Continuous (G.eval L))
    (z : Site3 L) :
    ggConn L b (F.eval L) (shiftObs z G) =
      (∫ U, F.eval L (unitaryGGConfig U) * shiftObs z G (unitaryGGConfig U) *
          ggBoltzmann L b (unitaryGGConfig U) ∂(ggLinkMeasure L)) /
        (∫ U, ggBoltzmann L b (unitaryGGConfig U) ∂(ggLinkMeasure L)) -
      ((∫ U, F.eval L (unitaryGGConfig U) * ggBoltzmann L b (unitaryGGConfig U)
          ∂(ggLinkMeasure L)) / (∫ U, ggBoltzmann L b (unitaryGGConfig U) ∂(ggLinkMeasure L))) *
      ((∫ U, shiftObs z G (unitaryGGConfig U) * ggBoltzmann L b (unitaryGGConfig U)
          ∂(ggLinkMeasure L)) / (∫ U, ggBoltzmann L b (unitaryGGConfig U) ∂(ggLinkMeasure L))) := by
  unfold ggConn
  have hGs_cont : Continuous (shiftObs z G) := shiftObs_continuous z hG
  have hFG_eq := ggExpect_eq_unitary L hb (fun cfg => F.eval L cfg * shiftObs z G cfg)
    (hF.mul hGs_cont) fun g cfg => by rw [F.gauge_inv L g cfg, shiftObs_gauge_inv z G g cfg]
  rw [hFG_eq, ggExpect_eq_unitary L hb (F.eval L) hF (F.gauge_inv L),
    ggExpect_eq_unitary L hb (shiftObs z G) hGs_cont (shiftObs_gauge_inv z G)]

end YMCentre.Compactified
