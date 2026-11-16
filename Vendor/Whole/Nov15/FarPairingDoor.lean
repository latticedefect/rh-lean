-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/FarPairingDoor.lean@98c6da18 (whole file, sealed as it is; source sha256 a436f12130460f9d2a65f6656d13d2bc3621e6d909389d0b473bda7783f55595): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-15; Tom: "Go on"). The Weil form's far pairing is a dilation average of `ψ(x) − x`, and its door.
-- For smooth pieces `u` on `[0, a]`, `v` on `[0, b]`, a margin `δ > 0` and `x ≥ 1`, with `T = log x + a + δ` and
-- `w = e^{a+b+2δ}`: `weilSB u (shift T v) = x^(-1/2) · dilAvgP kap w x − τ(x)` (`weilSB_far_eq`), `kap` an explicit continuous
-- weight built from the cross-correlation and `τ` the bounded trivial-zero term. Hence the door
-- `zeta_ne_zero_of_oneSided_far`: a one-sided bound on the far pairing gives no zero of `ζ` where the weight's multiplier
-- does not vanish. Compile against `.lake/intake_build`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov15.FarPairing

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep
open scoped ArithmeticFunction

/-! ### The weight in the dilation variable -/

/-- The weight `U^(-3/2) (X′(log U − c) − X(log U − c)/2)`, with `U` clamped at `1` so that it is continuous on `ℝ`. -/
def kap (X X' : ℝ → ℝ) (c U : ℝ) : ℝ :=
  (max U 1) ^ (-(3 / 2 : ℝ)) * (X' (Real.log (max U 1) - c) - X (Real.log (max U 1) - c) / 2)

lemma continuous_kap {X X' : ℝ → ℝ} (hXc : Continuous X) (hX'c : Continuous X') (c : ℝ) :
    Continuous (kap X X' c) := by
  have hm : Continuous (fun U : ℝ => max U 1) := continuous_id.max continuous_const
  have hpos : ∀ U : ℝ, max U 1 ≠ 0 := fun U => ne_of_gt (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hl : Continuous (fun U : ℝ => Real.log (max U 1) - c) := (hm.log hpos).sub continuous_const
  exact (hm.rpow_const (fun U => Or.inl (hpos U))).mul ((hX'c.comp hl).sub ((hXc.comp hl).div_const 2))

lemma kap_of_le_one {X X' : ℝ → ℝ} {c : ℝ} (hz : ∀ r : ℝ, r ≤ -c → X r = 0 ∧ X' r = 0) {U : ℝ} (hU : U ≤ 1) :
    kap X X' c U = 0 := by
  unfold kap
  rw [max_eq_right hU, Real.log_one, zero_sub, (hz (-c) le_rfl).1, (hz (-c) le_rfl).2]
  simp

/-! ### The change of variable `t = x U` -/

/-- `∫₁^{w x} errP(t) Fk′(t) dt = x^(-1/2) · dilAvgP kap w x` for `T = log x + c`. -/
lemma integral_errP_Fk'_eq {X X' : ℝ → ℝ} (hXc : Continuous X) (hX'c : Continuous X') {c w x : ℝ}
    (hx : 1 ≤ x) (hw1 : 1 < w) (hz : ∀ r : ℝ, r ≤ -c → X r = 0 ∧ X' r = 0) :
    ∫ t in (1 : ℝ)..(w * x), errP t * Fk' X X' (Real.log x + c) t
      = x ^ (-(1 / 2 : ℝ)) * dilAvgP (kap X X' c) w x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hxi0 : (0 : ℝ) < x⁻¹ := inv_pos.mpr hx0
  -- scale
  have hscale := intervalIntegral.integral_comp_mul_left (a := x⁻¹) (b := w)
    (fun t => errP t * Fk' X X' (Real.log x + c) t) hx0.ne'
  rw [mul_inv_cancel₀ hx0.ne', smul_eq_mul] at hscale
  have hmain : ∫ t in (1 : ℝ)..(w * x), errP t * Fk' X X' (Real.log x + c) t
      = x * ∫ U in x⁻¹..w, errP (x * U) * Fk' X X' (Real.log x + c) (x * U) := by
    rw [hscale, mul_comm w x, ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul]
  -- the integrand in the variable `U`
  have hpt : ∀ U ∈ Set.uIcc x⁻¹ w, errP (x * U) * Fk' X X' (Real.log x + c) (x * U)
      = x ^ (-(3 / 2 : ℝ)) * (errP (x * U) * kap X X' c U) := by
    intro U hU
    rw [Set.uIcc_of_le (hxi.trans hw1.le)] at hU
    have hU0 : (0 : ℝ) < U := lt_of_lt_of_le hxi0 hU.1
    rcases le_or_gt U 1 with h1 | h1
    · -- both sides vanish
      have hlog : Real.log U ≤ 0 := Real.log_nonpos hU0.le h1
      have hr : Real.log (x * U) - (Real.log x + c) ≤ -c := by
        rw [Real.log_mul hx0.ne' hU0.ne']
        linarith
      unfold Fk'
      rw [(hz _ hr).1, (hz _ hr).2, kap_of_le_one hz h1]
      simp
    · unfold Fk' kap
      rw [max_eq_left h1.le, Real.mul_rpow hx0.le hU0.le, Real.log_mul hx0.ne' hU0.ne']
      have e : Real.log x + Real.log U - (Real.log x + c) = Real.log U - c := by ring
      rw [e]
      ring
  rw [hmain, intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
  -- restrict to `[1, w]`
  have hkc : Continuous (kap X X' c) := continuous_kap hXc hX'c c
  obtain ⟨Kb, hKb⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := kap X X' c) (s := Icc x⁻¹ w)
    hkc.continuousOn
  have hmeas : Measurable (fun U : ℝ => errP (x * U) * kap X X' c U) :=
    (measurable_errP.comp (measurable_const.mul measurable_id)).mul hkc.measurable
  have hbd : ∀ U ∈ Ioc x⁻¹ w, |errP (x * U) * kap X X' c U| ≤ ((x * w) ^ 2 + 1) * Kb := by
    intro U hU
    have hU0 : (0 : ℝ) < U := lt_trans hxi0 hU.1
    have hxU : (0 : ℝ) ≤ x * U := mul_nonneg hx0.le hU0.le
    have hKU : |kap X X' c U| ≤ Kb := by simpa using hKb U ⟨hU.1.le, hU.2⟩
    have hKb0 : 0 ≤ Kb := le_trans (abs_nonneg _) hKU
    rw [abs_mul]
    refine mul_le_mul ((abs_errP_le hxU).trans ?_) hKU (abs_nonneg _) (by positivity)
    have : x * U ≤ x * w := mul_le_mul_of_nonneg_left hU.2 hx0.le
    nlinarith
  have hi1 : IntervalIntegrable (fun U : ℝ => errP (x * U) * kap X X' c U) volume x⁻¹ 1 :=
    intervalIntegrable_of_bound hmeas hxi (fun U hU => hbd U ⟨hU.1, hU.2.trans hw1.le⟩)
  have hi2 : IntervalIntegrable (fun U : ℝ => errP (x * U) * kap X X' c U) volume 1 w :=
    intervalIntegrable_of_bound hmeas hw1.le (fun U hU => hbd U ⟨lt_of_le_of_lt hxi hU.1, hU.2⟩)
  have hzero : ∫ U in x⁻¹..(1 : ℝ), errP (x * U) * kap X X' c U = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun U hU => by
      rw [Set.uIcc_of_le hxi] at hU
      show errP (x * U) * kap X X' c U = 0
      rw [kap_of_le_one hz hU.2, mul_zero])]
    simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [hzero, zero_add] at hsplit
  rw [← hsplit]
  unfold dilAvgP
  have e : x * (x ^ (-(3 / 2 : ℝ)) * ∫ U in (1 : ℝ)..w, errP (x * U) * kap X X' c U)
      = (x * x ^ (-(3 / 2 : ℝ))) * ∫ U in (1 : ℝ)..w, errP (x * U) * kap X X' c U := by ring
  have e2 : x * x ^ (-(3 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
    nth_rewrite 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
    norm_num
  rw [e, e2]

/-! ### The trivial-zero term -/

/-- The trivial-zero kernel `e^{−5y/2}/(1 − e^{−2y})`. -/
def triv (y : ℝ) : ℝ := Real.exp (-(5 * y) / 2) / (1 - Real.exp (-2 * y))

lemma crossK_eq_sub (y : ℝ) : crossK y = Real.exp (y / 2) - triv y := rfl

lemma triv_bound {δ y : ℝ} (hδ : 0 < δ) (hy : δ / 2 ≤ y) :
    0 ≤ triv y ∧ triv y ≤ 1 / (1 - Real.exp (-δ)) := by
  have h1 : Real.exp (-2 * y) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-δ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-2 * y) := by linarith
  have hden' : 0 < 1 - Real.exp (-δ) := by linarith
  have hnum : Real.exp (-(5 * y) / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold triv
  refine ⟨div_nonneg (Real.exp_pos _).le hden.le, ?_⟩
  rw [div_le_div_iff₀ hden hden']
  nlinarith [Real.exp_pos (-(5 * y) / 2)]

/-- Splitting the kernel: the pole part over `[0, B]` minus the trivial-zero part over `[y₁, B]`, when `X(· − T)` vanishes
on `[0, y₁]`. -/
lemma integral_crossK_eq {X : ℝ → ℝ} (hXc : Continuous X) {T B y₁ : ℝ} (hy₁ : 0 < y₁) (hy₁B : y₁ ≤ B)
    (hz : ∀ y : ℝ, y ≤ y₁ → X (y - T) = 0) :
    ∫ y in (0 : ℝ)..B, crossK y * X (y - T)
      = (∫ y in (0 : ℝ)..B, Real.exp (y / 2) * X (y - T)) - ∫ y in y₁..B, triv y * X (y - T) := by
  have hXT : Continuous (fun y : ℝ => X (y - T)) := hXc.comp (continuous_id.sub continuous_const)
  -- zero on `[0, y₁]`
  have hzero : ∀ g : ℝ → ℝ, ∫ y in (0 : ℝ)..y₁, g y * X (y - T) = 0 := by
    intro g
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun y hy => by
      rw [Set.uIcc_of_le hy₁.le] at hy
      show g y * X (y - T) = 0
      rw [hz y hy.2, mul_zero])]
    simp
  have hint0 : ∀ g : ℝ → ℝ, IntervalIntegrable (fun y => g y * X (y - T)) volume 0 y₁ := by
    intro g
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy₁.le]
    refine (integrableOn_zero (s := Ioc (0 : ℝ) y₁)).congr_fun (fun y hy => ?_) measurableSet_Ioc
    show (0 : ℝ) = g y * X (y - T)
    rw [hz y hy.2, mul_zero]
  -- continuity on `[y₁, B]`
  have htriv : ContinuousOn triv (Icc y₁ B) := by
    unfold triv
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun y hy => ?_)
    have : Real.exp (-2 * y) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith [hy.1])
    linarith
  have hexp : Continuous (fun y : ℝ => Real.exp (y / 2) * X (y - T)) := by fun_prop
  have hiT : IntervalIntegrable (fun y => triv y * X (y - T)) volume y₁ B :=
    (htriv.mul hXT.continuousOn).intervalIntegrable_of_Icc hy₁B
  have hiE : IntervalIntegrable (fun y => Real.exp (y / 2) * X (y - T)) volume y₁ B :=
    hexp.intervalIntegrable _ _
  have hiK : IntervalIntegrable (fun y => crossK y * X (y - T)) volume y₁ B := by
    have h : (fun y => crossK y * X (y - T))
        = fun y => Real.exp (y / 2) * X (y - T) - triv y * X (y - T) := by
      funext y
      rw [crossK_eq_sub]
      ring
    rw [h]
    exact hiE.sub hiT
  have hK := intervalIntegral.integral_add_adjacent_intervals (hint0 crossK) hiK
  have hE := intervalIntegral.integral_add_adjacent_intervals (hint0 fun y => Real.exp (y / 2)) hiE
  rw [hzero, zero_add] at hK hE
  rw [← hK, ← hE, ← intervalIntegral.integral_sub hiE hiT]
  refine intervalIntegral.integral_congr (fun y _ => ?_)
  show crossK y * X (y - T) = Real.exp (y / 2) * X (y - T) - triv y * X (y - T)
  rw [crossK_eq_sub]
  ring

/-! ### The far pairing as a dilation average -/

/-- **The far pairing is a dilation average of `ψ(x) − x`.** For pieces `u` on `[0, a]`, `v` on `[0, b]`, a margin `δ > 0`
and `x ≥ 1`, with `T = log x + a + δ`, `w = e^{a+b+2δ}`, `X = crossCorr u v`:
`weilSB u (shift T v) = x^(-1/2) · dilAvgP kap w x − ∫ triv · X(· − T)`.
Proof path: `weilSB_of_disjoint_kernel`, the Abel bridge, and the change of variable `t = x U`. -/
theorem weilSB_far_eq {a b δ : ℝ} {u v : ℝ → ℝ} (hu : IsBump 0 a u) (hv : IsBump 0 b v) (ha : 0 < a)
    (hb : 0 < b) (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    weilSB u (shift (Real.log x + (a + δ)) v)
      = x ^ (-(1 / 2 : ℝ))
          * dilAvgP (kap (crossCorr u v) (crossCorr u (deriv v)) (a + δ)) (Real.exp (a + b + 2 * δ)) x
        - ∫ y in (Real.log x + δ / 2)..(Real.log x + (a + b + 2 * δ)),
            triv y * crossCorr u v (y - (Real.log x + (a + δ))) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  set T : ℝ := Real.log x + (a + δ) with hT
  set w : ℝ := Real.exp (a + b + 2 * δ) with hw
  set B : ℝ := Real.log x + (a + b + 2 * δ) with hB
  set X : ℝ → ℝ := crossCorr u v with hXdef
  set X' : ℝ → ℝ := crossCorr u (deriv v) with hX'def
  have hw1 : 1 < w := by rw [hw, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hw0 : 0 < w := by linarith
  have hD0 : 0 < w * x := mul_pos hw0 hx0
  have h1D : 1 ≤ w * x := by nlinarith
  have hlogD : Real.log (w * x) = B := by
    rw [Real.log_mul hw0.ne' hx0.ne', hw, Real.log_exp, hB]
    ring
  have hexpB : Real.exp B = w * x := by rw [← hlogD, Real.exp_log hD0]
  -- regularity and supports of the cross-correlation
  have hv1 : ContDiff ℝ 1 v := hv.smooth.of_le (by exact_mod_cast le_top)
  have hdv := isBump_deriv hv
  have hXd : ∀ r : ℝ, HasDerivAt X (X' r) r := fun r =>
    hasDerivAt_crossCorr hu.continuous hu.hasCompactSupport hv1 hv.hasCompactSupport r
  have hXc : Continuous X := continuous_crossCorr hu.continuous hu.hasCompactSupport hv1 hv.hasCompactSupport
  have hX'c : Continuous X' :=
    continuous_crossCorr_deriv hu.continuous hu.hasCompactSupport (contDiff_one_deriv_of_smooth hv.smooth)
      hv.hasCompactSupport
  have hXl : ∀ r : ℝ, r < -a → X r = 0 := fun r hr => crossCorr_zero_left hu hv hr
  have hXr : ∀ r : ℝ, b < r → X r = 0 := fun r hr => crossCorr_zero_right hu hv hr
  have hX'l : ∀ r : ℝ, r < -a → X' r = 0 := fun r hr => crossCorr_zero_left hu hdv hr
  have hz : ∀ r : ℝ, r ≤ -(a + δ) → X r = 0 ∧ X' r = 0 := fun r hr =>
    ⟨hXl r (by linarith), hX'l r (by linarith)⟩
  -- the kernel formula on `[0, B]`
  have hvT : IsBump T B (shift T v) := (hv.shift T).mono (by linarith) (by rw [hB, hT]; linarith)
  have hker := weilSB_of_disjoint_kernel hu hvT ha.le (by rw [hB, hT]; linarith) (by rw [hT]; linarith)
  simp only [crossCorr_shift, sub_zero] at hker
  -- primes
  have hprimes := tsum_primes_eq X T hD0 (fun r hr => hXr r (by rw [hlogD, hB, hT] at hr; linarith))
  -- pole
  have hpole := integral_pole_eq hXc T B
  rw [hexpB] at hpole
  -- the kernel split
  have hy₁ : 0 < Real.log x + δ / 2 := by linarith
  have hsplit := integral_crossK_eq hXc (T := T) (B := B) hy₁ (by rw [hB]; linarith)
    (fun y hy => hXl _ (by rw [hT]; linarith))
  -- the bridge
  have hbridge := sum_vonMangoldt_sub_integral_of_hasDerivAt (Fk X T) (Fk' X X' T) h1D
    (fun t ht => hasDerivAt_Fk hXd T (lt_of_lt_of_le one_pos ht.1))
    ((continuousOn_Fk' hXc hX'c T).mono (fun t ht => lt_of_lt_of_le one_pos ht.1))
    (measurable_Fk' hXc hX'c T)
    (by
      unfold Fk
      rw [Real.log_one, zero_sub, hXl _ (by rw [hT]; linarith), mul_zero])
    (by
      unfold Fk
      rw [hlogD, hXr _ (by rw [hB, hT]; linarith), mul_zero])
  -- the change of variable
  have hcv := integral_errP_Fk'_eq hXc hX'c (c := a + δ) (w := w) hx hw1 hz
  rw [hker, hsplit, hpole, hprimes, ← hcv]
  linarith [hbridge]

/-- **The trivial-zero term is bounded**, uniformly in `x ≥ 1`. -/
theorem abs_tau_le {a b δ : ℝ} {X : ℝ → ℝ} (hδ : 0 < δ) (hab : 0 ≤ a + b) {Mx : ℝ} (hM : ∀ r : ℝ, |X r| ≤ Mx)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    |∫ y in (Real.log x + δ / 2)..(Real.log x + (a + b + 2 * δ)), triv y * X (y - T)|
      ≤ Mx / (1 - Real.exp (-δ)) * (a + b + 3 * δ / 2) := by
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hle : Real.log x + δ / 2 ≤ Real.log x + (a + b + 2 * δ) := by linarith
  have hden : 0 < 1 - Real.exp (-δ) := by
    have : Real.exp (-δ) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hM0 : 0 ≤ Mx := le_trans (abs_nonneg _) (hM 0)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := Real.log x + δ / 2) (b := Real.log x + (a + b + 2 * δ))
    (f := fun y => triv y * X (y - T)) (C := Mx / (1 - Real.exp (-δ))) (fun y hy => by
      rw [Set.uIoc_of_le hle] at hy
      have ht := triv_bound hδ (y := y) (by linarith [hy.1])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
      calc triv y * |X (y - T)| ≤ 1 / (1 - Real.exp (-δ)) * Mx :=
            mul_le_mul ht.2 (hM _) (abs_nonneg _) (by positivity)
        _ = Mx / (1 - Real.exp (-δ)) := by ring)
  rw [Real.norm_eq_abs] at h
  have habs : |Real.log x + (a + b + 2 * δ) - (Real.log x + δ / 2)| = a + b + 3 * δ / 2 := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [habs] at h
  exact h

/-! ### The door for the far pairing -/

/-- Arithmetic of the transfer: from `W = x^(-1/2) A − τ`, `|τ| ≤ Cτ` and `σ W ≤ C x^e` to `σ A ≤ (C + Cτ) x^(1/2+e)`. -/
lemma oneSided_transfer {σ A W τ C Cτ x e : ℝ} (hσ : |σ| = 1) (hx : 1 ≤ x) (he : 0 ≤ e) (hCτ : 0 ≤ Cτ)
    (heq : W = x ^ (-(1 / 2 : ℝ)) * A - τ) (hτ : |τ| ≤ Cτ) (hW : σ * W ≤ C * x ^ e) :
    σ * A ≤ (C + Cτ) * x ^ (1 / 2 + e) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hsq : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hA : A = x ^ (1 / 2 : ℝ) * (W + τ) := by
    have h1 : x ^ (-(1 / 2 : ℝ)) * A = W + τ := by linarith
    calc A = (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * A := by rw [hsq, one_mul]
      _ = x ^ (1 / 2 : ℝ) * (x ^ (-(1 / 2 : ℝ)) * A) := by ring
      _ = x ^ (1 / 2 : ℝ) * (W + τ) := by rw [h1]
  have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx he
  have hστ : σ * τ ≤ Cτ := (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact hτ)
  have hp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h2 : C * x ^ e + Cτ ≤ (C + Cτ) * x ^ e := by
    have := mul_le_mul_of_nonneg_left hxe hCτ
    linarith
  calc σ * A = x ^ (1 / 2 : ℝ) * (σ * W + σ * τ) := by rw [hA]; ring
    _ ≤ x ^ (1 / 2 : ℝ) * (C * x ^ e + Cτ) := mul_le_mul_of_nonneg_left (add_le_add hW hστ) hp.le
    _ ≤ x ^ (1 / 2 : ℝ) * ((C + Cτ) * x ^ e) := mul_le_mul_of_nonneg_left h2 hp.le
    _ = (C + Cτ) * x ^ (1 / 2 + e) := by rw [Real.rpow_add hx0]; ring

/-- **The door for the Weil form's far pairing.** For smooth pieces `u` on `[0, a]` and `v` on `[0, b]`, a margin `δ > 0`
with `a + b + 2δ < log 2`, one sign `σ` and one exponent `e > 0`: if
`σ · weilSB u (v translated by log x + a + δ) ≤ C · x^e` for all large `x`, then `ζ(s) ≠ 0` at every `s` with
`Re s > ½ + e` where the multiplier of the pair does not vanish.
Proof path: positivity of the Weil form on two-piece functions bounds the far pairing from one side; this is the step from
that one-sided bound to a zero-free region, with no explicit formula (Seth Schultz's V305 for the Weil form's own reader). -/
theorem zeta_ne_zero_of_oneSided_far {a b δ : ℝ} {u v : ℝ → ℝ} (hu : IsBump 0 a u) (hv : IsBump 0 b v)
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hlen : a + b + 2 * δ < Real.log 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * weilSB u (shift (Real.log x + (a + δ)) v) ≤ C * x ^ e)
    (s : ℂ) (hs : 1 / 2 + e < s.re)
    (hK : dilMult (kap (crossCorr u v) (crossCorr u (deriv v)) (a + δ)) (Real.exp (a + b + 2 * δ)) s ≠ 0) :
    riemannZeta s ≠ 0 := by
  have hw1 : 1 < Real.exp (a + b + 2 * δ) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hw2 : Real.exp (a + b + 2 * δ) < 2 := by
    have h := Real.exp_lt_exp.mpr hlen
    rwa [Real.exp_log two_pos] at h
  have hv1 : ContDiff ℝ 1 v := hv.smooth.of_le (by exact_mod_cast le_top)
  have hXc : Continuous (crossCorr u v) :=
    continuous_crossCorr hu.continuous hu.hasCompactSupport hv1 hv.hasCompactSupport
  have hX'c : Continuous (crossCorr u (deriv v)) :=
    continuous_crossCorr_deriv hu.continuous hu.hasCompactSupport (contDiff_one_deriv_of_smooth hv.smooth)
      hv.hasCompactSupport
  have hcs : HasCompactSupport (crossCorr u v) :=
    HasCompactSupport.intro (isCompact_Icc (a := -a) (b := b)) (fun r hr => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
      rcases hr with hr | hr
      · exact crossCorr_zero_left hu hv hr
      · exact crossCorr_zero_right hu hv hr)
  obtain ⟨Mx, hMx⟩ := hXc.bounded_above_of_compact_support hcs
  have hM : ∀ r : ℝ, |crossCorr u v r| ≤ Mx := fun r => by simpa using hMx r
  have hM0 : 0 ≤ Mx := le_trans (abs_nonneg _) (hM 0)
  have hden : 0 < 1 - Real.exp (-δ) := by
    have : Real.exp (-δ) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  obtain ⟨C, X0, hC⟩ := hbound
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  refine zeta_ne_zero_of_oneSided_dilAvgP _ (continuous_kap hXc hX'c (a + δ)) _ hw1 hw2 σ hσ e he
    ⟨C + Mx / (1 - Real.exp (-δ)) * (a + b + 3 * δ / 2), max X0 1, fun x hx => ?_⟩ s hs hK
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hX0 : X0 ≤ x := le_trans (le_max_left _ _) hx
  exact oneSided_transfer habsσ hx1 he.le (by positivity) (weilSB_far_eq hu hv ha hb hδ hx1)
    (abs_tau_le hδ (by linarith) hM hx1 _) (hC x hX0)

end RH.OneSided

#print axioms RH.OneSided.integral_errP_Fk'_eq
#print axioms RH.OneSided.integral_crossK_eq
#print axioms RH.OneSided.weilSB_far_eq
#print axioms RH.OneSided.abs_tau_le
#print axioms RH.OneSided.zeta_ne_zero_of_oneSided_far
