import OAI.Bridge.PhotonLevelsRH

/-!
# `LevelContinuation` for the constructed photon levels (2026-10-22)

`TailOpenAI.LevelContinuation levels`: `R_k − L(η₀)` continues to `D_k`, analytic on `0 < Re s < 4`, with `D_k → 0`
locally uniformly. By `PhotonLevel.R_sub_L_eq`,
`D(s) = (Δ(s)/6 − λ^{−s} E(s) − λ^{s−2} E(2 − s)) / (X^s Γ(s))`, `E = farTail (1/λ)`.

* **Holomorphy** (`Δ_differentiable`, `farTail_differentiable`): `Δ` and `E` are Mellin transforms of exponentially
  decaying functions on `(1, ∞)` (`CMStrip.ThetaAux.tail_mellin`), hence entire; `X^s Γ(s)` is analytic and nonzero on
  `Re s > 0`.
* **Bounds on `0 < Re s < 4`** (`norm_Δ_le4`, `norm_farTail_le_neg`): the existing `norm_Δ_le` and `norm_farTail_le_any`
  with the exponent ranges widened.
* **Convergence** (`D_tendsto`): for the levels `photonLevels` (`q_k = 3(k+1)`, `N_k = k + 1`, `C = 576`), every error
  term is `x^p e^{−b x}` with `x = √(k+1) → ∞`.
* `levelContinuation_photonLevels` (**proved**), and `riemannHypothesis_of_photonLevels_strip_only`: RH from the strip tail
  clause alone.
-/

namespace OAI

noncomputable section
open Filter Topology Complex Set MeasureTheory Asymptotics
open scoped Real

namespace Bridge.PhotonContinuation
open SevenEighths SevenEighths.HeckeFamily Bridge.CMStrip Bridge.CMStrip.ThetaAux Bridge.PhotonEta0
  Bridge.PhotonLevels Bridge.PhotonLevelCM Bridge.PhotonFrontAny Bridge.PhotonLevelBound Bridge.TailOpenAI
  Bridge.Hurwitz

/-! ## Holomorphy -/

/-- `tail_mellin` with measurability in place of continuity. -/
lemma tail_mellin_meas {f : ℝ → ℂ} {C ρ : ℝ} (hρ : 0 < ρ)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 1)))
    (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-ρ * t)) (s : ℂ) :
    DifferentiableAt ℂ (mellin (indicator (Ioi 1) f)) s := by
  have hint : IntegrableOn f (Ioi 1) := by
    refine Integrable.mono' (g := fun t => C * Real.exp (-ρ * t)) ?_ hm ?_
    · exact (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul C
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun t ht => hf t (le_of_lt ht))
  have hloc : LocallyIntegrableOn (indicator (Ioi 1) f) (Ioi 0) := by
    have : Integrable (indicator (Ioi 1) f) := (integrable_indicator_iff measurableSet_Ioi).mpr hint
    exact this.locallyIntegrable.locallyIntegrableOn _
  have htop : (indicator (Ioi 1) f) =O[Filter.atTop] fun t => Real.exp (-ρ * t) := by
    refine IsBigO.of_bound |C| ?_
    filter_upwards [Filter.eventually_gt_atTop 1] with t ht
    rw [indicator_of_mem (mem_Ioi.mpr ht), Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖f t‖ ≤ C * Real.exp (-ρ * t) := hf t ht.le
      _ ≤ |C| * Real.exp (-ρ * t) := by gcongr; exact le_abs_self C
  have hbot : (indicator (Ioi 1) f) =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ => t ^ (-(s.re - 1))) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [indicator_of_notMem (by simpa using ht.2.le)]
    simp
  exact mellin_differentiableAt_of_isBigO_rpow_exp hρ hloc htop hbot (by linarith)

/-- The window-tail coefficients `S − 6b`. -/
def dcoef {T : PhotonTarget} (P : PhotonLevel T) (n : ℕ) : ℂ := P.S n - 6 * T.b n

lemma dcoef_bound {T : PhotonTarget} (P : PhotonLevel T) (n : ℕ) : ‖dcoef P n‖ ≤ P.C * (n : ℝ) ^ 2 :=
  P.diff_bound n

/-- **The window tail is entire.** -/
theorem Δ_differentiable {T : PhotonTarget} (P : PhotonLevel T) (hC : 0 ≤ P.C) : Differentiable ℂ P.Δ := by
  have hq := P.q_pos
  have hcont := Aux.continuousOn_theta_Ici hq zero_lt_one hC (dcoef_bound P)
  have hdec : ∀ t : ℝ, 1 ≤ t → ‖theta (dcoef P) P.q t‖ ≤
      Aux.decayConst P.C P.q * Real.exp (-(1 / scale P.q) * t) :=
    fun t ht => Aux.norm_theta_le_exp hq hC (dcoef_bound P) ht
  have hρ : 0 < 1 / scale P.q := by have := scale_pos hq; positivity
  have hm := (tail_mellin hρ hcont hdec).2
  have hint := fun w => integrableOn_tail hρ hcont hdec w
  have heq : P.Δ = fun s => mellin (indicator (Ioi 1) (theta (dcoef P) P.q)) s +
      mellin (indicator (Ioi 1) (theta (dcoef P) P.q)) (2 - s) := by
    funext s
    rw [mellin_indicator_Ioi_one, mellin_indicator_Ioi_one, ← integral_add (hint s) (hint (2 - s))]
    unfold PhotonLevel.Δ
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [show theta (dcoef P) P.q t = theta (fun n => P.S n - 6 * T.b n) P.q t from rfl,
      show (2 : ℂ) - s - 1 = 1 - s by ring]
    ring
  rw [heq]
  intro s
  exact (hm s).add ((hm (2 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id))

/-- The far tail as a Mellin transform. -/
theorem farTail_eq_mellin (T : PhotonTarget) {a : ℝ} (ha : 1 ≤ a) (s : ℂ) :
    T.farTail a s = mellin (indicator (Ioi 1) (indicator (Ioi a) fun v => theta T.b T.Q v - T.b 0)) (1 - s) := by
  rw [mellin_indicator_Ioi_one]
  unfold PhotonTarget.farTail
  have e : ∀ t : ℝ, (t : ℂ) ^ (1 - s - 1) * indicator (Ioi a) (fun v => theta T.b T.Q v - T.b 0) t =
      indicator (Ioi a) (fun v => (theta T.b T.Q v - T.b 0) * (v : ℂ) ^ (-s)) t := fun t => by
    by_cases ht : t ∈ Ioi a
    · rw [indicator_of_mem ht, indicator_of_mem ht, show (1 : ℂ) - s - 1 = -s by ring, mul_comm]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi]
  have hset : Ioi (1 : ℝ) ∩ Ioi a = Ioi a := by
    ext t
    simp only [mem_inter_iff, mem_Ioi]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  rw [hset]

/-- **The far tail is entire.** -/
theorem farTail_differentiable (T : PhotonTarget) {a : ℝ} (ha : 1 ≤ a) : Differentiable ℂ (T.farTail a) := by
  have hQ := T.Q_pos
  have hρ : 0 < 1 / scale T.Q := by have := scale_pos hQ; positivity
  have hm : AEStronglyMeasurable (indicator (Ioi a) fun v => theta T.b T.Q v - T.b 0)
      (volume.restrict (Ioi 1)) :=
    (((T.continuousOn_theta_sub hQ zero_lt_one).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi).indicator measurableSet_Ioi
  have hb : ∀ t : ℝ, 1 ≤ t → ‖indicator (Ioi a) (fun v => theta T.b T.Q v - T.b 0) t‖ ≤
      Aux.decayConst T.B' T.Q * Real.exp (-(1 / scale T.Q) * t) := fun t ht => by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    have := norm_farTail_integrand_le_any T ht (s := 0) (by simp)
    simpa using this
  have heq : T.farTail a = fun s =>
      mellin (indicator (Ioi 1) (indicator (Ioi a) fun v => theta T.b T.Q v - T.b 0)) (1 - s) :=
    funext (farTail_eq_mellin T ha)
  rw [heq]
  intro s
  exact (tail_mellin_meas hρ hm hb (1 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id)

/-! ## Bounds on `0 < Re s < 4` -/

/-- `norm_Δ_le` with the exponent range widened to `0 ≤ Re s ≤ 4`. -/
theorem norm_Δ_le4 {T : PhotonTarget} (P : PhotonLevel T) (hXq : 1 ≤ scale P.q) (hC : 0 ≤ P.C)
    (hy : scale P.q ≤ P.N) {s : ℂ} (hs0 : 0 ≤ s.re) (hs4 : s.re ≤ 4) :
    ‖P.Δ s‖ ≤ 2 * (160 * P.C * scale P.q ^ 3 * Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 3) := by
  have hq := P.q_pos
  have hN1 : 1 ≤ P.N := P.N_pos
  have hbN : ∀ n, n < P.N → (fun n => P.S n - 6 * T.b n) n = 0 := fun n hn => by
    simp only [P.window n hn, sub_self]
  have hb : ∀ n, ‖(fun n => P.S n - 6 * T.b n) n‖ ≤ P.C * (n : ℝ) ^ 2 := fun n => P.diff_bound n
  have hw1 : (s - 1).re ≤ 3 := by simp; linarith
  have hw2 : (1 - s).re ≤ 3 := by simp; linarith
  have hm : (-1 : ℝ) < 3 := by norm_num
  have hi1 := integrableOn_theta_cpow hq hXq hC hN1 hbN hb hw1 hm
  have hi2 := integrableOn_theta_cpow hq hXq hC hN1 hbN hb hw2 hm
  have h1 := norm_integral_theta_le hq hXq hC hbN hb hy hw1 hm
  have h2 := norm_integral_theta_le hq hXq hC hbN hb hy hw2 hm
  unfold PhotonLevel.Δ
  simp only [mul_add]
  rw [integral_add hi1 hi2]
  refine (norm_add_le _ _).trans ?_
  unfold tailConst
  linarith

/-- The far tail for `Re w ≥ −2`. -/
theorem norm_farTail_le_neg (T : PhotonTarget) {a : ℝ} (ha : 1 ≤ a) {w : ℂ} (hw : -2 ≤ w.re) :
    ‖T.farTail a w‖ ≤ 16 * scale T.Q ^ 3 * Aux.decayConst T.B' T.Q * Real.exp (-(a / (2 * scale T.Q))) := by
  set X := scale T.Q with hX
  have hX0 : 0 < X := scale_pos T.Q_pos
  have hK0 : 0 ≤ Aux.decayConst T.B' T.Q := decayConst_nonneg (B'_nonneg T)
  have hint : ∀ v : ℝ, 1 ≤ v → ‖(theta T.b T.Q v - T.b 0) * (v : ℂ) ^ (-w)‖ ≤
      8 * X ^ 2 * Aux.decayConst T.B' T.Q * Real.exp (-(1 / (2 * X)) * v) := by
    intro v hv
    have hv0 : 0 < v := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
    have h1 := norm_farTail_integrand_le_any T hv (s := 0) (by simp)
    simp only [neg_zero, Complex.cpow_zero, mul_one] at h1
    have h2 : v ^ (-w).re ≤ v ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hv (by simp; linarith)
    have hx : 0 ≤ v / (2 * X) := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg hx
    have hv2 : v ^ (2 : ℝ) ≤ 8 * X ^ 2 * Real.exp (v / (2 * X)) := by
      rw [Real.rpow_two]
      have e : (v / (2 * X)) ^ 2 = v ^ 2 / (4 * X ^ 2) := by field_simp; ring
      have : v ^ 2 / (4 * X ^ 2) / 2 ≤ Real.exp (v / (2 * X)) := by rw [← e]; nlinarith [hx]
      rw [div_div, div_le_iff₀ (by positivity)] at this
      linarith
    have hexp : Real.exp (v / (2 * X)) * Real.exp (-(1 / X) * v) = Real.exp (-(1 / (2 * X)) * v) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    calc ‖theta T.b T.Q v - T.b 0‖ * v ^ (-w).re
        ≤ (Aux.decayConst T.B' T.Q * Real.exp (-(1 / X) * v)) * (8 * X ^ 2 * Real.exp (v / (2 * X))) :=
          mul_le_mul h1 (h2.trans hv2) (Real.rpow_nonneg hv0.le _) (by positivity)
      _ = 8 * X ^ 2 * Aux.decayConst T.B' T.Q * Real.exp (-(1 / (2 * X)) * v) := by
          rw [← hexp]; ring
  have hc : -(1 / (2 * X)) < 0 := neg_lt_zero.mpr (by positivity)
  have hg := (integrableOn_exp_mul_Ioi hc a).const_mul (8 * X ^ 2 * Aux.decayConst T.B' T.Q)
  unfold PhotonTarget.farTail
  refine (norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun v hv => hint v (ha.trans (le_of_lt hv))))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi hc a]
  have e : -(1 / (2 * X)) * a = -(a / (2 * X)) := by ring
  rw [e]
  field_simp
  ring

/-! ## The continuation `D` -/

/-- **The continuation** `D = (Δ/6 − λ^{−s} E(s) − λ^{s−2} E(2 − s)) / (X^s Γ(s))`. -/
def D {T : PhotonTarget} (P : PhotonLevel T) (s : ℂ) : ℂ :=
  (P.Δ s / 6 - ((P.lam : ℝ) : ℂ) ^ (-s) * T.farTail (1 / P.lam) s -
      ((P.lam : ℝ) : ℂ) ^ (s - 2) * T.farTail (1 / P.lam) (2 - s)) /
    (((scale P.q : ℝ) : ℂ) ^ s * Complex.Gamma s)

/-- **`R = L(η₀) + D`** on `Re s > 0`, `s ≠ 1, 2`. -/
theorem R_eq_L_add_D (P : PhotonLevel photonTargetEta0) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (h2 : s ≠ 2) :
    P.R s = LFunction η₀ s + D P s := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs
  have h := P.R_sub_L_eq h0 h1 h2 hΓ
  rw [photonTarget_eta0_L h0 h1] at h
  unfold D
  rw [← h]
  ring

theorem gamma_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gamma s :=
  Complex.differentiableAt_Gamma s fun m hm => by
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

/-- **`D` is analytic on `Re s > 0`.** -/
theorem D_differentiableOn {T : PhotonTarget} (P : PhotonLevel T) (hC : 0 ≤ P.C) :
    DifferentiableOn ℂ (D P) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hl0 := lam_pos P
  have ha : 1 ≤ 1 / P.lam := by rw [le_div_iff₀ hl0, one_mul]; exact lam_le_one P
  have hX0 := scale_pos P.q_pos
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs'
  have hlam : ((P.lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
  have hXc : ((scale P.q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have hE := farTail_differentiable T ha
  have hnum : DifferentiableAt ℂ (fun s => P.Δ s / 6 - ((P.lam : ℝ) : ℂ) ^ (-s) * T.farTail (1 / P.lam) s -
      ((P.lam : ℝ) : ℂ) ^ (s - 2) * T.farTail (1 / P.lam) (2 - s)) s :=
    (((Δ_differentiable P hC s).div_const 6).sub
      ((differentiableAt_id.neg.const_cpow (Or.inl hlam)).mul (hE s))).sub
      (((differentiableAt_id.sub_const 2).const_cpow (Or.inl hlam)).mul
        ((hE (2 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id)))
  have hden : DifferentiableAt ℂ (fun s => ((scale P.q : ℝ) : ℂ) ^ s * Complex.Gamma s) s :=
    (differentiableAt_id.const_cpow (Or.inl hXc)).mul (gamma_diff hs')
  have hden0 : ((scale P.q : ℝ) : ℂ) ^ s * Complex.Gamma s ≠ 0 :=
    mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto) hΓ
  exact (hnum.div hden hden0).differentiableWithinAt

/-- The error of `D` at a level. -/
def errD {T : PhotonTarget} (P : PhotonLevel T) : ℝ :=
  2 * (160 * P.C * scale P.q ^ 3 * Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 3) / 6 +
    (P.q / T.Q) ^ 2 * (tailKA T * Real.exp (-(Real.sqrt (P.q / T.Q) / scale T.Q))) +
    (P.q / T.Q) * (16 * scale T.Q ^ 3 * Aux.decayConst T.B' T.Q *
      Real.exp (-(Real.sqrt (P.q / T.Q) / (2 * scale T.Q))))

theorem lam_neg_four {T : PhotonTarget} (P : PhotonLevel T) : P.lam ^ (-(4 : ℝ)) = (P.q / T.Q) ^ 2 := by
  have h2 : P.lam ^ (-(2 : ℝ)) = P.q / T.Q := by
    unfold PhotonLevel.lam
    rw [Real.rpow_neg (Real.sqrt_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.sq_sqrt (div_pos T.Q_pos P.q_pos).le, inv_div]
  rw [show -(4 : ℝ) = -(2 : ℝ) * 2 by norm_num, Real.rpow_mul (lam_pos P).le, h2,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **The pointwise bound** `‖D(s)‖ ≤ ‖1/Γ(s)‖ · errD` on `0 < Re s < 4`. -/
theorem norm_D_le {T : PhotonTarget} (P : PhotonLevel T) (hXq : 1 ≤ scale P.q) (hC : 0 ≤ P.C)
    (hy : scale P.q ≤ P.N) {s : ℂ} (hs0 : 0 < s.re) (hs4 : s.re < 4) {G : ℝ}
    (hG : ‖(Complex.Gamma s)⁻¹‖ ≤ G) : ‖D P s‖ ≤ G * errD P := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hl0 := lam_pos P
  have hl1 := lam_le_one P
  have ha : 1 ≤ 1 / P.lam := by rw [le_div_iff₀ hl0, one_mul]; exact hl1
  have hX0 : 0 < scale P.q := by linarith
  set W := 2 * (160 * P.C * scale P.q ^ 3 * Real.exp (-((P.N : ℝ) / (4 * scale P.q))) * tailConst 3) with hW
  set Ef1 := tailKA T * Real.exp (-(Real.sqrt (P.q / T.Q) / scale T.Q)) with hEf1
  set Ef2 := 16 * scale T.Q ^ 3 * Aux.decayConst T.B' T.Q *
    Real.exp (-(Real.sqrt (P.q / T.Q) / (2 * scale T.Q))) with hEf2
  have hΔ := norm_Δ_le4 P hXq hC hy hs0.le hs4.le
  have hE1 : ‖T.farTail (1 / P.lam) s‖ ≤ Ef1 := by
    rw [hEf1, ← one_div_lam P]; exact norm_farTail_le_any T ha hs0.le
  have hE2 : ‖T.farTail (1 / P.lam) (2 - s)‖ ≤ Ef2 := by
    rw [hEf2, ← one_div_lam P]
    exact norm_farTail_le_neg T ha (by simp; linarith)
  have hqQ : 0 ≤ P.q / T.Q := div_nonneg P.q_pos.le T.Q_pos.le
  have hla : ‖((P.lam : ℝ) : ℂ) ^ (-s)‖ ≤ (P.q / T.Q) ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hl0, ← lam_neg_four P]
    exact Real.rpow_le_rpow_of_exponent_ge hl0 hl1 (by simp; linarith)
  have hlb : ‖((P.lam : ℝ) : ℂ) ^ (s - 2)‖ ≤ P.q / T.Q := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hl0]
    exact lam_rpow_le P (by simp; linarith)
  have hnum : ‖P.Δ s / 6 - ((P.lam : ℝ) : ℂ) ^ (-s) * T.farTail (1 / P.lam) s -
      ((P.lam : ℝ) : ℂ) ^ (s - 2) * T.farTail (1 / P.lam) (2 - s)‖ ≤
      W / 6 + (P.q / T.Q) ^ 2 * Ef1 + (P.q / T.Q) * Ef2 := by
    have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
    calc _ ≤ ‖P.Δ s / 6‖ + ‖((P.lam : ℝ) : ℂ) ^ (-s) * T.farTail (1 / P.lam) s‖ +
          ‖((P.lam : ℝ) : ℂ) ^ (s - 2) * T.farTail (1 / P.lam) (2 - s)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ W / 6 + (P.q / T.Q) ^ 2 * Ef1 + (P.q / T.Q) * Ef2 := by
          rw [norm_div, norm_mul, norm_mul, h6]
          gcongr
  have hXs : 1 ≤ ‖((scale P.q : ℝ) : ℂ) ^ s‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]; exact Real.one_le_rpow hXq hs0.le
  have hΓn : ‖Complex.Gamma s‖⁻¹ ≤ G := by rwa [norm_inv] at hG
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  unfold D errD
  rw [norm_div, norm_mul, div_eq_mul_inv, mul_inv]
  calc _ ≤ (W / 6 + (P.q / T.Q) ^ 2 * Ef1 + (P.q / T.Q) * Ef2) * (1 * G) := by
        apply mul_le_mul hnum _ (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)))
          ((norm_nonneg _).trans hnum)
        exact mul_le_mul (inv_le_one_of_one_le₀ hXs) hΓn (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
    _ = _ := by ring

/-! ## Convergence for the constructed levels -/

/-- `x_k = √(k + 1) → ∞`. -/
theorem tendsto_xk : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem tendsto_xpow (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1) ^ n * Real.exp (-b * Real.sqrt ((k : ℝ) + 1)))
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) b hb).comp tendsto_xk
  refine h.congr fun k => ?_
  simp only [Function.comp, Real.rpow_natCast]

theorem levels_q (k : ℕ) : (photonLevels k).q = 3 * ((k : ℝ) + 1) := by
  show (3 : ℝ) * ((k + 1 : ℕ) : ℝ) = _
  push_cast; ring

theorem levels_N (k : ℕ) : ((photonLevels k).N : ℝ) = (k : ℝ) + 1 := by
  show ((k + 1 : ℕ) : ℝ) = _
  push_cast; ring

theorem levels_C (k : ℕ) : (photonLevels k).C = 576 := rfl

theorem qQ (k : ℕ) : (photonLevels k).q / photonTargetEta0.Q = (k : ℝ) + 1 := by
  rw [levels_q]
  show 3 * ((k : ℝ) + 1) / 3 = _
  ring

theorem xk_sq (k : ℕ) : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)

theorem scale_levels (k : ℕ) :
    scale (photonLevels k).q = Real.sqrt 3 * Real.sqrt ((k : ℝ) + 1) / (2 * π) := by
  unfold scale
  rw [levels_q, Real.sqrt_mul (by norm_num)]

/-- **The error of `D` tends to `0` along the constructed levels.** -/
theorem errD_tendsto : Tendsto (fun k => errD (photonLevels k)) atTop (𝓝 0) := by
  have hX3 : 0 < scale photonTargetEta0.Q := scale_pos photonTargetEta0.Q_pos
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hb1 : 0 < π / (2 * Real.sqrt 3) := by positivity
  have h1 := (tendsto_xpow 3 hb1).const_mul
    (2 * (160 * 576 * (Real.sqrt 3 / (2 * π)) ^ 3 * tailConst 3) / 6)
  have h2 := (tendsto_xpow 4 (b := 1 / scale photonTargetEta0.Q) (by positivity)).const_mul
    (tailKA photonTargetEta0)
  have h3 := (tendsto_xpow 2 (b := 1 / (2 * scale photonTargetEta0.Q)) (by positivity)).const_mul
    (16 * scale photonTargetEta0.Q ^ 3 * Aux.decayConst photonTargetEta0.B' photonTargetEta0.Q)
  have h := (h1.add h2).add h3
  simp only [mul_zero, add_zero] at h
  refine h.congr fun k => ?_
  set x := Real.sqrt ((k : ℝ) + 1) with hxdef
  have hx0 : x ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hx2 : x ^ 2 = (k : ℝ) + 1 := xk_sq k
  have hsq : Real.sqrt ((photonLevels k).q / photonTargetEta0.Q) = x := by rw [qQ]
  unfold errD
  rw [hsq, qQ, levels_C, levels_N, scale_levels, ← hxdef, ← hx2]
  have ea : x ^ 2 / (4 * (Real.sqrt 3 * x / (2 * π))) = π / (2 * Real.sqrt 3) * x := by
    field_simp; ring
  rw [ea, show x / scale photonTargetEta0.Q = 1 / scale photonTargetEta0.Q * x by ring,
    show x / (2 * scale photonTargetEta0.Q) = 1 / (2 * scale photonTargetEta0.Q) * x by ring]
  simp only [neg_mul]
  ring

/-- `1 ≤ scale q_k` from `k = 13` on. -/
theorem levels_hXq {k : ℕ} (hk : 13 ≤ k) : 1 ≤ scale (photonLevels k).q := by
  unfold scale
  rw [levels_q, le_div_iff₀ (by positivity), one_mul]
  apply Real.le_sqrt_of_sq_le
  have hk' : (13 : ℝ) ≤ k := by exact_mod_cast hk
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

theorem levels_hy (k : ℕ) : scale (photonLevels k).q ≤ (photonLevels k).N := by
  unfold scale
  rw [levels_q, levels_N, div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ 3 * ((k : ℝ) + 1) := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hs : Real.sqrt (3 * ((k : ℝ) + 1)) ≤ 3 * ((k : ℝ) + 1) := Real.sqrt_le_self_iff.mpr (Or.inr h1)
  have := Real.pi_gt_three
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **`D_k → 0` locally uniformly on `0 < Re s < 4`.** -/
theorem D_tendsto : TendstoLocallyUniformlyOn (fun k => D (photonLevels k)) (fun _ => 0) atTop H0 := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_H0]
  intro K hK hKc
  have hcont : ContinuousOn (fun s => (Complex.Gamma s)⁻¹) K := fun s hs =>
    ((gamma_diff (hK hs).1).continuousAt.inv₀ (Complex.Gamma_ne_zero_of_re_pos (hK hs).1)).continuousWithinAt
  obtain ⟨G, hG⟩ := hKc.exists_bound_of_continuousOn hcont
  have hG' : 0 < max G 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [errD_tendsto.eventually (gt_mem_nhds (div_pos hε hG')), eventually_ge_atTop 13]
    with k hk hk13 s hs
  rw [dist_zero_left]
  have hb := norm_D_le (photonLevels k) (levels_hXq hk13) (by rw [levels_C]; norm_num) (levels_hy k)
    (hK hs).1 (hK hs).2 ((hG s hs).trans (le_max_left G 1))
  calc ‖D (photonLevels k) s‖ ≤ max G 1 * errD (photonLevels k) := hb
    _ < max G 1 * (ε / max G 1) := mul_lt_mul_of_pos_left hk hG'
    _ = ε := by field_simp

/-- **`LevelContinuation` holds for the constructed photon levels.** -/
theorem levelContinuation_photonLevels : LevelContinuation photonLevels :=
  ⟨fun k => D (photonLevels k),
    fun k => (D_differentiableOn (photonLevels k) (by rw [levels_C]; norm_num)).mono fun s hs => hs.1,
    fun k _ hs h1 h2 => R_eq_L_add_D (photonLevels k) hs h1 h2,
    D_tendsto⟩

/-- **RH from the strip tail clause alone**, on the constructed photon levels: every other hypothesis of route B is
discharged. Above `41999/48000` OpenAI's theorem supplies the clause; this is the part `ω ≤ 17999/48000`. -/
theorem riemannHypothesis_of_photonLevels_strip_only
    (hstrip : ∀ ω : ℝ, 0 < ω → ω ≤ 17999 / 48000 → ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : ℝ, 0 ≤ Y → ∀ᶠ k in atTop,
      ∃ Gt : ℂ → ℂ, DifferentiableOn ℂ Gt (Bridge.PhotonWallBox.box (1 / 2 + ω) 0 Y) ∧
        (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((photonLevels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
        ∀ w ∈ Bridge.PhotonWallBox.box (1 / 2 + ω) 0 Y, ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)) :
    RiemannHypothesis :=
  Bridge.PhotonLevelsRH.riemannHypothesis_of_photonLevels_strip levelContinuation_photonLevels hstrip

end Bridge.PhotonContinuation

end

end OAI

#print axioms OAI.Bridge.PhotonContinuation.Δ_differentiable
#print axioms OAI.Bridge.PhotonContinuation.farTail_differentiable
#print axioms OAI.Bridge.PhotonContinuation.R_eq_L_add_D
#print axioms OAI.Bridge.PhotonContinuation.D_differentiableOn
#print axioms OAI.Bridge.PhotonContinuation.norm_D_le
#print axioms OAI.Bridge.PhotonContinuation.errD_tendsto
#print axioms OAI.Bridge.PhotonContinuation.levelContinuation_photonLevels
#print axioms OAI.Bridge.PhotonContinuation.riemannHypothesis_of_photonLevels_strip_only
