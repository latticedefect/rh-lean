import OAI.Bridge.PhotonFrontAny
import OAI.Bridge.HalfConnect

/-!
# Photon levels over the `ℤ[ω]` target as OpenAI-chain input (2026-10-20)

A sequence of photon levels `P_k : PhotonLevel photonTargetEta0` becomes a `HalfConnect.SignalTower η₀` with
`G_k(s) = 1/R_k(s)`. `PhotonFrontAny.norm_R_sub_L_le_any` cannot be used on `Re s = 3`: it carries
`‖1/Γ(s)‖`, which grows like `e^{π|t|/2}`. Here the line `Re s = 3` is handled by Dirichlet series instead.

* `mellin_theta_eq_LSeries` (**proved**): `∫_0^∞ θ_c t^{s−1} = X^s Γ(s) Σ c(n) n^{−s}` when `c(0) = 0` and
  `‖c(n)‖ ≤ A n^α`, on `Re s > α + 1` (Mathlib's `hasSum_mellin`).
* `mellin_fold_two`, `M_eq_mellin` (**proved**): the Fricke identity `θ_S(1/y) = y² θ_S(y)` folds
  `∫_0^1` onto `∫_1^∞`, so `M(s) = ∫_0^∞ (θ_S − S₀) t^{s−1}` on `Re s > 2`.
* `F_eq_LSeries` (**proved**): `F = (1/6) Σ S(n) n^{−s}` on `Re s > max(2, α + 1)`.
* `LFunction_eta0_eq_LSeries` (**proved**): `L(η₀, s) = Σ b(n) n^{−s}`, `b = r/6`, on `Re s > max(1, α + 1)`.
* `norm_F_sub_L_le` (**proved**): on `Re s = 3`, `‖F − L(η₀)‖ ≤ Σ_{n ≥ N} (A/3) n^{α−3}`, uniformly in `Im s`.
  The window `S = 6b` below `N` kills the head.
* `norm_F_sub_R_le` (**proved**): the dual correction `λ^{s−2} Λ_b(2−s)/(X^s Γ(s))` is
  `λ^{s−2} X_Q^{s−1} L(η₀, s−1)/(X^s (s−1))` (from `Λ_b(2−s) = Λ_b(s−1)` and `Γ(s) = (s−1)Γ(s−1)`), so
  `≤ X_Q² · bound(2)/(2X³)` on `Re s = 3`, uniformly in `Im s`.
* `norm_R_sub_L_le`, `err_tendsto` (**proved**): `‖R_k − L(η₀)‖ ≤ err_k → 0` uniformly on `Re s = 3`.
* `signalTowerOfPhotonLevels` (**defined, all fields proved**): the lower bound `‖L(η₀)‖ ≥ 1/bound(3)` is
  OpenAI's `HeckeReciprocalBound.reciprocal_norm_le`; `M = 2·bound(3)`.
* `riemannHypothesis_of_photonLevels` (**proved**): window bounds at `½` for this tower give RH.

**Extra hypothesis.** The `n²` bound of `diff_bound` is not enough on `Re s = 3` (`Σ n² n^{−3}` diverges).
The tower assumes a uniform bound `‖S_k(n)‖ ≤ A n^α` for `n ≥ 1`, with `α < 2`. (The bound must exclude
`n = 0`, since `S_k(0) = 6b(0) = 1`.) Weight-2 coefficients are `O(n^{1+ε})`, so `α = 1 + ε` is the
expected value; that the constant `A` is uniform in the level is part of the hypothesis. The windows
then give `‖b(n)‖ ≤ (A/6) n^α`.
-/

namespace OAI

noncomputable section
open Filter Topology MeasureTheory Complex Set
open scoped Real

namespace Bridge.PhotonLevelSignal
open SevenEighths SevenEighths.HeckeFamily Bridge.CMStrip Bridge.PhotonLevels Bridge.PhotonEta0
  Bridge.Hurwitz Bridge.HalfConnect

/-! ### The Mellin transform of a theta function is `X^s Γ(s)` times its Dirichlet series -/

/-- **Mellin of a theta function without constant term.** If `c 0 = 0` and `‖c n‖ ≤ A n^α` for `n ≥ 1`,
then on `Re s > α + 1`, `∫_0^∞ θ_c(t) t^{s−1} dt = X^s Γ(s) Σ c(n) n^{−s}`, with `X = √q/2π`. -/
lemma mellin_theta_eq_LSeries {c : ℕ → ℂ} {q A α B : ℝ} (hq : 0 < q) (hc0 : c 0 = 0)
    (hc2 : ∀ n, ‖c n‖ ≤ B * (n : ℝ) ^ 2) (hc : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ A * (n : ℝ) ^ α)
    {s : ℂ} (hs0 : 0 < s.re) (hs : α + 1 < s.re) :
    mellin (theta c q) s = ((scale q : ℝ) : ℂ) ^ s * Complex.Gamma s * LSeries c s := by
  have hX := scale_pos hq
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, p = fun i : ℕ => (i : ℝ) / scale q := ⟨_, rfl⟩
  have hp' : ∀ i : ℕ, c i = 0 ∨ 0 < p i := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Or.inl hc0
    · exact Or.inr (by rw [hp]; exact div_pos (Nat.cast_pos.mpr hi) hX)
  have hF : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun i : ℕ => c i * ((Real.exp (-p i * t) : ℝ) : ℂ)) (theta c q t) := by
    intro t ht
    have h := (summable_theta_term hq (mem_Ioi.mp ht) hc2).hasSum
    convert h using 1
    · funext i
      rw [exp_theta_eq hq, hp]
      congr 3
      ring
    · rfl
  have hsum : Summable fun i : ℕ => ‖c i‖ / p i ^ s.re := by
    have hg : Summable fun i : ℕ => (A * scale q ^ s.re) * (i : ℝ) ^ (α - s.re) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    refine Summable.of_norm_bounded hg (fun i => ?_)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hc0, norm_zero, zero_div, norm_zero, Nat.cast_zero,
        Real.zero_rpow (by linarith : α - s.re < 0).ne, mul_zero]
    · have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr hi
      have hpi : p i ^ s.re = (i : ℝ) ^ s.re / scale q ^ s.re := by
        rw [hp]; exact Real.div_rpow hi'.le hX.le _
      have hiσ : 0 < (i : ℝ) ^ s.re := Real.rpow_pos_of_pos hi' _
      have hXσ : 0 < scale q ^ s.re := Real.rpow_pos_of_pos hX _
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by rw [hpi]; positivity)), hpi,
        Real.rpow_sub hi', div_div_eq_mul_div]
      calc ‖c i‖ * scale q ^ s.re / (i : ℝ) ^ s.re
          ≤ (A * (i : ℝ) ^ α) * scale q ^ s.re / (i : ℝ) ^ s.re := by
            gcongr; exact hc i hi
        _ = _ := by ring
  have h := hasSum_mellin hp' hs0 hF hsum
  have hXc : ((scale q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have key : ∀ i : ℕ, Complex.Gamma s * c i / ((p i : ℝ) : ℂ) ^ s =
      (((scale q : ℝ) : ℂ) ^ s * Complex.Gamma s) * LSeries.term c s i := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hc0, LSeries.term_zero]
    · have hic : ((i : ℂ)) ^ s ≠ 0 :=
        (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs0)).mpr
          (Nat.cast_ne_zero.mpr hi.ne')
      have hXs : ((scale q : ℝ) : ℂ) ^ s ≠ 0 :=
        (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs0)).mpr hXc
      have hpc : ((p i : ℝ) : ℂ) ^ s = (i : ℂ) ^ s * (((scale q : ℝ) : ℂ) ^ s)⁻¹ := by
        rw [hp]
        simp only
        rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg i)
          (inv_nonneg.mpr hX.le), Complex.ofReal_inv,
          Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hX.le]; exact Real.pi_pos.ne),
          Complex.ofReal_natCast]
      rw [LSeries.term_of_ne_zero hi.ne', hpc]
      field_simp
  have := h.tsum_eq
  simp_rw [key] at this
  rw [tsum_mul_left] at this
  rw [← this]
  rfl

/-- **The weight-2 fold at `1`.** If `ψ(1/t) = t²(ψ(t) + c) − c` and `ψ` decays on `(1, ∞)`, then on
`Re s > 2` the Mellin transform of `ψ` is `∫_1^∞ ψ (t^{s−1} + t^{1−s}) dt + c/(s−2) − c/s`. -/
lemma mellin_fold_two {ψ : ℝ → ℂ} {c : ℂ}
    (hfe : ∀ t : ℝ, 0 < t → ψ t⁻¹ = (t : ℂ) ^ 2 * (ψ t + c) - c)
    (hint : ∀ z : ℂ, IntegrableOn (fun t : ℝ => ψ t * (t : ℂ) ^ z) (Ioi 1)) {s : ℂ}
    (hs : 2 < s.re) :
    mellin ψ s =
      (∫ t in Ioi (1 : ℝ), ψ t * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s))) + c / (s - 2) - c / s := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℂ, K = indicator (Ioc 0 1) ψ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℂ, L = indicator (Ioi 1) ψ := ⟨_, rfl⟩
  obtain ⟨hh, hhh⟩ : ∃ hh : ℝ → ℂ, hh = fun t : ℝ =>
      ψ t * (t : ℂ) ^ (1 - s) + c * ((t : ℂ) ^ (1 - s) - (t : ℂ) ^ (-s - 1)) := ⟨_, rfl⟩
  have hre1 : (1 - s).re < -1 := by simp; linarith
  have hre2 : (-s - 1).re < -1 := by simp; linarith
  have hc1 := integrableOn_Ioi_cpow_of_lt hre1 zero_lt_one
  have hc2 := integrableOn_Ioi_cpow_of_lt hre2 zero_lt_one
  have hc12 : IntegrableOn (fun t : ℝ => c * ((t : ℂ) ^ (1 - s) - (t : ℂ) ^ (-s - 1))) (Ioi 1) :=
    (hc1.sub hc2).const_mul c
  have hhint : IntegrableOn hh (Ioi 1) := by
    rw [hhh]; exact (hint (1 - s)).add hc12
  have heq : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) • K t⁻¹ = indicator (Ici 1) hh t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    by_cases h1 : 1 ≤ t
    · have hmem : t⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_le_one_of_one_le₀ h1⟩
      rw [hK, indicator_of_mem hmem, indicator_of_mem (mem_Ici.mpr h1), hfe t ht0, smul_eq_mul, hhh]
      have hc' : (t : ℂ) ^ (-s - 1) * (t : ℂ) ^ 2 = (t : ℂ) ^ (1 - s) := by
        rw [show (1 : ℂ) - s = (-s - 1) + ((2 : ℕ) : ℂ) by push_cast; ring,
          Complex.cpow_add _ _ htc, Complex.cpow_natCast]
      linear_combination (ψ t + c) * hc'
    · have hmem : t⁻¹ ∉ Ioc (0 : ℝ) 1 := by
        intro h
        rcases inv_le_one_iff₀.mp h.2 with h2 | h2
        · linarith
        · exact h1 h2
      rw [hK, indicator_of_notMem hmem, indicator_of_notMem (by simpa using h1)]
      simp
  have hKconv : MellinConvergent K s := by
    have key : MellinConvergent (fun t => K (t ^ (-1 : ℝ))) (-s) := by
      unfold MellinConvergent
      have hind : IntegrableOn (indicator (Ici 1) hh) (Ioi 0) := by
        have h1 : IntegrableOn hh (Ici 1) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hhint
        exact ((integrable_indicator_iff measurableSet_Ici).mpr h1).integrableOn
      refine (integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi).mpr hind
      simp only [Real.rpow_neg_one]
      exact heq t ht
    have := (MellinConvergent.comp_rpow (f := K) (s := -s) (a := -1) (by norm_num)).mp key
    simpa using this
  have hKval : mellin K s = ∫ t in Ioi (1 : ℝ), hh t := by
    have h1 := mellin_comp_inv K (-s)
    rw [neg_neg] at h1
    rw [← h1]
    unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => heq t ht),
      setIntegral_indicator measurableSet_Ici]
    have hset : Ioi (0 : ℝ) ∩ Ici 1 = Ici 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by linarith, h⟩
    rw [hset, integral_Ici_eq_integral_Ioi]
  have hint' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ψ t) (Ioi 1) :=
    (hint (s - 1)).congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioi
  have hLconv : MellinConvergent L s := by
    unfold MellinConvergent
    have h2 : IntegrableOn (indicator (Ioi 1) (fun t : ℝ => (t : ℂ) ^ (s - 1) * ψ t)) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hint').integrableOn
    refine h2.congr_fun (fun t _ => ?_) measurableSet_Ioi
    rw [hL]
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [indicator, ht]
  have hLval : mellin L s = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * ψ t := by
    rw [hL]; exact ThetaAux.mellin_indicator_Ioi_one _ s
  have hFKL : ∀ t ∈ Ioi (0 : ℝ), ψ t = K t + L t := by
    intro t ht
    by_cases h1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
      rw [hK, hL, indicator_of_mem hm, indicator_of_notMem (by simpa using h1), add_zero]
    · have h1 : 1 < t := not_le.mp h1
      have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.2]
      rw [hK, hL, indicator_of_notMem hm, indicator_of_mem (mem_Ioi.mpr h1), zero_add]
  have hadd := hasMellin_add hKconv hLconv
  have hm : mellin ψ s = mellin (fun t => K t + L t) s := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp only [hFKL t ht])
  rw [hm, hadd.2, hKval, hLval]
  have e1 : ∫ t in Ioi (1 : ℝ), hh t = (∫ t in Ioi (1 : ℝ), ψ t * (t : ℂ) ^ (1 - s)) +
      c * ((∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (1 - s)) - ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1)) := by
    rw [hhh, integral_add (hint _) hc12, integral_const_mul, integral_sub hc1 hc2]
  have e2 : ∫ t in Ioi (1 : ℝ), ψ t * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)) =
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * ψ t) + ∫ t in Ioi (1 : ℝ), ψ t * (t : ℂ) ^ (1 - s) := by
    rw [← integral_add hint' (hint (1 - s))]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  rw [e1, e2, integral_Ioi_cpow_of_lt hre1 zero_lt_one, integral_Ioi_cpow_of_lt hre2 zero_lt_one]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs2 : s - 2 ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at hs; norm_num at hs
  have hs2' : (2 : ℂ) - s ≠ 0 := by intro h; apply hs2; linear_combination -h
  simp only [Complex.ofReal_one, Complex.one_cpow]
  rw [show (1 : ℂ) - s + 1 = 2 - s by ring, show -s - 1 + 1 = -s by ring]
  field_simp
  ring

/-! ### The level and the target as Dirichlet series -/

lemma zap_eq {a : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) : Aux.zap a n = a n := by simp [Aux.zap, hn]

lemma zap_zero (a : ℕ → ℂ) : Aux.zap a 0 = 0 := by simp [Aux.zap]

/-- The level coefficients grow at most like `n²` (from the target bound and `diff_bound`). -/
lemma S_bound {T : PhotonTarget} (P : PhotonLevel T) (n : ℕ) :
    ‖P.S n‖ ≤ (6 * T.B + P.C) * (n : ℝ) ^ 2 + 6 * ‖T.b 0‖ := by
  have h1 := norm_add_le (6 * T.b n) (P.S n - 6 * T.b n)
  rw [add_sub_cancel] at h1
  have h2 : ‖6 * T.b n‖ = 6 * ‖T.b n‖ := by rw [norm_mul]; norm_num
  have h3 := T.b_bound n
  have h4 := P.diff_bound n
  rw [h2] at h1
  nlinarith

lemma zapS_bound {T : PhotonTarget} (P : PhotonLevel T) (n : ℕ) :
    ‖Aux.zap P.S n‖ ≤ (max (6 * T.B + P.C) 0 + max (6 * ‖T.b 0‖) 0) * (n : ℝ) ^ 2 :=
  Aux.zap_bound (S_bound P) n

/-- **The level's completed function is the Mellin transform of `θ_S − S₀`** on `Re s > 2`
(the Fricke identity folds `(0, 1]` onto `[1, ∞)`). -/
lemma M_eq_mellin {T : PhotonTarget} (P : PhotonLevel T) {s : ℂ} (hs : 2 < s.re) :
    P.M s = mellin (fun t => theta P.S P.q t - P.S 0) s := by
  have hzb := zapS_bound P
  have hfe : ∀ t : ℝ, 0 < t → theta P.S P.q t⁻¹ - P.S 0 =
      (t : ℂ) ^ 2 * ((theta P.S P.q t - P.S 0) + P.S 0) - P.S 0 := by
    intro t ht
    rw [← one_div, P.fricke t ht]
    ring
  have hint : ∀ z : ℂ,
      IntegrableOn (fun t : ℝ => (theta P.S P.q t - P.S 0) * (t : ℂ) ^ z) (Ioi 1) := by
    intro z
    refine (Aux.integrableOn_theta_cpow_Ioi P.q_pos z hzb).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    simp only [Aux.theta_sub P.q_pos ht0 hzb]
  rw [mellin_fold_two (ψ := fun t => theta P.S P.q t - P.S 0) hfe hint hs]
  rfl

/-- **The level is its Dirichlet series:** `F = (1/6) Σ S(n) n^{−s}` on `Re s > max(2, α + 1)`. -/
lemma F_eq_LSeries {T : PhotonTarget} (P : PhotonLevel T) {A α : ℝ}
    (hSb : ∀ n : ℕ, 1 ≤ n → ‖P.S n‖ ≤ A * (n : ℝ) ^ α) {s : ℂ} (hs2 : 2 < s.re)
    (hs : α + 1 < s.re) : P.F s = LSeries P.S s / 6 := by
  have hzb := zapS_bound P
  have hs0 : 0 < s.re := by linarith
  have hm : mellin (fun t => theta P.S P.q t - P.S 0) s = mellin (theta (Aux.zap P.S) P.q) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [Aux.theta_sub P.q_pos ht hzb]
  have hL := mellin_theta_eq_LSeries P.q_pos (zap_zero P.S) hzb
    (fun n hn => by rw [zap_eq (by omega)]; exact hSb n hn) hs0 hs
  have hLS : LSeries (Aux.zap P.S) s = LSeries P.S s := LSeries_congr (fun hn => zap_eq hn) s
  have hX := scale_pos P.q_pos
  have hXs : ((scale P.q : ℝ) : ℂ) ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs0)).mpr
      (Complex.ofReal_ne_zero.mpr hX.ne')
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  unfold PhotonLevel.F
  rw [M_eq_mellin P hs2, hm, hL, hLS]
  field_simp

/-- **OpenAI's `L(η₀)` is the Dirichlet series of `b = r/6`** on `Re s > max(1, α + 1)`. -/
lemma LFunction_eta0_eq_LSeries {A α : ℝ} (hb : ∀ n : ℕ, 1 ≤ n → ‖bEta0 n‖ ≤ A * (n : ℝ) ^ α)
    {s : ℂ} (hs1 : 1 < s.re) (hs : α + 1 < s.re) : LFunction η₀ s = LSeries bEta0 s := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0
  have h1 : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
  have hzb := photonTargetEta0.zap_b_bound
  have hm : mellin (psi photonTargetEta0) s =
      mellin (theta (Aux.zap photonTargetEta0.b) photonTargetEta0.Q) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [psi, photonTargetEta0.theta_sub_eq photonTargetEta0.Q_pos ht]
  have hL := mellin_theta_eq_LSeries photonTargetEta0.Q_pos (zap_zero photonTargetEta0.b) hzb
    (fun n hn => by rw [zap_eq (by omega)]; exact hb n hn) hs0 hs
  have hLS : LSeries (Aux.zap photonTargetEta0.b) s = LSeries bEta0 s :=
    LSeries_congr (fun hn => zap_eq hn) s
  have hX := scale_pos photonTargetEta0.Q_pos
  have hXs : ((scale photonTargetEta0.Q : ℝ) : ℂ) ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs0)).mpr
      (Complex.ofReal_ne_zero.mpr hX.ne')
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  rw [← photonTarget_eta0_L h0 h1]
  unfold PhotonTarget.L
  rw [completed_eq_mellin photonTargetEta0 hs1 (psi_mellinConvergent hs1) psi_integrableOn, hm, hL,
    hLS]
  field_simp

/-- **Upper bound for OpenAI's L-function** on `Re s ≥ σ > 1`, from the ideal series. -/
lemma norm_LFunction_le (χ : Character) {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖LFunction χ s‖ ≤ HeckeReciprocalBound.bound σ := by
  have hs1 : 1 < s.re := hσ.trans_le hs
  rw [LFunction_eq_series χ hs1]
  have hsum := IdealEuler.weighted_summable_norm (idealCoeff χ) (idealCoeff_norm_le_one χ) s hs1
  unfold IdealEuler.series HeckeReciprocalBound.bound
  refine (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum (fun I => ?_) hsum
    (CubicEisenstein.fullIdealWeight_summable_norm (σ : ℂ) (by simpa using hσ)))
  change ‖idealCoeff χ I * CubicEisenstein.fullIdealWeight s I‖ ≤ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one χ I)).trans
    (HeckeReciprocalBound.normWeight_le_of_re_ge hs I)

/-- The target's completed function is symmetric: `Λ_b(1 − w) = Λ_b(w)` (weight 1). -/
lemma completed_one_sub (T : PhotonTarget) (w : ℂ) : T.completed (1 - w) = T.completed w := by
  unfold PhotonTarget.completed
  rw [show (1 : ℂ) - w - 1 = -w by ring, show -(1 - w) = w - 1 by ring,
    show (1 : ℂ) - w = -(w - 1) by ring, div_neg, div_neg]
  have : ∀ t : ℝ, (theta T.b T.Q t - T.b 0) * ((t : ℂ) ^ (-w) + (t : ℂ) ^ (w - 1)) =
      (theta T.b T.Q t - T.b 0) * ((t : ℂ) ^ (w - 1) + (t : ℂ) ^ (-w)) := fun t => by ring
  simp_rw [this]
  ring

/-! ### The two errors on `Re s = 3`, uniformly in `Im s` -/

/-- **The dual correction is `O(X^{−3})` on `Re s = 3`**, uniformly in `Im s`:
`λ^{s−2} Λ_b(2−s)/(X^s Γ(s)) = λ^{s−2} X_Q^{s−1} L(η₀, s−1)/(X^s (s−1))`. -/
lemma norm_F_sub_R_le (P : PhotonLevel photonTargetEta0) {s : ℂ} (hs : s.re = 3) :
    ‖P.F s - P.R s‖ ≤
      scale photonTargetEta0.Q ^ 2 * HeckeReciprocalBound.bound 2 / (2 * scale P.q ^ 3) := by
  have hwre : (s - 1).re = 2 := by simp [hs]; norm_num
  have hw0 : s - 1 ≠ 0 := by intro h; rw [h] at hwre; simp at hwre
  have hw1 : s - 1 ≠ 1 := by intro h; rw [h] at hwre; simp at hwre
  have hl0 := P.lam_pos
  have hl1 := P.lam_le_one
  have hX := scale_pos P.q_pos
  have hXQ := scale_pos photonTargetEta0.Q_pos
  have hGw : Complex.Gamma (s - 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [hwre]; norm_num)
  have hXQw : ((scale photonTargetEta0.Q : ℝ) : ℂ) ^ (s - 1) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero hw0).mpr (Complex.ofReal_ne_zero.mpr hXQ.ne')
  have hXs : ((scale P.q : ℝ) : ℂ) ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs)).mpr
      (Complex.ofReal_ne_zero.mpr hX.ne')
  have hFR : P.F s - P.R s = ((P.lam : ℝ) : ℂ) ^ (s - 2) * photonTargetEta0.completed (2 - s) /
      (((scale P.q : ℝ) : ℂ) ^ s * Complex.Gamma s) := by
    unfold PhotonLevel.R; ring
  have hc : photonTargetEta0.completed (2 - s) = photonTargetEta0.L (s - 1) *
      (((scale photonTargetEta0.Q : ℝ) : ℂ) ^ (s - 1) * Complex.Gamma (s - 1)) := by
    rw [show (2 : ℂ) - s = 1 - (s - 1) by ring, completed_one_sub]
    unfold PhotonTarget.L
    field_simp
  have hΓ : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    rw [← Complex.Gamma_add_one (s - 1) hw0, sub_add_cancel]
  rw [hFR, hc, hΓ, photonTarget_eta0_L hw0 hw1]
  have e : ((P.lam : ℝ) : ℂ) ^ (s - 2) * (LFunction η₀ (s - 1) *
      (((scale photonTargetEta0.Q : ℝ) : ℂ) ^ (s - 1) * Complex.Gamma (s - 1))) /
        (((scale P.q : ℝ) : ℂ) ^ s * ((s - 1) * Complex.Gamma (s - 1))) =
      ((P.lam : ℝ) : ℂ) ^ (s - 2) * LFunction η₀ (s - 1) *
        ((scale photonTargetEta0.Q : ℝ) : ℂ) ^ (s - 1) / (((scale P.q : ℝ) : ℂ) ^ s * (s - 1)) := by
    field_simp
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hl0,
    Complex.norm_cpow_eq_rpow_re_of_pos hXQ, Complex.norm_cpow_eq_rpow_re_of_pos hX]
  have e1 : (s - 2).re = 1 := by simp [hs]; norm_num
  rw [e1, hwre, hs, Real.rpow_one, Real.rpow_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  have hLw : ‖LFunction η₀ (s - 1)‖ ≤ HeckeReciprocalBound.bound 2 :=
    norm_LFunction_le η₀ (by norm_num) (by rw [hwre])
  have hwn : 2 ≤ ‖s - 1‖ := by
    have := Complex.re_le_norm (s - 1); rw [hwre] at this; exact this
  have hX3 : 0 < scale P.q ^ 3 := by positivity
  have hB0 : 0 ≤ HeckeReciprocalBound.bound 2 := (norm_nonneg _).trans hLw
  have hnum : P.lam * ‖LFunction η₀ (s - 1)‖ * scale photonTargetEta0.Q ^ 2 ≤
      scale photonTargetEta0.Q ^ 2 * HeckeReciprocalBound.bound 2 := by
    have : P.lam * ‖LFunction η₀ (s - 1)‖ ≤ 1 * HeckeReciprocalBound.bound 2 :=
      mul_le_mul hl1 hLw (norm_nonneg _) zero_le_one
    nlinarith [sq_nonneg (scale photonTargetEta0.Q)]
  exact div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith)

/-- The tail weights `g(n) = (A/3) n^{α−3}`. -/
def tailW (A α : ℝ) (n : ℕ) : ℝ := A / 3 * (n : ℝ) ^ (α - 3)

lemma summable_tailW {A α : ℝ} (hα : α < 2) : Summable (tailW A α) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left _

/-- **The window tail on `Re s = 3`**, uniformly in `Im s`: `F − L(η₀) = Σ_{n ≥ N} (S(n)/6 − b(n)) n^{−s}`. -/
lemma norm_F_sub_L_le (P : PhotonLevel photonTargetEta0) {A α : ℝ} (hα : α < 2) (hA : 0 ≤ A)
    (hSb : ∀ n : ℕ, 1 ≤ n → ‖P.S n‖ ≤ A * (n : ℝ) ^ α)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖bEta0 n‖ ≤ A / 6 * (n : ℝ) ^ α) {s : ℂ} (hs : s.re = 3) :
    ‖P.F s - LFunction η₀ s‖ ≤ ∑' i : ℕ, tailW A α (i + P.N) := by
  have hs' : α + 1 < s.re := by rw [hs]; linarith
  rw [F_eq_LSeries P hSb (by rw [hs]; norm_num) hs',
    LFunction_eta0_eq_LSeries hb (by rw [hs]; norm_num) hs']
  have hSs : LSeriesSummable P.S s := LSeriesSummable_of_le_const_mul_rpow (x := α + 1) hs'
    ⟨A, fun n hn => by simpa using hSb n (Nat.one_le_iff_ne_zero.mpr hn)⟩
  have hbs : LSeriesSummable bEta0 s := LSeriesSummable_of_le_const_mul_rpow (x := α + 1) hs'
    ⟨A / 6, fun n hn => by simpa using hb n (Nat.one_le_iff_ne_zero.mpr hn)⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℂ, D = fun n => LSeries.term P.S s n / 6 - LSeries.term bEta0 s n :=
    ⟨_, rfl⟩
  have hsplit : LSeries P.S s / 6 - LSeries bEta0 s = ∑' n, D n := by
    rw [hD, Summable.tsum_sub (Summable.div_const hSs 6) hbs, tsum_div_const]
    rfl
  have hDz : ∀ n, n < P.N → D n = 0 := by
    intro n hn
    rw [hD]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [LSeries.term_zero]
    · simp only
      rw [LSeries.term_of_ne_zero hn0.ne', LSeries.term_of_ne_zero hn0.ne', P.window n hn]
      show 6 * bEta0 n / (n : ℂ) ^ s / 6 - bEta0 n / (n : ℂ) ^ s = 0
      ring
  have hDb : ∀ n, P.N ≤ n → ‖D n‖ ≤ tailW A α n := by
    intro n hn
    have hn1 : 1 ≤ n := P.N_pos.trans_le hn
    have hn0 : n ≠ 0 := by omega
    have h1 := norm_sub_le (LSeries.term P.S s n / 6) (LSeries.term bEta0 s n)
    rw [norm_div, LSeries.norm_term_eq, LSeries.norm_term_eq, hs] at h1
    simp only [hn0, ↓reduceIte] at h1
    have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
    rw [h6] at h1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn3 : 0 < (n : ℝ) ^ (3 : ℝ) := Real.rpow_pos_of_pos hnpos _
    have e : (n : ℝ) ^ (α - 3) = (n : ℝ) ^ α / (n : ℝ) ^ (3 : ℝ) := Real.rpow_sub hnpos _ _
    have hS1 := hSb n hn1
    have hb1 := hb n hn1
    rw [hD]
    refine h1.trans ?_
    unfold tailW
    rw [e]
    calc ‖P.S n‖ / (n : ℝ) ^ (3 : ℝ) / 6 + ‖bEta0 n‖ / (n : ℝ) ^ (3 : ℝ)
        = (‖P.S n‖ / 6 + ‖bEta0 n‖) / (n : ℝ) ^ (3 : ℝ) := by ring
      _ ≤ (A / 3 * (n : ℝ) ^ α) / (n : ℝ) ^ (3 : ℝ) := by gcongr; linarith
      _ = A / 3 * ((n : ℝ) ^ α / (n : ℝ) ^ (3 : ℝ)) := by ring
  have hDs : Summable (fun n => ‖D n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (summable_tailW (A := A) hα)
    by_cases hn : n < P.N
    · rw [hDz n hn, norm_zero]
      exact mul_nonneg (div_nonneg hA (by norm_num)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · exact hDb n (not_lt.mp hn)
  calc ‖LSeries P.S s / 6 - LSeries bEta0 s‖ = ‖∑' n, D n‖ := by rw [hsplit]
    _ ≤ ∑' n, ‖D n‖ := norm_tsum_le_tsum_norm hDs
    _ = ∑' i, ‖D (i + P.N)‖ := by
        rw [← hDs.sum_add_tsum_nat_add P.N, Finset.sum_eq_zero (fun i hi => by
          rw [hDz i (Finset.mem_range.mp hi), norm_zero]), zero_add]
    _ ≤ ∑' i, tailW A α (i + P.N) :=
        Summable.tsum_le_tsum (fun i => hDb _ (by omega)) ((summable_nat_add_iff P.N).mpr hDs)
          ((summable_nat_add_iff P.N).mpr (summable_tailW (A := A) hα))

/-! ### The uniform estimate on `Re s = 3` -/

/-- The level error on `Re s = 3`: the window tail plus the dual correction. -/
def err (A α : ℝ) (P : PhotonLevel photonTargetEta0) : ℝ :=
  (∑' i : ℕ, tailW A α (i + P.N)) +
    scale photonTargetEta0.Q ^ 2 * HeckeReciprocalBound.bound 2 / (2 * scale P.q ^ 3)

/-- **The uniform bound on `Re s = 3`:** `‖R(s) − L(η₀, s)‖ ≤ err`, for every `Im s`. -/
theorem norm_R_sub_L_le (P : PhotonLevel photonTargetEta0) {A α : ℝ} (hα : α < 2) (hA : 0 ≤ A)
    (hSb : ∀ n : ℕ, 1 ≤ n → ‖P.S n‖ ≤ A * (n : ℝ) ^ α)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖bEta0 n‖ ≤ A / 6 * (n : ℝ) ^ α) {s : ℂ} (hs : s.re = 3) :
    ‖P.R s - LFunction η₀ s‖ ≤ err A α P := by
  have h1 := norm_F_sub_L_le P hα hA hSb hb hs
  have h2 := norm_F_sub_R_le P hs
  calc ‖P.R s - LFunction η₀ s‖ = ‖(P.F s - LFunction η₀ s) - (P.F s - P.R s)‖ := by
        congr 1; ring
    _ ≤ ‖P.F s - LFunction η₀ s‖ + ‖P.F s - P.R s‖ := norm_sub_le _ _
    _ ≤ err A α P := add_le_add h1 h2

/-- The error tends to `0` when the windows and the levels grow. -/
theorem err_tendsto (levels : ℕ → PhotonLevel photonTargetEta0) (A α : ℝ)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop) :
    Tendsto (fun k => err A α (levels k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ∑' i : ℕ, tailW A α (i + (levels k).N)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (tailW A α)).comp hN
  have hX : Tendsto (fun k => scale (levels k).q) atTop atTop := by
    unfold scale
    exact (Real.tendsto_sqrt_atTop.comp hq).atTop_div_const (by positivity)
  have h2 : Tendsto (fun k => scale photonTargetEta0.Q ^ 2 * HeckeReciprocalBound.bound 2 /
      (2 * scale (levels k).q ^ 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hX).const_mul_atTop (by norm_num))
  have := h1.add h2
  rw [add_zero] at this
  exact this

/-! ### OpenAI's `1/L(η₀)` on `Re s = 3` -/

/-- **OpenAI's lower bound** `‖L(η₀, s)‖ ≥ 1/bound(3)` on `Re s = 3` (Euler product). -/
lemma LFunction_eta0_lower {s : ℂ} (hs : s.re = 3) :
    (HeckeReciprocalBound.bound 3)⁻¹ ≤ ‖LFunction η₀ s‖ := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have h1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hL : LFunction η₀ s ≠ 0 := LFunction_ne_zero_of_one_lt_re η₀ (by rw [hs]; norm_num)
  have h := HeckeReciprocalBound.reciprocal_norm_le η₀ (σ := 3) (by norm_num) (le_of_eq hs.symm)
  rw [HeckeReciprocal.reciprocal_eq_inv η₀ h0 h1, norm_inv] at h
  exact inv_le_of_inv_le₀ (norm_pos_iff.mpr hL) h

lemma bound_three_pos : 0 < HeckeReciprocalBound.bound 3 := by
  have hs : (3 : ℂ).re = 3 := by norm_num
  have hL : LFunction η₀ 3 ≠ 0 := LFunction_ne_zero_of_one_lt_re η₀ (by rw [hs]; norm_num)
  have h := HeckeReciprocalBound.reciprocal_norm_le η₀ (σ := 3) (by norm_num) (le_of_eq hs.symm)
  rw [HeckeReciprocal.reciprocal_eq_inv η₀ (by norm_num) (by norm_num), norm_inv] at h
  exact lt_of_lt_of_le (inv_pos.mpr (norm_pos_iff.mpr hL)) h

/-! ### The hypotheses on the levels -/

lemma A_nonneg (levels : ℕ → PhotonLevel photonTargetEta0) {A α : ℝ}
    (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α) : 0 ≤ A := by
  have h := hS 0 1 le_rfl
  rw [Nat.cast_one, Real.one_rpow, mul_one] at h
  exact (norm_nonneg _).trans h

/-- The windows carry the coefficient bound to the target: `‖b(n)‖ ≤ (A/6) n^α`. -/
lemma bEta0_bound_of_levels (levels : ℕ → PhotonLevel photonTargetEta0) {A α : ℝ}
    (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop) (n : ℕ) (hn : 1 ≤ n) :
    ‖bEta0 n‖ ≤ A / 6 * (n : ℝ) ^ α := by
  obtain ⟨k, hk⟩ := (hN.eventually_gt_atTop n).exists
  have h := hS k n hn
  rw [(levels k).window n hk, norm_mul] at h
  have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [h6] at h
  have : ‖photonTargetEta0.b n‖ = ‖bEta0 n‖ := rfl
  linarith

/-! ### The signal tower -/

/-- The dual correction `λ^{s−2} Λ_b(2−s)/(X^s Γ(s))`, so that `R = F − corr`. -/
def corr (P : PhotonLevel photonTargetEta0) (s : ℂ) : ℂ :=
  ((P.lam : ℝ) : ℂ) ^ (s - 2) * photonTargetEta0.completed (2 - s) /
    (((scale P.q : ℝ) : ℂ) ^ s * Complex.Gamma s)

lemma corr_differentiableAt (P : PhotonLevel photonTargetEta0) {s : ℂ} (hs : s.re = 3) :
    DifferentiableAt ℂ (corr P) s := by
  have hl : ((P.lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lam_pos.ne'
  have hX : ((scale P.q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos P.q_pos).ne'
  have hs0 : 0 < s.re := by rw [hs]; norm_num
  have h20 : 2 - s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hs] at this; norm_num at this
  have h21 : 2 - s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs] at this; norm_num at this
  have hc : DifferentiableAt ℂ (fun s => photonTargetEta0.completed (2 - s)) s :=
    (completed_differentiableAt h20 h21).comp s ((differentiableAt_const _).sub differentiableAt_id)
  have hpow : DifferentiableAt ℂ (fun s : ℂ => ((P.lam : ℝ) : ℂ) ^ (s - 2)) s :=
    (differentiableAt_id.sub_const 2).const_cpow (Or.inl hl)
  have hXs : DifferentiableAt ℂ (fun s : ℂ => ((scale P.q : ℝ) : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl hX)
  have hΓ : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hne : ((scale P.q : ℝ) : ℂ) ^ s * Complex.Gamma s ≠ 0 :=
    mul_ne_zero ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs0)).mpr hX)
      (Complex.Gamma_ne_zero_of_re_pos hs0)
  exact (hpow.mul hc).div (hXs.mul hΓ) hne

/-- **The renormalized level is continuous on the line `Re s = 3`** (there `R = Σ S(n) n^{−s}/6 − corr`). -/
lemma line_continuous (P : PhotonLevel photonTargetEta0) {A α : ℝ} (hα : α < 2)
    (hSb : ∀ n : ℕ, 1 ≤ n → ‖P.S n‖ ≤ A * (n : ℝ) ^ α) :
    Continuous fun y : ℝ => P.R (((3 : ℝ) : ℂ) + y * I) := by
  have hre : ∀ y : ℝ, (((3 : ℝ) : ℂ) + y * I).re = 3 := fun y => by simp
  have hab : LSeries.abscissaOfAbsConv P.S ≤ ((α + 1 : ℝ) : EReal) := by
    have := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f := P.S) (x := α)
      ⟨A, fun n hn => hSb n (Nat.one_le_iff_ne_zero.mpr hn)⟩
    exact_mod_cast this
  have hd : ∀ s : ℂ, s.re = 3 → DifferentiableAt ℂ (fun s => LSeries P.S s / 6 - corr P s) s := by
    intro s hs
    have hlt : LSeries.abscissaOfAbsConv P.S < (s.re : EReal) := by
      refine lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr ?_)
      rw [hs]; linarith
    exact ((LSeries_hasDerivAt hlt).differentiableAt.div_const 6).sub (corr_differentiableAt P hs)
  have heq : (fun y : ℝ => P.R (((3 : ℝ) : ℂ) + y * I)) =
      fun y : ℝ => (fun s => LSeries P.S s / 6 - corr P s) (((3 : ℝ) : ℂ) + y * I) := by
    funext y
    show P.F _ - corr P _ = _
    rw [F_eq_LSeries P hSb (by rw [hre]; norm_num) (by rw [hre]; linarith)]
  rw [heq, continuous_iff_continuousAt]
  intro y
  have hcl : Continuous fun y : ℝ => ((3 : ℝ) : ℂ) + y * I := by fun_prop
  exact ContinuousAt.comp (f := fun y : ℝ => ((3 : ℝ) : ℂ) + y * I) (hd _ (hre y)).continuousAt
    hcl.continuousAt

/-- **The eventual uniform bound** `‖1/R_k‖ ≤ 2·bound(3)` on `Re s = 3`. -/
theorem eventually_line_bound (levels : ℕ → PhotonLevel photonTargetEta0) {A α : ℝ} (hα : α < 2)
    (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop) :
    ∀ᶠ k in atTop, ∀ s : ℂ, s.re = 3 →
      ‖((levels k).R s)⁻¹‖ ≤ 2 * HeckeReciprocalBound.bound 3 := by
  have hβ := bound_three_pos
  have hA := A_nonneg levels hS
  have hb := bEta0_bound_of_levels levels hS hN
  have hβ2 : 0 < (HeckeReciprocalBound.bound 3)⁻¹ / 2 := half_pos (inv_pos.mpr hβ)
  filter_upwards [(err_tendsto levels A α hN hq).eventually (gt_mem_nhds hβ2)] with k hk s hs
  have h1 := norm_R_sub_L_le (levels k) hα hA (hS k) hb hs
  have h2 := LFunction_eta0_lower hs
  have h3 : (HeckeReciprocalBound.bound 3)⁻¹ / 2 ≤ ‖(levels k).R s‖ := by
    have := norm_sub_norm_le (LFunction η₀ s) ((levels k).R s)
    rw [norm_sub_rev] at this
    linarith
  rw [norm_inv]
  calc ‖(levels k).R s‖⁻¹ ≤ ((HeckeReciprocalBound.bound 3)⁻¹ / 2)⁻¹ := inv_anti₀ hβ2 h3
    _ = 2 * HeckeReciprocalBound.bound 3 := by rw [inv_div, div_inv_eq_mul]

/-- **Pointwise convergence on `Re s = 3`:** `1/R_k(s) → OpenAI's reciprocal of `η₀` at `s`. -/
theorem line_tendsto (levels : ℕ → PhotonLevel photonTargetEta0) {A α : ℝ} (hα : α < 2)
    (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop) {s : ℂ} (hs : s.re = 3) :
    Tendsto (fun k => ((levels k).R s)⁻¹) atTop (𝓝 (HeckeReciprocal.reciprocal η₀ s)) := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have h1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hL : LFunction η₀ s ≠ 0 := LFunction_ne_zero_of_one_lt_re η₀ (by rw [hs]; norm_num)
  have hA := A_nonneg levels hS
  have hb := bEta0_bound_of_levels levels hS hN
  have hR : Tendsto (fun k => (levels k).R s) atTop (𝓝 (LFunction η₀ s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg _)
      (fun k => norm_R_sub_L_le (levels k) hα hA (hS k) hb hs) (err_tendsto levels A α hN hq)
  rw [HeckeReciprocal.reciprocal_eq_inv η₀ h0 h1]
  exact hR.inv₀ hL

/-- **Photon levels over OpenAI's `ℤ[ω]` target as OpenAI-chain input.** `G_k(s) = 1/R_k(s)`.

Hypotheses: a uniform coefficient bound `‖S_k(n)‖ ≤ A n^α` (`n ≥ 1`) with `α < 2`, windows `N_k → ∞`, and
levels `q_k → ∞`. -/
def signalTowerOfPhotonLevels (levels : ℕ → PhotonLevel photonTargetEta0) {A α : ℝ} (hα : α < 2)
    (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop) : SignalTower η₀ where
  G k s := ((levels k).R s)⁻¹
  line_measurable k := (line_continuous (levels k) hα (hS k)).measurable.inv
  M := 2 * HeckeReciprocalBound.bound 3
  line_bound := eventually_line_bound levels hα hS hN hq
  line_tendsto _ hs := line_tendsto levels hα hS hN hq hs

/-- **RH from window bounds at `½` on the photon levels**, through OpenAI's η₀ chain. -/
theorem riemannHypothesis_of_photonLevels (levels : ℕ → PhotonLevel photonTargetEta0) {A α : ℝ}
    (hα : α < 2) (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hwin : ∀ ω : ℝ, 0 < ω → ∃ B X : ℝ, 0 < X ∧
      (signalTowerOfPhotonLevels levels hα hS hN hq).WindowBound 0 0 ω B X) :
    RiemannHypothesis := by
  apply PhotonSignal.riemannHypothesis_of_eta0_signal 0
  intro ω hω
  obtain ⟨B, X, hX, h⟩ := hwin ω hω
  exact (signalTowerOfPhotonLevels levels hα hS hN hq).signal_isBigO hX h

end Bridge.PhotonLevelSignal

end

end OAI

#print axioms OAI.Bridge.PhotonLevelSignal.norm_R_sub_L_le
#print axioms OAI.Bridge.PhotonLevelSignal.signalTowerOfPhotonLevels
#print axioms OAI.Bridge.PhotonLevelSignal.riemannHypothesis_of_photonLevels
#print axioms OAI.Bridge.PhotonLevelSignal.F_eq_LSeries
#print axioms OAI.Bridge.PhotonLevelSignal.LFunction_eta0_eq_LSeries
