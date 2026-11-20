-- VENDORED from intake/raw/plans_2026-11-19/heat_step/SecondDiffDoor.lean@e01500190 (whole file, sealed as it is; source sha256 c5eb219d43aa8e5f724549f906867c7a9a1627b954379a809ae1cac9038d560a): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov19.BoundGivesHeat

/-!
# The second-difference door: one step, no prime

The far pairing `Q(S)` of a short symmetric pole-free piece with its translate by `S`. Mathlib's `RiemannHypothesis` holds
exactly when, for one step `h > 0`, the second differences `Q(S + h) + Q(S − h) − 2Q(S)` are bounded above beyond some
distance (`rh_iff_secondDiff`). The step is any positive real; the one-prime door is the step `2 log q`
(`secondDiff_of_ramanujanAt`). The proof is that of `RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt` with the Hecke step
taken out: a bounded second difference keeps `Q` below a quadratic in `S` (`pairAt_le_sq_of_secondDiff`), the one-sided
bound of the sealed far-pairing door with `σ = 1`. Under RH the pairing is bounded on both sides, by the dilation door's
bound and by photon-free positivity (`abs_pairAt_le_of_rh`), so its second differences are.
-/

set_option autoImplicit false
noncomputable section

namespace RH.SecondDiffDoor

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep RH.Thesis RH.Thesis.PhotonFree RH.OneSided RH.LevinsonReflection RH.BoundGivesHeat
open scoped ContDiff

/-- The far pairing's second difference along the step `h` is bounded above beyond some distance, for every short
nonnegative symmetric piece. The input of the second-difference door. -/
def SecondDiffBounded (h : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 / 8 → ∀ φ : ℝ → ℝ, IsBump 0 a φ → (∀ w, 0 ≤ φ w) → (∀ w, φ (a - w) = φ w) →
    ∃ D S0 : ℝ, ∀ S : ℝ, S0 ≤ S →
      pairAt (cen a φ) (S + h) + pairAt (cen a φ) (S - h) - 2 * pairAt (cen a φ) S ≤ D

/-- **A bounded second difference keeps the far pairing below a quadratic.** -/
theorem pairAt_le_sq_of_secondDiff {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (ha : 0 < a) {h D S0 : ℝ}
    (hh : 0 < h)
    (hS : ∀ S : ℝ, S0 ≤ S → pairAt (cen a φ) (S + h) + pairAt (cen a φ) (S - h) - 2 * pairAt (cen a φ) S ≤ D) :
    ∃ A T0 : ℝ, 1 ≤ T0 ∧ ∀ x : ℝ, T0 ≤ x →
      pairAt (cen a φ) (Real.log x + (a + 1 / 8)) ≤ A * (Real.log x / h + 1) ^ 2 := by
  set Q := pairAt (cen a φ) with hQ
  set B0 := max (S0 + h) (a + 1 / 8) with hB0
  have hB1 : a + 1 / 8 ≤ B0 := le_max_right _ _
  have hB2 : S0 + h ≤ B0 := le_max_left _ _
  set D' := max D 0 with hD'
  have hD'0 : 0 ≤ D' := le_max_right _ _
  obtain ⟨K, hK⟩ := pairAt_bounded hφ ha (X := Real.exp (B0 - (a + 1 / 8) + 2 * h))
    (Real.one_le_exp (by linarith))
  have hKu : ∀ u : ℝ, B0 ≤ u → u ≤ B0 + 2 * h → |Q u| ≤ K := fun u h1 h2 => by
    have := hK (Real.exp (u - (a + 1 / 8))) (Real.one_le_exp (by linarith)) (Real.exp_le_exp.mpr (by linarith))
    rwa [Real.log_exp, sub_add_cancel] at this
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hKu B0 le_rfl (by linarith))
  refine ⟨3 * K + D', Real.exp (B0 - (a + 1 / 8)), Real.one_le_exp (by linarith), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlx : B0 - (a + 1 / 8) ≤ Real.log x := by
    rw [← Real.log_exp (B0 - (a + 1 / 8))]; exact Real.log_le_log (Real.exp_pos _) hx
  set t := Real.log x + (a + 1 / 8) - B0 with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  set n := ⌊t / h⌋₊ with hn
  have hn1 : (n : ℝ) ≤ t / h := Nat.floor_le (div_nonneg ht0 hh.le)
  have hn2 : t / h < n + 1 := Nat.lt_floor_add_one _
  have hnL : (n : ℝ) * h ≤ t := by rwa [le_div_iff₀ hh] at hn1
  have hnL' : t < ((n : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at hn2
  set S1 := B0 + t - n * h with hS1
  set e : ℕ → ℝ := fun k => Q (S1 + (k : ℝ) * h) with he
  have hrec : ∀ k, e (k + 2) + e k - 2 * e (k + 1) ≤ D' := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 := hS (S1 + ((k : ℝ) + 1) * h) (by rw [hS1]; nlinarith)
    simp only [he]
    rw [show S1 + ((k + 2 : ℕ) : ℝ) * h = S1 + ((k : ℝ) + 1) * h + h by push_cast; ring,
      show S1 + (k : ℝ) * h = S1 + ((k : ℝ) + 1) * h - h by ring,
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    exact h2.trans (le_max_left _ _)
  have hq2 := seq_le_quadratic hD'0 hrec n
  have he0 : |e 0| ≤ K := by
    simp only [he, Nat.cast_zero, zero_mul, add_zero]
    exact hKu S1 (by rw [hS1]; linarith) (by rw [hS1]; nlinarith)
  have he1 : |e 1| ≤ K := by
    simp only [he, Nat.cast_one, one_mul]
    exact hKu (S1 + h) (by rw [hS1]; linarith) (by rw [hS1]; nlinarith)
  have hen : e n = Q (Real.log x + (a + 1 / 8)) := by
    simp only [he]; congr 1; rw [hS1, ht]; ring
  rw [← hen]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : e 1 - e 0 ≤ 2 * K := by
    have := (abs_le.mp he0).1; have := (abs_le.mp he1).2; linarith
  have hb1 : e n ≤ K + n * (2 * K) + (n : ℝ) ^ 2 * D' := by
    have := (abs_le.mp he0).2
    nlinarith [mul_le_mul_of_nonneg_left hd hn0]
  have hb2 : K + n * (2 * K) + (n : ℝ) ^ 2 * D' ≤ (3 * K + D') * ((n : ℝ) + 1) ^ 2 := by
    nlinarith [mul_nonneg hK0 (sq_nonneg (n : ℝ)), mul_nonneg hD'0 hn0, mul_nonneg hK0 hn0]
  have htx : t / h ≤ Real.log x / h := div_le_div_of_nonneg_right (by rw [ht]; linarith) hh.le
  have hb3 : ((n : ℝ) + 1) ^ 2 ≤ (Real.log x / h + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc e n ≤ (3 * K + D') * ((n : ℝ) + 1) ^ 2 := hb1.trans hb2
    _ ≤ (3 * K + D') * (Real.log x / h + 1) ^ 2 := mul_le_mul_of_nonneg_left hb3 (by positivity)

/-- The one-sided bound of the far-pairing door from a bounded second difference: `Q(log x + a + 1/8) ≤ C x^e`. -/
theorem pairAt_le_rpow_of_secondDiff {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (ha : 0 < a) {h D S0 : ℝ}
    (hh : 0 < h)
    (hS : ∀ S : ℝ, S0 ≤ S → pairAt (cen a φ) (S + h) + pairAt (cen a φ) (S - h) - 2 * pairAt (cen a φ) S ≤ D)
    {e : ℝ} (he : 0 < e) :
    ∃ C T0 : ℝ, ∀ x : ℝ, T0 ≤ x → pairAt (cen a φ) (Real.log x + (a + 1 / 8)) ≤ C * x ^ e := by
  obtain ⟨A, T0, hT0, hA⟩ := pairAt_le_sq_of_secondDiff hφ ha hh hS
  set B := 2 / (e * h) + 1 with hB
  refine ⟨max A 0 * B ^ 2, T0, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans hT0 hx
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hr1 : 1 ≤ x ^ (e / 2) := Real.one_le_rpow hx1 (by positivity)
  have hlog : Real.log x ≤ x ^ (e / 2) / (e / 2) := Real.log_le_rpow_div hx0.le (by positivity)
  have h1 : Real.log x / h + 1 ≤ B * x ^ (e / 2) := by
    have : Real.log x / h ≤ 2 / (e * h) * x ^ (e / 2) := by
      rw [div_le_iff₀ hh]
      calc Real.log x ≤ x ^ (e / 2) / (e / 2) := hlog
        _ = 2 / (e * h) * x ^ (e / 2) * h := by field_simp
    rw [hB]; nlinarith
  have hsq : (x ^ (e / 2)) ^ 2 = x ^ e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h2 : (Real.log x / h + 1) ^ 2 ≤ B ^ 2 * x ^ e := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  calc pairAt (cen a φ) (Real.log x + (a + 1 / 8)) ≤ A * (Real.log x / h + 1) ^ 2 := hA x hx
    _ ≤ max A 0 * (Real.log x / h + 1) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max A 0 * (B ^ 2 * x ^ e) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    _ = max A 0 * B ^ 2 * x ^ e := by ring

/-- **The second difference gives zero-freeness right of the line.** -/
theorem zeta_ne_zero_of_secondDiff {h : ℝ} (hh : 0 < h) (H : SecondDiffBounded h) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1]
    exact riemannZeta_one_ne_zero
  have hden : 0 < |s.im| + 1 := by positivity
  have ha : 0 < min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := lt_min (by norm_num) (by positivity)
  obtain ⟨a, haeq⟩ : ∃ a : ℝ, a = min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := ⟨_, rfl⟩
  rw [← haeq] at ha
  have ha8 : a ≤ 1 / 8 := haeq ▸ min_le_left _ _
  have ha1 : a ≤ 1 / (|s.im| + 1) := haeq ▸ min_le_right _ _
  have haim : a * |s.im| ≤ 1 := by
    have h1 : a * |s.im| ≤ 1 / (|s.im| + 1) * |s.im| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    have h2 : 1 / (|s.im| + 1) * |s.im| ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hden]
      linarith
    linarith
  obtain ⟨φ, hφ, hnn, hmid0, hsym⟩ := exists_symm_nonneg_bump ha
  have hp := isBump_polePiece hφ
  have hr := isBump_reflect hp
  have hlen : a + a + 2 * (1 / 8 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have he : 0 < (s.re - 1 / 2) / 2 := by linarith
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    linarith
  obtain ⟨D, S0, hD⟩ := H a ha ha8 φ hφ hnn hsym
  obtain ⟨C, T0, hC⟩ := pairAt_le_rpow_of_secondDiff hφ ha hh hD he
  refine zeta_ne_zero_of_oneSided_far hr hp ha ha (by norm_num : (0 : ℝ) < 1 / 8) hlen 1 (Or.inl rfl)
    ((s.re - 1 / 2) / 2) he ⟨C, T0, fun x hx => ?_⟩ s (by linarith) ?_
  · rw [one_mul, show (fun w => polePiece φ (a - w)) = polePiece φ from funext (polePiece_symm hsym),
      ← pairAt_cen hφ ha]
    exact hC x hx
  · have hv1 : ContDiff ℝ 1 (polePiece φ) := hp.smooth.of_le (by exact_mod_cast le_top)
    have hXc : Continuous (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ)) :=
      continuous_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
    have hX'c : Continuous (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) :=
      continuous_crossCorr_deriv hr.continuous hr.hasCompactSupport (contDiff_one_deriv_of_smooth hp.smooth)
        hp.hasCompactSupport
    have hX : ∀ r, HasDerivAt (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
        (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ)) r) r :=
      hasDerivAt_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
    rw [dilMult_kap_eq hXc hX'c hX (a + 1 / 8) (by linarith) (crossCorr_zero_left hr hp (by linarith))
        (crossCorr_zero_right hr hp (by linarith)) s,
      integral_cexp_shift_eq_lap (X := crossCorr (fun w => polePiece φ (a - w)) (polePiece φ)) (c := a + 1 / 8)
        (L := a + a + 2 * (1 / 8)) (fun r hr' => crossCorr_zero_left hr hp (by linarith))
        (fun r hr' => crossCorr_zero_right hr hp (by linarith)) (s - 1 / 2),
      lap_crossCorr hr hp, lap_reflect, neg_neg, lap_polePiece hφ]
    have hq' : (s - 1 / 2) ^ 2 - 1 / 4 ≠ 0 := by
      have e : (s - 1 / 2) ^ 2 - 1 / 4 = s * (s - 1) := by ring
      rw [e]
      exact mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have him : (s - 1 / 2).im = s.im := by simp
    have hlap : lap φ (s - 1 / 2) ≠ 0 := lap_ne_zero hφ hnn hmid0 (s - 1 / 2) (by rw [him]; exact haim)
    exact mul_ne_zero (neg_ne_zero.mpr hs0) (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hq' hlap)) (mul_ne_zero hq' hlap)))

/-- **Door.** A bounded second difference of the far pairing along one step `h > 0` gives Mathlib's
`RiemannHypothesis`. -/
theorem riemannHypothesis_of_secondDiff {h : ℝ} (hh : 0 < h) (H : SecondDiffBounded h) : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => zeta_ne_zero_of_secondDiff hh H s hs)

/-! ### The converse -/

/-- Under RH the far pairing of a short symmetric pole-free piece is bounded on both sides beyond its width: above by the
dilation door's bound, below by photon-free positivity. -/
theorem abs_pairAt_le_of_rh (hRH : _root_.RiemannHypothesis) {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (ha : 0 < a)
    (hsym : ∀ w, φ (a - w) = φ w) {S : ℝ} (hS : a < S) :
    |pairAt (cen a φ) S| ≤ (weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2 := by
  have hpos : PhotonFreePositivity := fun x hx g hg hp =>
    RH.HeatStep.weilForm_nonneg_of_paysHeat hx (RH.HeatStep.paysHeat_of_rh hRH x) hg hp
  have hup := weilSB_le_of_dilationRamanujan (dilationRamanujan_of_riemannHypothesis hRH) hφ ha hsym hS
  have hlo := neg_weilSB_le_of_photonFree hpos hφ ha hS
  rw [show (fun w => polePiece φ (a - w)) = polePiece φ from funext (polePiece_symm hsym)] at hup hlo
  rw [pairAt_cen hφ ha, show (fun w => polePiece φ (a - w)) = polePiece φ from funext (polePiece_symm hsym)]
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- Under RH the second difference along every step is bounded. -/
theorem secondDiff_of_rh (hRH : _root_.RiemannHypothesis) (h : ℝ) : SecondDiffBounded h := by
  intro a ha _ φ hφ _ hsym
  set M := (weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2
  refine ⟨4 * M, a + |h| + 1, fun S hS => ?_⟩
  have hh := abs_nonneg h
  have h1 := abs_pairAt_le_of_rh hRH hφ ha hsym (S := S + h) (by linarith [neg_abs_le h])
  have h2 := abs_pairAt_le_of_rh hRH hφ ha hsym (S := S - h) (by linarith [le_abs_self h])
  have h3 := abs_pairAt_le_of_rh hRH hφ ha hsym (S := S) (by linarith)
  have := (abs_le.mp h1).2; have := (abs_le.mp h2).2; have := (abs_le.mp h3).1
  have hM : M = (weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2 := rfl
  linarith

/-- **Mathlib's `RiemannHypothesis` holds exactly when the far pairing's second difference along one step `h > 0` is
bounded above.** -/
theorem rh_iff_secondDiff {h : ℝ} (hh : 0 < h) : _root_.RiemannHypothesis ↔ SecondDiffBounded h :=
  ⟨fun hRH => secondDiff_of_rh hRH h, riemannHypothesis_of_secondDiff hh⟩

/-- The one-prime door is the step `2 log q`: the window bound at the prime `q` bounds the second difference. -/
theorem secondDiff_of_ramanujanAt {q : ℕ} (hq : q.Prime) (H : RamanujanAt q) :
    SecondDiffBounded (2 * Real.log q) := fun a ha _ φ hφ _ hsym =>
  ⟨2 * (pairAt (cen a φ) 0 - pairAt (cen a φ) (2 * Real.log q)), 0, fun S _ =>
    pairAt_secondDiff_le hq H hφ ha hsym S⟩

end RH.SecondDiffDoor

#print axioms RH.SecondDiffDoor.pairAt_le_sq_of_secondDiff
#print axioms RH.SecondDiffDoor.riemannHypothesis_of_secondDiff
#print axioms RH.SecondDiffDoor.abs_pairAt_le_of_rh
#print axioms RH.SecondDiffDoor.rh_iff_secondDiff
#print axioms RH.SecondDiffDoor.secondDiff_of_ramanujanAt
