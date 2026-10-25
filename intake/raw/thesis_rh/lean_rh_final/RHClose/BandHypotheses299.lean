import RHClose.ArchKernel45
import RiemannHypothesis.BandKernel

/-!
# BandHypotheses299 -- `hδ` and `hS` at `(2.99, 45, 45)` discharged in the kernel

`RiemannHypothesis.BandKernel.stability_band_299` takes three hypotheses: the
block pencil `hM`, `hδ : tailLoss ≤ farFloor`, and
`hS : crossConst² ≤ lam·(farFloor − tailLoss)`.  `RHClose.ArchKernel45` proves the
analytic core `archKernel 45 > √2·log 2 = 2·combMass(2.99)`.  This module makes
it quantitative and discharges `hδ` and `hS` exactly as `BandKernel` states them,
so stability on `(1, 2.99]` rests on `hM` alone.

Numbers: `a = halfWidth(2.99) = log(2.99)/2 < 11/20` (`exp(11/10) > 2.99`, seven Taylor
terms); `mbar(2.99, 45) ≤ 10⁵` (`termK n 45 ≤ (45/2)²/(n+¼)³ ≤ 32400/(n+1)²`, summed via
`∑' 1/(n+1)² = π²/6`); `farFloor(2.99, 45) > 2/25` (`archKernel 45 > −5.48 + 6.6`,
`√2·log 2 < 1.04`); `tailCos ≤ (21/20)·2·(99/4)⁹⁰/90! < 3/10¹²` (`90!` exact via
`norm_num`'s `Nat.factorial` extension), so `tailLoss < 10⁻¹⁵` and `crossConst < 10⁻⁵`;
`crossConst² < 10⁻¹⁰ < lam·(2/25 − 10⁻¹⁵)`.
-/

set_option maxHeartbeats 4000000

namespace RHClose.BandHypotheses299

open RiemannHypothesis RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate
open RiemannHypothesis.MatrixBlock RiemannHypothesis.BandKernel
open RHClose.ArchKernel45 RiemannHypothesis.LevyEnergy

noncomputable section

/-! ## Helper: `halfWidth (2.99) < 11/20` -/

/-- `halfWidth (2.99) < 11/20`, i.e. `log(2.99) < 11/10`, from `exp(11/10) > 2.99`
(`Real.sum_le_exp_of_nonneg` truncated at seven terms, `norm_num`). -/
theorem halfWidth_299_lt : halfWidth (299 / 100) < 11 / 20 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (11 : ℝ) / 10) (by norm_num) 7
  have hval : (299 / 100 : ℝ)
      < ∑ i ∈ Finset.range 7, (11 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hexp : (299 / 100 : ℝ) < Real.exp (11 / 10) := lt_of_lt_of_le hval hsum
  have hlog : Real.log (299 / 100 : ℝ) < 11 / 10 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  unfold halfWidth
  linarith

/-! ## Helper: the tail series `termK n 45` and its sum, bounded above -/

/-- `termK n 45 ≤ 32400/(n+1)²`:
`termK n τ = (τ/2)²/[(n+¼)((n+¼)²+(τ/2)²)] ≤ (τ/2)²/(n+¼)³`
(drop the nonneg `(τ/2)²` summand from the denominator), then `(n+1)² ≤ 64(n+¼)³` for every
`n ≥ 0` (`64(n+¼)³ − (n+1)² = 64n³ + 47n² + 10n ≥ 0`, equality at `n = 0`). -/
theorem termK_45_le (n : ℕ) : termK n 45 ≤ (32400 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set a : ℝ := (n : ℝ) + 1 / 4 with ha_def
  have ha : (0 : ℝ) < a := by rw [ha_def]; linarith
  have hc : (0 : ℝ) < a ^ 2 + (45 / 2 : ℝ) ^ 2 := by positivity
  have hkey : termK n 45 = (45 / 2 : ℝ) ^ 2 / (a * (a ^ 2 + (45 / 2 : ℝ) ^ 2)) := by
    unfold termK
    rw [← ha_def]
    field_simp
    ring
  rw [hkey]
  have hstep1 : (45 / 2 : ℝ) ^ 2 / (a * (a ^ 2 + (45 / 2 : ℝ) ^ 2))
      ≤ (45 / 2 : ℝ) ^ 2 / a ^ 3 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [sq_nonneg (45 / 2 : ℝ), ha]
  have hstep2 : (45 / 2 : ℝ) ^ 2 / a ^ 3 ≤ (32400 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ha_def]
    nlinarith [hn, sq_nonneg (n : ℝ)]
  linarith [hstep1, hstep2]

/-- `∑' n, 1/(n+1)² = π²/6` as a `HasSum`, via `hasSum_zeta_two` shifted by one index
(`hasSum_nat_add_iff'`; the dropped `n = 0` term of the unshifted series is `1/0² = 0`). -/
theorem hasSum_inv_succ_sq :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h :=
    (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero] at h
  norm_num at h
  simpa [one_div] using h

/-- `∑' n, 1/(n+1)² = π²/6`, the value form of `hasSum_inv_succ_sq`. -/
theorem tsum_inv_succ_sq_eq : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 :=
  hasSum_inv_succ_sq.tsum_eq

/-- `mbar (2.99, 45) ≤ 10⁵`: the `4·combMass` branch is `< 2.1 ≤ 10⁵`
(`two_combMass_299_eq`, `sqrt2_mul_log2_lt`); the `archKernel 45 − archKernel 0` branch is
`∑' n, termK n 45 ≤ 32400·∑' n, 1/(n+1)² = 5400π² < 100000` (`Real.pi_lt_d2`). -/
theorem mbar_299_le : mbar (299 / 100) 45 ≤ 100000 := by
  unfold mbar
  apply max_le
  · have h1 := archKernel_series 45
    have hcomp : Summable (fun n : ℕ => (32400 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
      simpa [mul_one_div] using hasSum_inv_succ_sq.summable.mul_left 32400
    have htail : (∑' n : ℕ, termK n 45) ≤ ∑' n : ℕ, (32400 : ℝ) / ((n : ℝ) + 1) ^ 2 :=
      Summable.tsum_le_tsum termK_45_le (summable_termK 45) hcomp
    have hval : (∑' n : ℕ, (32400 : ℝ) / ((n : ℝ) + 1) ^ 2)
        = 32400 * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n => by ring
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have : (32400 : ℝ) * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 100000 := by
      rw [tsum_inv_succ_sq_eq]
      nlinarith [hpi, hpi_pos]
    linarith [h1, htail, hval, this]
  · have h := two_combMass_299_eq
    have hs := sqrt2_mul_log2_lt
    linarith [h, hs]

/-- `farFloor (2.99, 45) > 2/25`: `archKernel 45 = archKernel 0 + Σ' termK n 45 >
−5.48 + 6.6 = 1.12`; `2·combMass(2.99) = √2·log 2 < 1.04`; `1.12 − 1.04 = 0.08 = 2/25`. -/
theorem farFloor_299_gt : (2 / 25 : ℝ) < StabilityBand.farFloor (299 / 100) 45 := by
  unfold StabilityBand.farFloor
  rw [two_combMass_299_eq]
  have hseries := archKernel_series 45
  have h0 := archKernel_zero_gt
  have htail := termK_tsum_ge
  have hsqrt := sqrt2_mul_log2_lt
  linarith [hseries, h0, htail, hsqrt]

/-! ## Helpers for `tailLoss`/`crossConst`: `a := halfWidth(2.99) < 11/20`, the tail
constants at `(T, J) = (45, 45)`, and `coshBound` -/

/-- `√(2·halfWidth(2.99)) < 21/20` (`(21/20)² = 441/400 > 1.1 > 2·halfWidth(2.99)`). -/
theorem sqrt_two_halfWidth_299_lt : Real.sqrt (2 * halfWidth (299 / 100)) < 21 / 20 := by
  refine (Real.sqrt_lt' (by norm_num)).mpr ?_
  nlinarith [halfWidth_299_lt]

/-- `cosh(halfWidth(2.99)/2) < 3` (`cosh x ≤ exp(x²/2)`, `x²/2 ≤ (11/40)²/2 < 1`,
`exp t ≤ exp 1 < 3` for `t ≤ 1`, `Real.exp_one_lt_three`). -/
theorem cosh_halfWidth_299_lt : Real.cosh (halfWidth (299 / 100) / 2) < 3 := by
  have ha0 : (0 : ℝ) ≤ halfWidth (299 / 100) := ConcreteLevels.halfWidth_nonneg (by norm_num)
  have h1 : Real.cosh (halfWidth (299 / 100) / 2)
      ≤ Real.exp ((halfWidth (299 / 100) / 2) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
  have h2 : (halfWidth (299 / 100) / 2) ^ 2 / 2 ≤ 1 := by
    nlinarith [halfWidth_299_lt, ha0]
  have h3 : Real.exp ((halfWidth (299 / 100) / 2) ^ 2 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2
  linarith [h1, h3, Real.exp_one_lt_three]

/-- `coshBound(halfWidth(2.99)) < 63/20` (`√(2a) < 21/20`, `cosh(a/2) < 3`). -/
theorem coshBound_299_lt : coshBound (halfWidth (299 / 100)) < 63 / 20 := by
  unfold coshBound
  have hsqrt := sqrt_two_halfWidth_299_lt
  have hsqrtnn : (0 : ℝ) ≤ Real.sqrt (2 * halfWidth (299 / 100)) := Real.sqrt_nonneg _
  have hcosh := cosh_halfWidth_299_lt
  have hcoshnn : (0 : ℝ) ≤ Real.cosh (halfWidth (299 / 100) / 2) := (Real.cosh_pos _).le
  nlinarith [hsqrt, hsqrtnn, hcosh, hcoshnn]

/-- `(99/4)^90/90! < 1/10¹²` — the super-exponential Taylor-tail floor at `(T,J) = (45,45)`.
`norm_num`'s `Nat.factorial` extension computes `90!` exactly. -/
theorem pow_factorial_299_lt :
    ((99 : ℝ) / 4) ^ (2 * 45) / (Nat.factorial (2 * 45) : ℝ) < 1 / 10 ^ 12 := by
  norm_num [Nat.factorial]

/-- `2/90! < 1/10¹¹` — the (much cruder, since `(a/2)^90 ≤ 1` needs no exponential growth
factor) floor used for `tailCosh`. -/
theorem two_div_factorial_299_lt : (2 : ℝ) / (Nat.factorial (2 * 45) : ℝ) < 1 / 10 ^ 11 := by
  norm_num [Nat.factorial]

/-- `tailCos(halfWidth(2.99), 45, 45) ≤ 3/10¹²`: `45·halfWidth(2.99) ≤ 99/4`, so
`(45a)^90 ≤ (99/4)^90`, and `√(2a) < 21/20`. -/
theorem tailCos_299_le : tailCos (halfWidth (299 / 100)) 45 45 ≤ (3 : ℝ) / 10 ^ 12 := by
  have ha0 : (0 : ℝ) ≤ halfWidth (299 / 100) := ConcreteLevels.halfWidth_nonneg (by norm_num)
  have hb : (45 : ℝ) * halfWidth (299 / 100) ≤ 99 / 4 := by nlinarith [halfWidth_299_lt]
  have hbnn : (0 : ℝ) ≤ 45 * halfWidth (299 / 100) := by positivity
  have hpow : (45 * halfWidth (299 / 100)) ^ (2 * 45) ≤ ((99 : ℝ) / 4) ^ (2 * 45) :=
    pow_le_pow_left₀ hbnn hb (2 * 45)
  have hden : (0 : ℝ) < (Nat.factorial (2 * 45) : ℝ) := by positivity
  have hnum : (45 * halfWidth (299 / 100)) ^ (2 * 45) / (Nat.factorial (2 * 45) : ℝ)
      < 1 / 10 ^ 12 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right hpow hden.le) pow_factorial_299_lt
  have hnumnn :
      (0 : ℝ) ≤ (45 * halfWidth (299 / 100)) ^ (2 * 45) / (Nat.factorial (2 * 45) : ℝ) := by
    positivity
  have hsqrt := sqrt_two_halfWidth_299_lt
  have hsqrtnn : (0 : ℝ) ≤ Real.sqrt (2 * halfWidth (299 / 100)) := Real.sqrt_nonneg _
  unfold tailCos
  rw [show (2 : ℝ) * (45 * halfWidth (299 / 100)) ^ (2 * 45) / (Nat.factorial (2 * 45) : ℝ)
      = 2 * ((45 * halfWidth (299 / 100)) ^ (2 * 45) / (Nat.factorial (2 * 45) : ℝ)) by ring]
  nlinarith [hsqrt, hsqrtnn, hnum, hnumnn]

/-- `tailCosh(halfWidth(2.99), 45) ≤ 1/10¹¹`: `0 ≤ halfWidth(2.99)/2 ≤ 1`, so
`(a/2)^90 ≤ 1`, and `√(2a) < 21/20`. -/
theorem tailCosh_299_le : tailCosh (halfWidth (299 / 100)) 45 ≤ (1 : ℝ) / 10 ^ 11 := by
  have ha0 : (0 : ℝ) ≤ halfWidth (299 / 100) := ConcreteLevels.halfWidth_nonneg (by norm_num)
  have hh : halfWidth (299 / 100) / 2 ≤ 1 := by nlinarith [halfWidth_299_lt]
  have hhnn : (0 : ℝ) ≤ halfWidth (299 / 100) / 2 := by positivity
  have hpow : (halfWidth (299 / 100) / 2) ^ (2 * 45) ≤ (1 : ℝ) ^ (2 * 45) :=
    pow_le_pow_left₀ hhnn hh (2 * 45)
  have hpow' : (halfWidth (299 / 100) / 2) ^ (2 * 45) ≤ 1 := by simpa using hpow
  have hden : (0 : ℝ) < (Nat.factorial (2 * 45) : ℝ) := by positivity
  have hnum : (2 : ℝ) * (halfWidth (299 / 100) / 2) ^ (2 * 45) / (Nat.factorial (2 * 45) : ℝ)
      ≤ 2 / (Nat.factorial (2 * 45) : ℝ) := by
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith [hpow']
  have hnumnn : (0 : ℝ) ≤ (2 : ℝ) * (halfWidth (299 / 100) / 2) ^ (2 * 45)
      / (Nat.factorial (2 * 45) : ℝ) := by positivity
  have hfact := two_div_factorial_299_lt
  have hsqrt := sqrt_two_halfWidth_299_lt
  have hsqrtnn : (0 : ℝ) ≤ Real.sqrt (2 * halfWidth (299 / 100)) := Real.sqrt_nonneg _
  unfold tailCosh
  nlinarith [hsqrt, hsqrtnn, hnum, hnumnn, hfact]

/-- `tailLoss < 10⁻¹⁵` at `(2.99, 45, 45)`: `tailCos² < 9/10²⁴`, `mbar ≤ 10⁵`, so
`45·tailCos²·mbar < 3/10¹⁵ < π/10¹⁵` (`Real.pi_gt_three`). -/
theorem tailLoss_299_lt :
    tailLoss (halfWidth (299 / 100)) (299 / 100) 45 45 < 1 / 10 ^ 15 := by
  unfold tailLoss
  have htc := tailCos_299_le
  have htcnn : (0 : ℝ) ≤ tailCos (halfWidth (299 / 100)) 45 45 :=
    tailCos_nonneg (ConcreteLevels.halfWidth_nonneg (by norm_num)) (by norm_num) 45
  have hmb := mbar_299_le
  have hmbnn : (0 : ℝ) ≤ mbar (299 / 100 : ℝ) 45 := mbar_nonneg _ _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsq : tailCos (halfWidth (299 / 100)) 45 45 ^ 2 ≤ 9 / 10 ^ 24 := by
    have h := pow_le_pow_left₀ htcnn htc 2
    have h2 : ((3 : ℝ) / 10 ^ 12) ^ 2 = 9 / 10 ^ 24 := by norm_num
    linarith [h, h2]
  have hprod : (45 : ℝ) * tailCos (halfWidth (299 / 100)) 45 45 ^ 2 * mbar (299 / 100) 45
      ≤ 3 / 10 ^ 15 := by
    have hstep := mul_le_mul hsq hmb hmbnn (by norm_num : (0 : ℝ) ≤ 9 / 10 ^ 24)
    nlinarith [hstep]
  rw [div_lt_iff₀ hpi_pos]
  linarith [hprod, hpi]

/-- `crossConst < 10⁻⁵` at `(2.99, 45, 45)`: the `coshBound·tailCosh` term is
`< 1/10⁹` (dominated by `tailCosh ≤ 1/10¹¹`); the `√(2a)·tailCos·mbar/π` term is
`≤ 4725/10⁹` (`45·(21/20)·(3/10¹²)·10⁵ = 14175/10⁹`, divided by `π > 3`); the sum is
`< 4726/10⁹ < 10⁻⁵`. -/
theorem crossConst_299_lt :
    crossConst (halfWidth (299 / 100)) (299 / 100) 45 45 < 1 / 10 ^ 5 := by
  unfold crossConst
  have ha0 : (0 : ℝ) ≤ halfWidth (299 / 100) := ConcreteLevels.halfWidth_nonneg (by norm_num)
  have hcb := coshBound_299_lt
  have hcbnn : (0 : ℝ) ≤ coshBound (halfWidth (299 / 100)) := coshBound_nonneg _
  have htch := tailCosh_299_le
  have htchnn : (0 : ℝ) ≤ tailCosh (halfWidth (299 / 100)) 45 := tailCosh_nonneg ha0 45
  have hA : 2 * coshBound (halfWidth (299 / 100)) * tailCosh (halfWidth (299 / 100)) 45
      < 1 / 10 ^ 9 := by
    nlinarith [hcb, hcbnn, htch, htchnn]
  have hsqrt := sqrt_two_halfWidth_299_lt
  have hsqrtnn : (0 : ℝ) ≤ Real.sqrt (2 * halfWidth (299 / 100)) := Real.sqrt_nonneg _
  have htc := tailCos_299_le
  have htcnn : (0 : ℝ) ≤ tailCos (halfWidth (299 / 100)) 45 45 :=
    tailCos_nonneg ha0 (by norm_num) 45
  have hmb := mbar_299_le
  have hmbnn : (0 : ℝ) ≤ mbar (299 / 100 : ℝ) 45 := mbar_nonneg _ _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hst : Real.sqrt (2 * halfWidth (299 / 100)) * tailCos (halfWidth (299 / 100)) 45 45
      ≤ (21 / 20) * (3 / 10 ^ 12) :=
    mul_le_mul hsqrt.le htc htcnn (by norm_num)
  have hstnn : (0 : ℝ)
      ≤ Real.sqrt (2 * halfWidth (299 / 100)) * tailCos (halfWidth (299 / 100)) 45 45 :=
    mul_nonneg hsqrtnn htcnn
  have hst2 : Real.sqrt (2 * halfWidth (299 / 100)) * tailCos (halfWidth (299 / 100)) 45 45
        * mbar (299 / 100) 45
      ≤ (21 / 20) * (3 / 10 ^ 12) * 100000 :=
    mul_le_mul hst hmb hmbnn (by positivity)
  set B : ℝ := (45 : ℝ) * Real.sqrt (2 * halfWidth (299 / 100))
      * tailCos (halfWidth (299 / 100)) 45 45 * mbar (299 / 100) 45 with hB_def
  have hB : B ≤ 14175 / 10 ^ 9 := by rw [hB_def]; nlinarith [hst2]
  have hBnn : (0 : ℝ) ≤ B := by
    rw [hB_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsqrtnn) htcnn) hmbnn
  have hBpi : B / Real.pi ≤ 4725 / 10 ^ 9 := by
    have hstep : B / Real.pi ≤ B / 3 := div_le_div_of_nonneg_left hBnn (by norm_num) hpi.le
    linarith [hstep, hB]
  linarith [hA, hBpi]

/-- **`hδ` at the base instance.** `tailLoss < 10⁻¹⁵ < 2/25 < farFloor` (`tailLoss_299_lt`,
`farFloor_299_gt`). -/
theorem hδ_299 : tailLoss (halfWidth x₀) x₀ T₀ J₀ ≤ StabilityBand.farFloor x₀ T₀ := by
  unfold x₀ T₀ J₀
  have h1 := tailLoss_299_lt
  have h2 := farFloor_299_gt
  linarith

/-- **`hS` at the base instance.** `0 ≤ crossConst < 10⁻⁵` gives `crossConst² < 10⁻¹⁰`;
`lam·(farFloor − tailLoss) > (2437/10¹¹)·(2/25 − 10⁻¹⁵) > 10⁻¹⁰`
(`farFloor_299_gt`, `tailLoss_299_lt`). -/
theorem hS_299 : crossConst (halfWidth x₀) x₀ T₀ J₀ ^ 2
    ≤ lam * (StabilityBand.farFloor x₀ T₀ - tailLoss (halfWidth x₀) x₀ T₀ J₀) := by
  unfold x₀ T₀ J₀ lam
  have ha0 : (0 : ℝ) ≤ halfWidth (299 / 100) := ConcreteLevels.halfWidth_nonneg (by norm_num)
  have hcc := crossConst_299_lt
  have hccnn : (0 : ℝ) ≤ crossConst (halfWidth (299 / 100)) (299 / 100) 45 45 := by
    unfold crossConst
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (by norm_num) (coshBound_nonneg _)) (tailCosh_nonneg ha0 45)
    · refine div_nonneg ?_ Real.pi_pos.le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Real.sqrt_nonneg _)) (tailCos_nonneg ha0 (by norm_num) 45)) (mbar_nonneg _ _)
  have hcc2 : crossConst (halfWidth (299 / 100)) (299 / 100) 45 45 ^ 2 < 1 / 10 ^ 10 := by
    have h := mul_lt_mul'' hcc hcc hccnn hccnn
    nlinarith [h]
  have hfl := farFloor_299_gt
  have htl := tailLoss_299_lt
  linarith [hcc2, hfl, htl]

/-- **Stability on `(1, 2.99]` from the block pencil alone.** -/
theorem stability_band_299_of_hM
    (hM : ∀ c : Fin J₀ → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram (halfWidth x₀) J₀ j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat x₀ T₀ (halfWidth x₀) J₀ j k) :
    ∀ y : ℝ, 1 < y → y ≤ x₀ → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g :=
  BandKernel.stability_band_299 hM hδ_299 hS_299

#print axioms halfWidth_299_lt
#print axioms mbar_299_le
#print axioms farFloor_299_gt
#print axioms tailLoss_299_lt
#print axioms crossConst_299_lt
#print axioms hδ_299
#print axioms hS_299
#print axioms stability_band_299_of_hM

end

end RHClose.BandHypotheses299
