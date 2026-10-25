import RHClose.CertifiedGamma
import RHClose.CertifiedConstants24
import RHClose.CertifiedHurwitz500
import RHClose.CertifiedLogPi
import RHClose.CertifiedFarFloor
import RHClose.DNode
import RHClose.ArchKernel45
import RiemannHypothesis.DigammaQuarter

/-!
# Brick 4d: `μ = farFloor(2.99, 45)` to thirteen digits

The simulated certificate (`verification/September27Engine/engine_assemble.sage`) fails with `μ` at the ten digits of
`CertifiedFarFloor.farFloor_bounds` (dominance slack `−1.4·10⁻¹⁰`) and passes with `μ` to `10⁻¹⁵` (`+1.88·10⁻¹⁰`); the
break-even radius is `≈ 8·10⁻¹¹`. Here: `H₄₀₀` bracketed by kernel-summed floors at scale `2^100`
(`harmonic_floor_bounds`, `hsum400`), `log 400 = 8 log 2 + log(25/16)` (artanh, 20 terms), `CertifiedGamma` at `n = 400`
(window `1/(120·400⁴)`): **`γ ∈ [5772156649015328, 5772156649018584]/10¹⁶`** (`gamma_bounds_400`); `∑ termK n 45 = −D(0)` from
`DNode.D_encl` at `τ = 0` (`Dval 0 1`, `Derr 0 1` by `decide +kernel`); with `archKernel_zero_closed`, `π`, `log π`, `√2`,
`log 2`: **`μ ∈ [988506701981765, 988506701982093]/10¹⁵`** (`mu_bounds`, width `4·10⁻¹³`). Literals from `mu_gen.py` (receipt
`mu_gen.stdout.txt`: both windows contain the mpmath values).
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace RHClose.CertifiedMu

open Real RHClose.CertifiedLog RHClose.CertifiedGamma RHClose.CertifiedHurwitz500 RiemannHypothesis

theorem harmonic_floor_bounds (n S : ℕ) (hS : 0 < S) :
    (natSumTo (fun k => S / (k + 1)) n : ℝ) / S ≤ (harmonic n : ℝ) ∧
      (harmonic n : ℝ) ≤ ((natSumTo (fun k => S / (k + 1)) n + n : ℕ) : ℝ) / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hh : (harmonic n : ℝ) = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
    simp only [harmonic]; push_cast; simp [one_div]
  rw [hh, natSumTo_eq]
  push_cast
  have hb : ∀ i : ℕ, ((S / (i + 1) : ℕ) : ℝ) / S ≤ 1 / ((i : ℝ) + 1) ∧
      1 / ((i : ℝ) + 1) ≤ (((S / (i + 1) : ℕ) : ℝ) + 1) / S := by
    intro i
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have e : 1 / ((i : ℝ) + 1) = ((S : ℝ) / ((i + 1 : ℕ) : ℝ)) / S := by push_cast; field_simp
    rw [e]
    constructor
    · exact div_le_div_of_nonneg_right Nat.cast_div_le hS'.le
    · apply div_le_div_of_nonneg_right _ hS'.le
      have h := Nat.lt_div_mul_add (a := S) (Nat.succ_pos i)
      rw [div_le_iff₀ (by positivity)]
      have : S ≤ (S / (i + 1) + 1) * (i + 1) := by rw [add_mul, one_mul]; exact h.le
      exact_mod_cast this
  constructor
  · rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ => (hb i).1
  · calc ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (((S / (i + 1) : ℕ) : ℝ) + 1) / S :=
          Finset.sum_le_sum fun i _ => (hb i).2
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]; simp

theorem hsum400 : natSumTo (fun k => 2 ^ 100 / (k + 1)) 400 = 8328375316477164968857290633240 := by decide +kernel

theorem log_400 : Real.log 400 = 8 * Real.log 2 + Real.log (25 / 16) := by
  rw [show (400 : ℝ) = 2 ^ 8 * (25 / 16) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast; ring

/-- **Euler's constant to thirteen digits.** -/
theorem gamma_bounds_400 :
    (5772156649015328 / 10 ^ 16 : ℝ) ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ (5772156649018584 / 10 ^ 16 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tLow_le_gamma_le_sUp 399
  obtain ⟨H1, H2⟩ := harmonic_floor_bounds 400 (2 ^ 100) (by positivity)
  rw [hsum400] at H1 H2
  obtain ⟨l2a, l2b⟩ := RHClose.CertifiedConstants24.log_two_bounds
  have h1 := log_ge_artanh (r := 25 / 16) (by norm_num) 20
  have h2 := log_le_artanh (r := 25 / 16) (by norm_num) 20
  simp only [artanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  unfold tLow sUp at hlo
  unfold sUp at hhi
  push_cast at hlo hhi
  norm_num only at hlo hhi
  rw [log_400] at hlo hhi
  push_cast at H1 H2
  constructor <;> nlinarith [H1, H2, h1, h2, l2a, l2b, hlo, hhi]

theorem Dval01 : RHClose.DNode.Dval 0 1 = -11796449047445370367227283226324124128624711267431801460901369 := by decide +kernel

theorem Derr01 : RHClose.DNode.Derr 0 1 = 184234943000759991234615151096609787919533242 := by decide +kernel

/-- **`μ = farFloor(2.99, 45)` to thirteen digits.** -/
theorem mu_bounds :
    (988506701981765 / 10 ^ 15 : ℝ) ≤ StabilityBand.farFloor (299 / 100) 45 ∧
      StabilityBand.farFloor (299 / 100) 45 ≤ (988506701982093 / 10 ^ 15 : ℝ) := by
  have hD := RHClose.DNode.D_encl 0 (Q := 1) one_pos (by norm_num)
  rw [Dval01, Derr01] at hD
  norm_num only [Nat.cast_zero, Nat.cast_one, zero_div] at hD
  rw [abs_le] at hD
  obtain ⟨g1, g2⟩ := gamma_bounds_400
  obtain ⟨p1, p2⟩ := RHClose.CertifiedLogPi.log_pi_bounds
  obtain ⟨s1, s2⟩ := RHClose.CertifiedFarFloor.sqrt_two_bounds
  obtain ⟨l1, l2⟩ := RHClose.CertifiedConstants24.log_two_bounds
  have pi1 := Real.pi_gt_d20
  have pi2 := Real.pi_lt_d20
  have hl0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hs0 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have k1 : (141421356237309504 / 10 ^ 17 : ℝ) * (693147180559945309417231 / 10 ^ 24) ≤ Real.sqrt 2 * Real.log 2 :=
    mul_le_mul s1.le l1 (by norm_num) hs0.le
  have k2 : Real.sqrt 2 * Real.log 2 ≤ (141421356237309505 / 10 ^ 17 : ℝ) * (693147180559945309417233 / 10 ^ 24) :=
    mul_le_mul s2.le l2 hl0.le (by norm_num)
  unfold StabilityBand.farFloor
  rw [RHClose.ArchKernel45.two_combMass_299_eq]
  have hA0 := archKernel_zero_closed
  norm_num at pi1 pi2 hD
  constructor <;> linarith

end RHClose.CertifiedMu

#print axioms RHClose.CertifiedMu.harmonic_floor_bounds
#print axioms RHClose.CertifiedMu.gamma_bounds_400
#print axioms RHClose.CertifiedMu.mu_bounds
