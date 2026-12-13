-- VENDORED from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceConcentration): the module laid out at Gate A as Plans.Nov15.TraceConcentration, minus the
-- declarations frozen in ['Def_U64_TraceConcentration'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Nov15.TraceDoubling
import Definitions.Def_U64_TraceConcentration
import Definitions.Def_U64_TraceDoubling

/-!
# Concentration of a trace on its largest eigenvalue (2026-11-15)

The hypotheses of the doubling criterion (`YMGap/TraceDoubling.lean`) for one direction, proved for a finite
spectrum. Let `λ_i ≥ 0` be finitely many numbers with a largest one `λ₁ > 0` (the eigenvalues of a positive transfer
operator; the largest is the vacuum), and

  `Z n = Σ_i λ_i ^ n`      (the partition function of the torus with time period `n`),
  `p n = 2 log Z n − log Z (2n)`,
  `s n = Z n / λ₁ ^ n − 1`  (the excited trace relative to the vacuum).

* `Spectrum.p_nonneg`: `p n ≥ 0`.
* **`Spectrum.one_add_s_le_exp`**: `1 + s n ≤ exp (p n)`. The defect bounds the excited trace.
* **`Spectrum.ratio_pow_le`**: if `p n ≤ 1/4`, every other eigenvalue has `(λ_j / λ₁) ^ n ≤ 2 p n`.
* **`Spectrum.p_double_le`**: if `p n ≤ 1/4` then `p (2n) ≤ 4 (p n)²`.

This is the "concentration of the transfer trace" of OpenAI's `O(3)` paper (section "Positive transfer and
repeated doubling"), for finitely many eigenvalues. A transfer operator of a lattice theory with continuous
spins has countably many; that case, and the identification of the Wilson partition functions with such traces,
are not here.
-/

set_option autoImplicit false

namespace YangMills.TraceConcentration

open Finset

lemma sum_sq_le_sq_sum_vendored {ι : Type*} (T : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ T, 0 ≤ b i) :
    ∑ i ∈ T, b i ^ 2 ≤ (∑ i ∈ T, b i) ^ 2 := by
  rw [sq (∑ i ∈ T, b i), Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hb hi) (hb i hi)

/-- `exp x − 1 ≤ x · exp x` for every real `x`. -/
lemma exp_sub_one_le_vendored (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.one_sub_le_exp_neg x
  have hpos := Real.exp_pos x
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [mul_le_mul_of_nonneg_left h hpos.le]

lemma exp_half_le_two_vendored : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.one_sub_le_exp_neg (1 / 2)
  have hmul : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (1 / 2)
  nlinarith [mul_le_mul_of_nonneg_left h h3.le]




namespace Spectrum

variable {ι : Type*} [Fintype ι] (S : Spectrum ι)










lemma top_pow_le_Z_vendored (n : ℕ) : S.lam S.top ^ n ≤ S.Z n :=
  Finset.single_le_sum (f := fun i => S.lam i ^ n) (fun i _ => pow_nonneg (S.nonneg i) n) (mem_univ S.top)

lemma Z_pos_vendored (n : ℕ) : 0 < S.Z n := lt_of_lt_of_le (pow_pos S.top_pos n) (S.top_pow_le_Z_vendored n)

lemma Z_two_mul_vendored (n : ℕ) : S.Z (2 * n) = ∑ i, (S.lam i ^ n) ^ 2 := by
  unfold Z
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm]

lemma Z_two_mul_le_sq_vendored (n : ℕ) : S.Z (2 * n) ≤ S.Z n ^ 2 := by
  rw [S.Z_two_mul_vendored]
  exact sum_sq_le_sq_sum_vendored univ _ fun i _ => pow_nonneg (S.nonneg i) n

lemma Z_two_mul_le_top_vendored (n : ℕ) : S.Z (2 * n) ≤ S.lam S.top ^ n * S.Z n := by
  rw [S.Z_two_mul_vendored]
  unfold Z
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.nonneg i) (S.le_top i) n) (pow_nonneg (S.nonneg i) n)

lemma exp_p_vendored (n : ℕ) : Real.exp (S.p n) = S.Z n ^ 2 / S.Z (2 * n) := by
  unfold p
  rw [Real.exp_sub, Real.exp_log (S.Z_pos_vendored _), two_mul, Real.exp_add, Real.exp_log (S.Z_pos_vendored _), sq]

/-- The defect is nonnegative. -/
theorem p_nonneg_vendored (n : ℕ) : 0 ≤ S.p n := by
  have h : 1 ≤ Real.exp (S.p n) := by
    rw [S.exp_p_vendored, le_div_iff₀ (S.Z_pos_vendored _), one_mul]
    exact S.Z_two_mul_le_sq_vendored n
  by_contra hneg
  rw [not_le] at hneg
  have h2 := Real.exp_lt_exp.mpr hneg
  rw [Real.exp_zero] at h2
  linarith

lemma s_nonneg_vendored (n : ℕ) : 0 ≤ S.s n := by
  unfold s
  rw [sub_nonneg, le_div_iff₀ (pow_pos S.top_pos n), one_mul]
  exact S.top_pow_le_Z_vendored n

/-- **The defect bounds the excited trace**: `1 + s n ≤ exp (p n)`. -/
theorem one_add_s_le_exp_vendored (n : ℕ) : 1 + S.s n ≤ Real.exp (S.p n) := by
  have ha := pow_pos S.top_pos n
  have hZ := S.Z_pos_vendored n
  have hZ2 := S.Z_pos_vendored (2 * n)
  unfold s
  rw [S.exp_p_vendored, add_sub_cancel, div_le_div_iff₀ ha hZ2]
  have h := S.Z_two_mul_le_top_vendored n
  nlinarith [mul_le_mul_of_nonneg_left h hZ.le]

lemma s_le_vendored (n : ℕ) : S.s n ≤ S.p n * Real.exp (S.p n) := by
  have h1 := S.one_add_s_le_exp_vendored n
  have h2 := exp_sub_one_le_vendored (S.p n)
  linarith

/-- For `0 ≤ x ≤ 1/4`, `x · exp x ≤ 2x`. -/
lemma mul_exp_le_two_mul_vendored {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) : x * Real.exp x ≤ 2 * x := by
  have h1 : Real.exp x ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
  have h2 := exp_half_le_two_vendored
  nlinarith

lemma Z_eq_vendored (n : ℕ) : S.Z n = S.lam S.top ^ n * (1 + S.s n) := by
  have ha := pow_pos S.top_pos n
  unfold s
  field_simp
  ring

variable [DecidableEq ι]

/-- **Every other eigenvalue is small relative to the largest**, when the defect is small. -/
theorem ratio_pow_le_vendored (n : ℕ) (hp : S.p n ≤ 1 / 4) (j : ι) (hj : j ≠ S.top) :
    (S.lam j / S.lam S.top) ^ n ≤ 2 * S.p n := by
  have ha := pow_pos S.top_pos n
  have hpair : S.lam S.top ^ n + S.lam j ^ n ≤ S.Z n := by
    have hsub : ({S.top, j} : Finset ι) ⊆ univ := subset_univ _
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => S.lam i ^ n) hsub
      (fun i _ _ => pow_nonneg (S.nonneg i) n)
    rw [Finset.sum_pair (Ne.symm hj)] at h
    exact h
  have h1 : (S.lam j / S.lam S.top) ^ n ≤ S.s n := by
    unfold s
    rw [div_pow, le_sub_iff_add_le, div_add_one ha.ne', div_le_div_iff_of_pos_right ha]
    linarith
  have h2 := S.s_le_vendored n
  have h3 := mul_exp_le_two_mul_vendored (S.p_nonneg_vendored n) hp
  linarith

lemma s_two_mul_le_vendored (n : ℕ) : S.s (2 * n) ≤ S.s n ^ 2 := by
  have ha := pow_pos S.top_pos n
  have ha2 : S.lam S.top ^ (2 * n) = (S.lam S.top ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  -- split off the largest eigenvalue
  have hsplit1 : S.Z n = S.lam S.top ^ n + ∑ i ∈ univ.erase S.top, S.lam i ^ n := by
    unfold Z
    exact (Finset.add_sum_erase univ (fun i => S.lam i ^ n) (mem_univ S.top)).symm
  have hsplit2 : S.Z (2 * n) = (S.lam S.top ^ n) ^ 2 + ∑ i ∈ univ.erase S.top, (S.lam i ^ n) ^ 2 := by
    rw [S.Z_two_mul_vendored]
    exact (Finset.add_sum_erase univ (fun i => (S.lam i ^ n) ^ 2) (mem_univ S.top)).symm
  have hsq := sum_sq_le_sq_sum_vendored (univ.erase S.top) (fun i => S.lam i ^ n)
    (fun i _ => pow_nonneg (S.nonneg i) n)
  have h1 : S.s (2 * n) = (∑ i ∈ univ.erase S.top, (S.lam i ^ n) ^ 2) / (S.lam S.top ^ n) ^ 2 := by
    unfold s
    rw [hsplit2, ha2]
    field_simp
    ring
  have h2 : S.s n = (∑ i ∈ univ.erase S.top, S.lam i ^ n) / S.lam S.top ^ n := by
    unfold s
    rw [hsplit1]
    field_simp
    ring
  rw [h1, h2, div_pow]
  exact div_le_div_of_nonneg_right hsq (sq_nonneg _)

/-- **The defect squares when the period is doubled**, once it is at most `1/4`. -/
theorem p_double_le_vendored (n : ℕ) (hp : S.p n ≤ 1 / 4) : S.p (2 * n) ≤ 4 * S.p n ^ 2 := by
  have hp0 := S.p_nonneg_vendored n
  have hs0 := S.s_nonneg_vendored (2 * n)
  -- `exp (p (2n)) ≤ (1 + s (2n))²`
  have h1 : Real.exp (S.p (2 * n)) ≤ (1 + S.s (2 * n)) ^ 2 := by
    rw [S.exp_p_vendored, S.Z_eq_vendored (2 * n), div_le_iff₀ (S.Z_pos_vendored _)]
    have htop := S.top_pow_le_Z_vendored (2 * (2 * n))
    have e : S.lam S.top ^ (2 * (2 * n)) = (S.lam S.top ^ (2 * n)) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [e] at htop
    have hnn : 0 ≤ (1 + S.s (2 * n)) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left htop hnn]
  -- so `p (2n) ≤ 2 log (1 + s (2n)) ≤ 2 s (2n)`
  have h2 : S.p (2 * n) ≤ 2 * S.s (2 * n) := by
    have hpos : 0 < (1 + S.s (2 * n)) ^ 2 := by positivity
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_pow] at hlog
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + S.s (2 * n) by linarith)
    push_cast at hlog
    linarith
  have h3 := S.s_two_mul_le_vendored n
  have h4 := S.s_le_vendored n
  have h5 := S.s_nonneg_vendored n
  -- `s n ≤ p e^p`, `e^{2p} ≤ 2`
  have hE : Real.exp (S.p n) ^ 2 ≤ 2 := by
    rw [sq, ← Real.exp_add]
    calc Real.exp (S.p n + S.p n) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := exp_half_le_two_vendored
  have h6 : S.s n ^ 2 ≤ (S.p n * Real.exp (S.p n)) ^ 2 := pow_le_pow_left₀ h5 h4 2
  have h7 : (S.p n * Real.exp (S.p n)) ^ 2 ≤ 2 * S.p n ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (S.p n)]
  linarith

/-! ### The swap of two copies -/

/-- **The trace on the swap-odd part of two copies.** `Z n ^ 2` is the trace of the `n`-th power on two copies of
the system, and `Z (2n)` is the trace of the same operator with the swap of the two copies inserted (two sheets of
period `n` joined crosswise are one sheet of period `2n`). Their difference is the sum of `λ_iⁿ λ_jⁿ` over ordered
pairs `i ≠ j`: twice the trace on the antisymmetric part, which contains no vacuum. So the defect of doubling,
`exp (p n) − 1 = (Z n ^ 2 − Z (2n)) / Z (2n)`, is the swap-odd trace over the swap-twisted trace
(`YMGap/KreinPencil.lean`, `contractsAt_iff_area`, is the same sector for one transfer step). -/
theorem Z_sq_sub_Z_two_mul_vendored (n : ℕ) :
    S.Z n ^ 2 - S.Z (2 * n) = ∑ i, ∑ j ∈ univ.erase i, S.lam i ^ n * S.lam j ^ n := by
  rw [S.Z_two_mul_vendored, sq]
  unfold Z
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Finset.add_sum_erase univ (fun j => S.lam i ^ n * S.lam j ^ n) (mem_univ i)
  beta_reduce at h
  rw [Finset.mul_sum, sq]
  linarith

omit [DecidableEq ι] in
/-- The swap-odd trace is nonnegative. -/
lemma Z_sq_sub_Z_two_mul_nonneg_vendored (n : ℕ) : 0 ≤ S.Z n ^ 2 - S.Z (2 * n) := by
  have h := S.Z_two_mul_le_sq_vendored n
  linarith

/-- The defect of doubling is the swap-odd trace over the swap-twisted trace. -/
theorem exp_p_sub_one_vendored (n : ℕ) :
    Real.exp (S.p n) - 1 = (∑ i, ∑ j ∈ univ.erase i, S.lam i ^ n * S.lam j ^ n) / S.Z (2 * n) := by
  rw [S.exp_p_vendored, ← S.Z_sq_sub_Z_two_mul_vendored, sub_div, div_self (S.Z_pos_vendored _).ne']

end Spectrum

end YangMills.TraceConcentration
