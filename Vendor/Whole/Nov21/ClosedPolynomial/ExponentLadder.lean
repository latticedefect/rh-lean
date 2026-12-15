-- MOVED from intake/raw/plans_2026-11-21/closed_polynomial/ExponentLadder.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.LevelJoin.HeckeTwoTrace

/-!
# ExponentLadder: the ladder's doubling is a law of the exponents

Tom, 2026-11-21: "if you move it to the exponents it should resolve"; asked whether that means writing each eigenvalue
of `T₂` as `2^ρ + 2^{1−ρ}` and letting the rung act on `ρ`: "yes exactly".

An eigenvalue of `T₂` is `λ = a + b` with `a b = 2` (`a = 2^ρ`, `b = 2^{1−ρ}`; the photon is `a = 2`, `b = 1`). A rung
multiplies the exponent: the rung-`k` quantity is the power sum `pw a b k = a^k + b^k`. The Hecke operator `T_{2^k}` is
another combination, `hk a b k = Σ_{i ≤ k} a^i b^{k−i}`.

* `pw_double`: `pw (2k) = (pw k)² − 2 (a b)^k`, and normalised (`pw_double_norm`): with `r² = a b`,
  `pw (2k) / r^{2k} = (pw k / r^k)² − 2`: the ladder's doubling `t ↦ t² − 2`, exactly, at every rung.
* `hk_two`, `hk_three`, `pw_two`, `pw_three`: `T₄ = λ² − ab`, `T₈ = λ³ − 2abλ`, against the power sums `λ² − 2ab`,
  `λ³ − 3abλ`; `hk_sub_pw_two`, `hk_sub_pw_three`: they differ by `ab` and by `ab·λ`.
* The photon: `pw_photon` (`2^k + 1`), `hk_photon` (`2^{k+1} − 1 = σ(2^k)`).
* Level 167 on the frozen certificate `c167` (15 curves), by the kernel: the traces, the power sums over the 15 curves
  and the point counts `#X₀(167)(𝔽₂) = 2`, `(𝔽₄) = 20`, `(𝔽₈) = 8`, with `#X₀(q)(𝔽_{2^k}) = 2(2^k + 1) − Σ pw`.

On the proof path: the rungs of the Brandt tower at 2, read as exponents; one level over a growing field.
-/

set_option autoImplicit false

namespace RH.ExponentLadder

open RH.FillM8 RH.LevelJoin.HeckeTwo

/-! ## The pair `a, b` and its two combinations -/

section pair

variable {R : Type*} [CommRing R]

/-- The power sum `a^k + b^k`: the rung-`k` quantity in exponents. -/
def pw (a b : R) (k : ℕ) : R := a ^ k + b ^ k

/-- The Hecke combination `Σ_{i ≤ k} a^i b^{k−i}`: the eigenvalue of `T_{p^k}` when `a + b` is that of `T_p`. -/
def hk (a b : R) (k : ℕ) : R := ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)

/-- **The doubling law of the exponents.** `a^{2k} + b^{2k} = (a^k + b^k)² − 2 (ab)^k`. -/
theorem pw_double (a b : R) (k : ℕ) : pw a b (2 * k) = pw a b k ^ 2 - 2 * (a * b) ^ k := by
  unfold pw
  rw [pow_mul', pow_mul', mul_pow]
  ring

theorem pw_one (a b : R) : pw a b 1 = a + b := by simp [pw]

/-- Rung 2 in exponents: `λ² − 2ab`. -/
theorem pw_two (a b : R) : pw a b 2 = (a + b) ^ 2 - 2 * (a * b) := by
  unfold pw
  ring

/-- Rung 3 in exponents: `λ³ − 3abλ`. -/
theorem pw_three (a b : R) : pw a b 3 = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by
  unfold pw
  ring

theorem hk_one (a b : R) : hk a b 1 = a + b := by
  simp [hk, Finset.sum_range_succ]
  ring

/-- The Hecke operator at `p²`: `λ² − ab`. -/
theorem hk_two (a b : R) : hk a b 2 = (a + b) ^ 2 - a * b := by
  simp [hk, Finset.sum_range_succ]
  ring

/-- The Hecke operator at `p³`: `λ³ − 2abλ`. -/
theorem hk_three (a b : R) : hk a b 3 = (a + b) ^ 3 - 2 * (a * b) * (a + b) := by
  simp [hk, Finset.sum_range_succ]
  ring

/-- At rung 2 the Hecke operator is the power sum plus `ab`. -/
theorem hk_sub_pw_two (a b : R) : hk a b 2 - pw a b 2 = a * b := by
  rw [hk_two, pw_two]
  ring

/-- At rung 3 the Hecke operator is the power sum plus `ab·λ`: this is where it leaves the ladder. -/
theorem hk_sub_pw_three (a b : R) : hk a b 3 - pw a b 3 = a * b * (a + b) := by
  rw [hk_three, pw_three]
  ring

end pair

/-- **The ladder's doubling, normalised.** With `r² = ab ≠ 0`, the normalised power sum `t_k = (a^k + b^k)/r^k` has
`t_{2k} = t_k² − 2`. -/
theorem pw_double_norm {F : Type*} [Field F] (a b r : F) (hr : r ^ 2 = a * b) (hr0 : r ≠ 0) (k : ℕ) :
    pw a b (2 * k) / r ^ (2 * k) = (pw a b k / r ^ k) ^ 2 - 2 := by
  have hk0 : r ^ k ≠ 0 := pow_ne_zero k hr0
  have h2 : r ^ (2 * k) = (a * b) ^ k := by rw [pow_mul, hr]
  have h3 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [pow_mul']
  rw [pw_double, div_pow, ← h3, h2]
  have hab : (a * b) ^ k ≠ 0 := by rw [← h2]; exact pow_ne_zero _ hr0
  field_simp

/-! ## The photon: `a = 2`, `b = 1` -/

/-- The photon in exponents: `2^k + 1`. -/
theorem pw_photon (k : ℕ) : pw (2 : ℤ) 1 k = 2 ^ k + 1 := by simp [pw]

/-- The photon under the Hecke operators: `2^{k+1} − 1 = σ(2^k)`. -/
theorem hk_photon (k : ℕ) : hk (2 : ℤ) 1 k = 2 ^ (k + 1) - 1 := by
  unfold hk
  simp only [one_pow, mul_one]
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The photon at the third rung: 9 in exponents, 15 under `T₈`. -/
theorem photon_three : pw (2 : ℤ) 1 3 = 9 ∧ hk (2 : ℤ) 1 3 = 15 := by
  refine ⟨by simp [pw], ?_⟩
  rw [hk_photon]
  norm_num

/-! ## Level 167 on the certificate: 15 curves -/

/-- The trace of the cube of a certificate's Brandt matrix. -/
def trCube {n : ℕ} (c : BrandtCert n) : ℤ := ∑ i, ∑ j, ∑ k, c.B i j * c.B j k * c.B k i

/-- The traces of `B₂`, `B₂²`, `B₂³` at level 167. -/
theorem traces_167 : trB c167 = 4 ∧ trBSq c167 = 50 ∧ trCube c167 = 34 := by decide +kernel

/-- The Hecke traces at level 167: `tr B₂ = 4`, `tr B₄ = tr B₂² − 2·15 = 20`, `tr B₈ = tr B₂³ − 4 tr B₂ = 18`. -/
theorem hecke_traces_167 :
    trB c167 = 4 ∧ trBSq c167 - 2 * 15 = 20 ∧ trCube c167 - 4 * trB c167 = 18 := by decide +kernel

/-- The power sums over the 15 curves at level 167 (rungs 1, 2, 3 in exponents): `4`, `−10`, `10`. -/
theorem power_sums_167 :
    trB c167 = 4 ∧ trBSq c167 - 4 * 15 = -10 ∧ trCube c167 - 6 * trB c167 = 10 := by decide +kernel

/-- The points of `X₀(167)` over `𝔽₂`, `𝔽₄`, `𝔽₈`, as `2(2^k + 1)` minus the power sum over the 15 curves: 2, 20, 8.
Over `𝔽₂` only the two cusps. -/
theorem point_counts_167 :
    2 * (2 + 1) - trB c167 = 2 ∧ 2 * (4 + 1) - (trBSq c167 - 4 * 15) = 20 ∧
      2 * (8 + 1) - (trCube c167 - 6 * trB c167) = 8 := by decide +kernel

end RH.ExponentLadder
