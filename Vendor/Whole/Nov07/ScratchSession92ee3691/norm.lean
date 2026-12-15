-- MOVED from intake/raw/scratch_2026-11-07/session_92ee3691/norm.lean@3844aae6e (whole file, raw; scratch-only result).
import Mathlib

/-- Unitary normalisation of the photon eigenvalue: `p^{-a/2} (1 + p^a) = p^{a/2} + p^{-a/2}`. -/
theorem unitary_eq {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    ((Real.sqrt p) ^ a)⁻¹ * (1 + (p : ℝ) ^ a) = (Real.sqrt p) ^ a + ((Real.sqrt p) ^ a)⁻¹ := by
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
  have hpa : (p : ℝ) ^ a = (Real.sqrt p) ^ a * (Real.sqrt p) ^ a := by
    rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
  rw [hpa]; field_simp; ring

/-- It still separates weights: strictly increasing in `a = k − 1`. -/
theorem unitary_strictMono {p : ℕ} (hp : 2 ≤ p) {a b : ℕ} (hab : a < b) :
    (Real.sqrt p) ^ a + ((Real.sqrt p) ^ a)⁻¹ < (Real.sqrt p) ^ b + ((Real.sqrt p) ^ b)⁻¹ := by
  have h1 : 1 < Real.sqrt p := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 1 < p))
  have hx : 1 ≤ (Real.sqrt p) ^ a := one_le_pow₀ h1.le
  have hxy : (Real.sqrt p) ^ a < (Real.sqrt p) ^ b := pow_lt_pow_right₀ h1 hab
  set x := (Real.sqrt p) ^ a
  set y := (Real.sqrt p) ^ b
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [← sub_pos]
  have : y + y⁻¹ - (x + x⁻¹) = (y - x) * (x * y - 1) / (x * y) := by field_simp; ring
  rw [this]
  apply div_pos _ (by positivity)
  apply mul_pos (by linarith); nlinarith

#print axioms unitary_strictMono
