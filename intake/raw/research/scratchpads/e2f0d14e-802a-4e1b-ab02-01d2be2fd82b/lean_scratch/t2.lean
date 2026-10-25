import Mathlib
open scoped BigOperators

/-! Tom's reduced-form Hurwitz class number (RHClose/BrandtEichlerTrace.lean:55-66), copied. -/
def reducedFormWeight (a b c : ℤ) : ℚ :=
  if b = 0 ∧ a = c then 1 / 2 else if b = a ∧ a = c then 1 / 3 else 1

def hurwitzClassNumber (N : ℕ) : ℚ :=
  ∑ a ∈ Finset.Icc (1 : ℤ) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
    if (b ^ 2 + (N : ℤ)) % (4 * a) = 0 ∧ |b| ≤ a ∧ a ≤ (b ^ 2 + (N : ℤ)) / (4 * a) ∧
        ((|b| = a ∨ a = (b ^ 2 + (N : ℤ)) / (4 * a)) → 0 ≤ b) then
      reducedFormWeight a b ((b ^ 2 + (N : ℤ)) / (4 * a))
    else 0

/-- Tom's untwistedClassSum (ClassTermSplit.lean:44, as described: s^2 < 4N). -/
def untwistedClassSum (N : ℕ) : ℚ :=
  ∑ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
    if s ^ 2 < 4 * (N : ℤ) then hurwitzClassNumber (4 * N - s.natAbs ^ 2) else 0

def maxDivisorSum (N : ℕ) : ℚ := ∑ d ∈ N.divisors, (max d (N / d) : ℕ)

def KHlhs_rhs (N : ℕ) : ℚ × ℚ :=
  (untwistedClassSum N, maxDivisorSum N + (if (Nat.sqrt N)^2 = N then (1:ℚ)/6 else 0))

-- Kronecker–Hurwitz as stated in Tom's KroneckerHurwitz.lean:82
#eval (List.range 40).all (fun n => let N := n+1; (KHlhs_rhs N).1 == (KHlhs_rhs N).2)
#eval (List.range 12).map (fun n => (n+1, KHlhs_rhs (n+1)))

/-- Tom's theta imaginary-axis transform (ZetaThetaSelfDuality.lean:67) -/
noncomputable def theta (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2)
example {t : ℝ} (ht : 0 < t) : theta t⁻¹ = Real.sqrt t * theta t := by
  have h := Real.tsum_exp_neg_mul_int_sq ht
  have hCeq : theta t⁻¹ = ∑' n : ℤ, Real.exp (-Real.pi / t * (n : ℝ) ^ 2) := by
    unfold theta; refine tsum_congr fun n => ?_; congr 1
  have hrpow : t ^ ((1 : ℝ) / 2) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
  have hpos : (0 : ℝ) < t ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  rw [hrpow] at h hpos
  rw [hCeq]; unfold theta; rw [h]; field_simp

-- MoebiusDoor ingredients present in this Mathlib?
#check @ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius
#check @mellin_differentiableAt_of_isBigO_rpow
#check @sum_mul_eq_sub_sub_integral_mul
-- Dirichlet analogues
#check @DirichletCharacter.LSeries_eulerProduct
#check @DirichletCharacter.LFunction_eq_LSeries
#check @DirichletCharacter.LFunction_ne_zero_of_one_le_re
#check @DirichletCharacter.completedLFunction_one_sub
#check @DirichletCharacter.IsPrimitive
#check @jacobiTheta_T_sq_smul
#check @Real.tsum_exp_neg_mul_int_sq
#check @EisensteinSeries.eisensteinSeries_SIF
#check @ModularForm.eisensteinSeries_MF
#check @SelbergSieve
#check @Nat.Prime.sq_add_sq
#check @ZMod.isSquare_neg_one_iff
#check @Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
