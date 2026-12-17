import OAI.NumberTheory.ABC.Effective.Statement

open OAI.NumberTheory.ABC.Effective

/-! Scratch (not in the tree): the explicit cutoff of OpenAI's effective abc at δ = 1, kept symbolic.
The kernel refuses `Nat.pow` with an exponent beyond 32 bits, so every step is a rewrite to a syntactically equal
term, never a defeq check between different numerals. -/

theorem eta_one : eta 1 = 1 / 3 := by norm_num [eta]

theorem ceil_third : ⌈(64000 : ℝ) / (1 / 3)⌉₊ = 192000 := by
  rw [show (64000 : ℝ) / (1 / 3) = ((192000 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

/-- The definition's own shape. -/
theorem cutoff_one_shape : cutoff 1 = 3 ^ 2 ^ (2 ^ (2 ^ 192000) ^ 50) ^ 3 := by
  rw [cutoff, eta_one, heightThreshold, digitCount, wittLength, ceil_third]

theorem cutoff_one : cutoff 1 = 3 ^ 2 ^ 2 ^ (3 * 2 ^ 9600000) := by
  have h50 : (192000 * 50 : ℕ) = 9600000 := by norm_num
  rewrite [cutoff_one_shape, ← pow_mul (2 : ℕ) 192000 50, h50, ← pow_mul (2 : ℕ) (2 ^ 9600000) 3,
    Nat.mul_comm (2 ^ 9600000) 3]
  exact rfl

/-- The algorithm's first exponent at `p = q = 1`. -/
theorem threshold_e : (64000 * (1 + 2 * 1) + 1 - 1) / 1 = 192000 := by norm_num


/-- The `(6 + ε)` form at `ε = 1` uses `cutoff (1/6)`. -/
theorem eta_sixth : eta (1 / 6) = 1 / 8 := by norm_num [eta]

theorem ceil_eighth : ⌈(64000 : ℝ) / (1 / 8)⌉₊ = 512000 := by
  rw [show (64000 : ℝ) / (1 / 8) = ((512000 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

theorem cutoff_sixth : cutoff (1 / 6) = 3 ^ 2 ^ 2 ^ (3 * 2 ^ 25600000) := by
  have h50 : (512000 * 50 : ℕ) = 25600000 := by norm_num
  have hs : cutoff (1 / 6) = 3 ^ 2 ^ (2 ^ (2 ^ 512000) ^ 50) ^ 3 := by
    rw [cutoff, eta_sixth, heightThreshold, digitCount, wittLength, ceil_eighth]
  calc cutoff (1 / 6) = 3 ^ 2 ^ (2 ^ (2 ^ 512000) ^ 50) ^ 3 := hs
    _ = 3 ^ 2 ^ (2 ^ 2 ^ (512000 * 50)) ^ 3 :=
      congrArg (fun n : ℕ => 3 ^ 2 ^ (2 ^ n) ^ 3) (pow_mul (2 : ℕ) 512000 50).symm
    _ = 3 ^ 2 ^ (2 ^ 2 ^ 25600000) ^ 3 := congrArg (fun n : ℕ => 3 ^ 2 ^ (2 ^ 2 ^ n) ^ 3) h50
    _ = 3 ^ 2 ^ 2 ^ (2 ^ 25600000 * 3) :=
      congrArg (fun n : ℕ => 3 ^ 2 ^ n) (pow_mul (2 : ℕ) (2 ^ 25600000) 3).symm
    _ = 3 ^ 2 ^ 2 ^ (3 * 2 ^ 25600000) := congrArg (fun n : ℕ => 3 ^ 2 ^ 2 ^ n) (Nat.mul_comm _ 3)

-- The algorithm's first exponent at p = 1, q = 6 (δ = 1/6): (64000 (q + 2p) + p - 1) / p.
#eval (64000 * (6 + 2 * 1) + 1 - 1) / 1
#print axioms cutoff_sixth

#eval (64000 * (1 + 2 * 1) + 1 - 1) / 1
#eval (192000 * 50 : ℕ)
#print axioms cutoff_one_shape
#print axioms cutoff_one
