import Vendor.Whole.Dec14.AbcEffective.AbcEffective

/-!
# OpenAI's effective abc: the cutoff at `δ = 1/6`

`cutoff_one` (in `RH.AbcEffective`) gives the explicit constant at `δ = 1`. Here is the one the `(6 + ε)` form of Szpiro
uses at `ε = 1`: `cutoff (1/6) = 3 ^ 2 ^ 2 ^ (3 · 2 ^ 25600000)`. As for `cutoff_one`, every step is a congruence between
syntactically equal terms, because the kernel does not evaluate `Nat.pow` with an exponent beyond 32 bits.
-/

set_option autoImplicit false

namespace RH.AbcEffective

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

/-- The first exponent of the cutoff algorithm, `(64000 (q + 2p) + p − 1)/p`, at `p = q = 1`, is `192000`. On the proof
path: it is the exponent behind `cutoff_one`. -/
theorem threshold_e : (64000 * (1 + 2 * 1) + 1 - 1) / 1 = 192000 := by norm_num

/-- `eta (1/6) = 1/8`. -/
theorem eta_sixth : eta (1 / 6) = 1 / 8 := by norm_num [eta]

/-- `⌈64000 / (1/8)⌉₊ = 512000`. -/
theorem ceil_eighth : ⌈(64000 : ℝ) / (1 / 8)⌉₊ = 512000 := by
  rw [show (64000 : ℝ) / (1 / 8) = ((512000 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

/-- **The explicit constant at `δ = 1/6`**: `cutoff (1/6) = 3 ^ 2 ^ 2 ^ (3 · 2 ^ 25600000)`. On the proof path: it is the
cutoff of the `(6 + ε)` form of Szpiro at `ε = 1`. -/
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

end RH.AbcEffective
