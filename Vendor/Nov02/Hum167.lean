-- VENDORED from intake/raw/plans_2026-11-02/hum167/Hum167.lean@33a9031b (whole file; commit 33a9031b, 167 is where the cubic and sextic structure cancels): the module laid out at Gate A as Plans.Nov02.Hum167, minus the
-- declarations frozen in [], namespaces {'RH.Plans.WeilCS': 'RH.WeilCS', 'RH.Plans.E8Hodge': 'RH.E8Hodge', 'RH.Plans.HodgeRealisation': 'RH.HodgeRealisation', 'RH.Plans.NaturalHodge': 'RH.NaturalHodge', 'RH.Plans.E8Absorption': 'RH.E8Absorption', 'RH.Plans.DLadder': 'RH.DLadder', 'RH.Plans.CascadeBridge': 'RH.CascadeBridge', 'RH.Plans.Hum167': 'RH.Hum167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit29. Do not edit; regenerate.
import Mathlib

/-!
# 167: the cubic and sextic structure cancels (2026-11-02)
Tom: "the openAI has a sextext 167 is where everything cancles from cubic and sextant", "its because that is the normal
lattice hum of number theory", "go for it quickly". Same fact as his `OAI/Bridge/FibonacciFrobenius.lean` (line 87:
`167 ≡ 17 mod 30`, inert in `ℚ(ω)` and `ℚ(√5)`, the sextic structure cancels).

* `cube_bijective_167_vendored`: `x ↦ x³` is a bijection of `ZMod 167` (no cubic characters mod 167; `gcd(3, 166) = 1`).
* `no_order_three_167_vendored`: no unit of `ZMod 167` has order 3 (so the sextic characters reduce to the quadratic one).
* `inert_omega_167_vendored`: `−3` is a non-residue mod 167 (167 inert in `ℚ(√−3)`, OpenAI's base field).
* `inert_i_167_vendored`, `inert_sqrt5_167_vendored`: `−1` and `5` are non-residues mod 167 (inert in `ℚ(i)` and in `ℚ(√5)`).
* `mod_classes_167_vendored`: `167 ≡ 2 (mod 3)`, `≡ 3 (mod 4)`, `≡ 11 (mod 12)`, `≡ 17 (mod 30)`.
* `rational_cubic_residue_at_inert_vendored`: for `p ≡ 2 (mod 3)`, every `x` in `𝔽_p` satisfies `x^{(p²−1)/3} = 1`
  (every rational integer is a cubic residue at the inert prime of `ℤ[ω]` above `p`); `167` is the instance.
-/

namespace RH.Hum167

/-- Cubing is a bijection on `ZMod 167`. -/
theorem cube_bijective_167_vendored : Function.Bijective (fun x : ZMod 167 => x ^ 3) := by
  decide +kernel

/-- No unit of `ZMod 167` has order 3. -/
theorem no_order_three_167_vendored : ∀ x : ZMod 167, x ^ 3 = 1 → x = 1 := by
  decide +kernel

/-- `−3` is a quadratic non-residue mod 167: 167 is inert in `ℚ(√−3)`. -/
theorem inert_omega_167_vendored : ∀ y : ZMod 167, y ^ 2 ≠ -3 := by
  decide +kernel

/-- `−1` is a non-residue mod 167: inert in `ℚ(i)`. -/
theorem inert_i_167_vendored : ∀ y : ZMod 167, y ^ 2 ≠ -1 := by
  decide +kernel

/-- `5` is a non-residue mod 167: inert in `ℚ(√5)`. -/
theorem inert_sqrt5_167_vendored : ∀ y : ZMod 167, y ^ 2 ≠ 5 := by
  decide +kernel

/-- The residue classes of 167. -/
theorem mod_classes_167_vendored : 167 % 3 = 2 ∧ 167 % 4 = 3 ∧ 167 % 12 = 11 ∧ 167 % 30 = 17 := by
  decide

/-- For `p ≡ 2 (mod 3)`, every element of `𝔽_p` is a cubic residue in `𝔽_{p²}`: `x^{(p²−1)/3} = 1` for `x ≠ 0`. -/
theorem rational_cubic_residue_at_inert_vendored {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) (x : ZMod p) (hx : x ≠ 0) :
    x ^ ((p ^ 2 - 1) / 3) = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfl : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  have hdiv : (p ^ 2 - 1) / 3 = (p - 1) * ((p + 1) / 3) := by
    have h3 : 3 ∣ p + 1 := by omega
    obtain ⟨k, hk⟩ := h3
    have : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      cases p with
      | zero => omega
      | succ n => simp [Nat.pow_two]; ring_nf; omega
    rw [this, hk]
    rw [show (p - 1) * (3 * k) = 3 * ((p - 1) * k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [show 3 * k / 3 = k by omega]
  rw [hdiv, pow_mul, hfl, one_pow]

/-- At 167: every nonzero element of `𝔽₁₆₇` is a cubic residue in `𝔽_{167²}`. -/
theorem rational_cubic_residue_167_vendored (x : ZMod 167) (hx : x ≠ 0) : x ^ ((167 ^ 2 - 1) / 3) = 1 :=
  haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  rational_cubic_residue_at_inert_vendored (by norm_num) x hx

end RH.Hum167
