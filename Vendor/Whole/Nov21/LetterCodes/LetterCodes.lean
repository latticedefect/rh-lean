-- MOVED from intake/raw/plans_2026-11-21/letter_codes/LetterCodes.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.CyclicCode.CyclicCode

/-!
# LetterCodes: the codes come from the letters

Tom, 2026-11-21: "and now you see where the codes come from the letters".

The record's letters (`RH.LettersCharacters`): a prime is a letter, its holonomy under a character is `χ(p)`, a real
character is a coin (heads `χ(p) = 1`, tails `−1`). The record's codes (`RH.CyclicCode`): the binary quadratic-residue code of
length `p`, the binary words whose transform `ev ψ k c = Σ_x c(x) ψ(kx)` (in characteristic 2) vanishes at every nonzero
square `k` (Hamming at 7, Golay at 23).

* The letter 2 squares the transform: `ev ψ (2k) c = (ev ψ k c)²` (`ev_two_mul`, Frobenius in characteristic 2), so the zeros
  of a binary word's transform run along the letter 2's cycle `k, 2k, 4k, …` (`ev_zero_two_pow`).
* The squares are closed under the letter 2 exactly when 2 is a square mod `p` (`squares_closed_iff`): when the letter 2's coin
  at `p` is heads (`coin_two_heads_iff`, the record's `RH.CyclicCode.coin`), exactly when the letter 2's cycle fits in half
  the units (`heads_iff_half_cycle`).
* Tails, the code collapses: if 2 is not a square mod `p`, every word of the QR code has its transform zero at every nonzero
  frequency and is constant (`QR_const_of_tails`), so at `p ≡ 3, 5 mod 8` the binary QR code is the constants only
  (`QR_const_of_mod_eight`).
-/

namespace RH.LetterCodes

open Finset RH.CyclicCode

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K 2]

/-- **The letter 2 squares the transform.** In characteristic 2, `ev ψ (2k) c = (ev ψ k c)²`. -/
theorem ev_two_mul (ψ : AddChar (ZMod p) K) (k : ZMod p) (c : ZMod p → ZMod 2) :
    ev ψ (2 * k) c = ev ψ k c ^ 2 := by
  unfold ev
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : (cast2 K (c x)) ^ 2 = cast2 K (c x) := by rw [← map_pow, ZMod.pow_card]
  have h2 : ψ (k * x) ^ 2 = ψ (2 * k * x) := by
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_pow, h1, h2]

/-- **The zeros run along the letter 2's cycle.** If the transform vanishes at `k`, it vanishes at `2^j k` for every `j`. -/
theorem ev_zero_two_pow {ψ : AddChar (ZMod p) K} {k : ZMod p} {c : ZMod p → ZMod 2} (h : ev ψ k c = 0) (j : ℕ) :
    ev ψ (2 ^ j * k) c = 0 := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [pow_succ', mul_assoc, ev_two_mul, ih]; simp

/-- The nonzero squares are closed under the letter 2 exactly when 2 is a square. -/
theorem squares_closed_iff :
    (∀ k : ZMod p, k ≠ 0 → IsSquare k → IsSquare (2 * k)) ↔ IsSquare (2 : ZMod p) := by
  constructor
  · intro h
    simpa using h 1 one_ne_zero ⟨1, (one_mul 1).symm⟩
  · intro h2 k _ hk
    exact h2.mul hk

theorem two_ne_zero_of_odd (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h')

/-- **The letter 2's coin at `p`.** The record's coin (the quadratic character mod `p`) is heads at the letter 2 exactly when
2 is a square mod `p`. -/
theorem coin_two_heads_iff (hp : p ≠ 2) : coin p 2 = 1 ↔ IsSquare (2 : ZMod p) := by
  rw [← quadraticChar_one_iff_isSquare (two_ne_zero_of_odd hp)]
  simp only [coin, MulChar.ringHomComp_apply, eq_intCast, Int.cast_eq_one]

/-- **Heads is a half cycle.** 2 is a square mod `p` exactly when the letter 2's cycle `orderOf 2` divides `p / 2`: it fits in
half the units. -/
theorem heads_iff_half_cycle (hp : p ≠ 2) : IsSquare (2 : ZMod p) ↔ orderOf (2 : ZMod p) ∣ p / 2 := by
  rw [ZMod.euler_criterion p (two_ne_zero_of_odd hp), orderOf_dvd_iff_pow_eq_one]

/-- **Tails, the code collapses.** If 2 is not a square mod `p`, every word of the binary QR code is constant. -/
theorem QR_const_of_tails {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) (h2 : ¬IsSquare (2 : ZMod p))
    {c : ZMod p → ZMod 2} (hc : c ∈ QR ψ) (z : ZMod p) : cast2 K (c z) = ev ψ 0 c := by
  have h20 := two_ne_zero_of_odd hp
  refine const_of_ev hψ hp (fun k hk => ?_) z
  by_cases hs : IsSquare k
  · exact hc k hk hs
  · have hinv : ¬IsSquare (2 : ZMod p)⁻¹ := fun h => h2 (by simpa using h.inv)
    have hsq : IsSquare (k * 2⁻¹) := isSquare_mul_of_not hs hinv
    have hk2 : 2 * (k * 2⁻¹) = k := by rw [mul_comm k, ← mul_assoc, mul_inv_cancel₀ h20, one_mul]
    rw [← hk2, ev_two_mul, hc _ (mul_ne_zero hk (inv_ne_zero h20)) hsq]
    simp

/-- **The QR codes live at `p ≡ ±1 mod 8`.** At `p ≡ 3, 5 mod 8` the letter 2's coin is tails and every word of the binary
QR code is constant. -/
theorem QR_const_of_mod_eight {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) (h8 : p % 8 = 3 ∨ p % 8 = 5)
    {c : ZMod p → ZMod 2} (hc : c ∈ QR ψ) (z : ZMod p) : cast2 K (c z) = ev ψ 0 c :=
  QR_const_of_tails hψ hp (fun h => by rcases (ZMod.exists_sq_eq_two_iff hp).1 h with h' | h' <;> omega) hc z

end RH.LetterCodes
