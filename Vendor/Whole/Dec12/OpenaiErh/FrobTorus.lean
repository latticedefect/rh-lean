import Vendor.Oct31.Dickson
import Mathlib.Tactic.NormNum.Prime

/-!
# The Frobenius inversion doubles the torus to the rung

The record's port of Dickson's classification (`plans_2026-10-31/cfsg/Dickson.lean`, AxiomMath/CFSG) proves Huppert II.8.4
as `huppert_II_8_4_nonsplit_torus_reflection_data`. In `PSL(2, F)`, `|F| = q`, there is:
- a cyclic nonsplit torus `S` of order `(q + 1)/gcd(q − 1, 2)`;
- an involution `w` outside `S` that inverts every element of `S`, `w t w⁻¹ = t⁻¹`;
- and the group `S ⊔ ⟨w⟩` has exactly `2|S|` elements.

At the rungs `D = q + 1 = 2^m` with `q = 2^m − 1` prime:
- `frob_inversion_doubles`: the torus has `2^{m−1}` elements, and the inversion doubles it to exactly `2^m = D`.
- `photon_frob_torus`: at `q = 3`, the torus has 2 elements, doubled to 4.
- `e8_frob_torus`: at `q = 7`, the torus has 4 elements, doubled to 8.
-/

set_option autoImplicit false

namespace RH.OpenAIERH.Tensor

open CFSG.BenderSuzuki.MatrixGroups CFSG.Glauberman.Dickson

/-- At `q = 2^m − 1` prime, `m ≥ 2`: in `PSL(2, F_q)` the nonsplit torus `S` has `2^{m−1}` elements; the involution `w ∉ S`
inverts it; and `S ⊔ ⟨w⟩` has exactly `2^m = q + 1` elements. -/
theorem frob_inversion_doubles {m : ℕ} (hm : 2 ≤ m) [Fact (2 ^ m - 1).Prime] :
    ∃ S : Subgroup (PSL2MatrixGroup (ZMod (2 ^ m - 1))), ∃ w : PSL2MatrixGroup (ZMod (2 ^ m - 1)),
      IsCyclic S ∧ Nat.card S = 2 ^ (m - 1) ∧ w ∉ S ∧ w * w = 1 ∧
      (∀ t : PSL2MatrixGroup (ZMod (2 ^ m - 1)), t ∈ S → w * t * w⁻¹ = t⁻¹) ∧
      Nat.card (S ⊔ Subgroup.zpowers w : Subgroup (PSL2MatrixGroup (ZMod (2 ^ m - 1)))) = 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hcardF : Nat.card (ZMod (2 ^ (k + 2) - 1)) = (2 ^ (k + 2) - 1) ^ 1 := by
    rw [Nat.card_zmod, pow_one]
  obtain ⟨S, w, hcyc, hcard, -, hwS, hww, hinv, hdouble, -⟩ :=
    huppert_II_8_4_nonsplit_torus_reflection_data hcardF
  have ht : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by ring
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hS : Nat.card S = 2 ^ (k + 2 - 1) := by
    rw [hcard, Nat.card_zmod]
    have hq1 : 2 ^ (k + 2) - 1 + 1 = 2 ^ (k + 2) := by omega
    have hq2 : Nat.gcd (2 ^ (k + 2) - 1 - 1) 2 = 2 := by
      apply Nat.gcd_eq_right
      exact ⟨2 * 2 ^ k - 1, by omega⟩
    rw [hq1, hq2, show k + 2 - 1 = k + 1 by omega, pow_succ]
    exact Nat.mul_div_cancel _ (by norm_num)
  refine ⟨S, w, hcyc, hS, hwS, hww, hinv, ?_⟩
  rw [hdouble, hS, show k + 2 - 1 = k + 1 by omega]
  ring

/-- `2² − 1 = 3` is prime. -/
instance fact_prime_three : Fact (2 ^ 2 - 1).Prime := ⟨by norm_num⟩

/-- `2³ − 1 = 7` is prime. -/
instance fact_prime_seven : Fact (2 ^ 3 - 1).Prime := ⟨by norm_num⟩

/-- At `q = 3`, the photon rung `D = 4`: the torus has 2 elements and the inversion doubles it to 4. -/
theorem photon_frob_torus :
    ∃ S : Subgroup (PSL2MatrixGroup (ZMod (2 ^ 2 - 1))), ∃ w : PSL2MatrixGroup (ZMod (2 ^ 2 - 1)),
      IsCyclic S ∧ Nat.card S = 2 ∧ w ∉ S ∧ w * w = 1 ∧
      (∀ t : PSL2MatrixGroup (ZMod (2 ^ 2 - 1)), t ∈ S → w * t * w⁻¹ = t⁻¹) ∧
      Nat.card (S ⊔ Subgroup.zpowers w : Subgroup (PSL2MatrixGroup (ZMod (2 ^ 2 - 1)))) = 4 :=
  frob_inversion_doubles le_rfl

/-- At `q = 7`, the E8 rung `D = 8`: the torus has 4 elements and the inversion doubles it to 8. -/
theorem e8_frob_torus :
    ∃ S : Subgroup (PSL2MatrixGroup (ZMod (2 ^ 3 - 1))), ∃ w : PSL2MatrixGroup (ZMod (2 ^ 3 - 1)),
      IsCyclic S ∧ Nat.card S = 4 ∧ w ∉ S ∧ w * w = 1 ∧
      (∀ t : PSL2MatrixGroup (ZMod (2 ^ 3 - 1)), t ∈ S → w * t * w⁻¹ = t⁻¹) ∧
      Nat.card (S ⊔ Subgroup.zpowers w : Subgroup (PSL2MatrixGroup (ZMod (2 ^ 3 - 1)))) = 8 :=
  frob_inversion_doubles (by norm_num)

end RH.OpenAIERH.Tensor
