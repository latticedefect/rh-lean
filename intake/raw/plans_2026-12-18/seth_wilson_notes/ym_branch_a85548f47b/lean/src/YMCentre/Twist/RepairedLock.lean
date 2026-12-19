import YMCentre.Twist.Action
import YMCentre.Twist.SoftHardFarkas

/-!
# The repaired lock: thm:lock under the extra hypothesis `DZ ≥ 0` (`YMCentre/Twist/RepairedLock.lean`)

The owner's lock argument (ledger Rosetta 3, `YM_spatial_bridge_ledger.md:5530-5540`; thm:loop,
v2-10:322-324) assumes the 6D Bochner positivity `P(e) = (DZ)[e]/8 ≥ 0` on all of `ℤ₂⁶`.
thm:duality (v2-10:253-259) gives only 3D temporal positivity, and `1_{q=0}` separates the two
(`LockCounterexample.lean`). With `DZ ≥ 0` added as a hypothesis, everything is finite and exact:
* `hard_DZ_sum`: `∑_{q(e)=1} (DZ)[e] = 4 Z[0] - (1/2) ∑_n (-1)^{q(n)} Z[n]` (the ledger's identity
  (II), `∑_m (-1)^{q(m)} Z[m] = 8 (1 - 2 P(hard))`, for `Z[0] = 1`);
* hence `P(hard) ≥ 0` gives `35 Z̄_soft - 28 Z̄_hard ≤ 7`, i.e. `Z̄_soft ≤ 1/5 + (4/5) Z̄_hard`;
* with `Z̄_hard ≤ Z̄_soft` (`SoftHardFarkas`, thm:duality + `S₄`), thm:lock (i), (ii) and the strip
  (iii) follow, the strip for every `Z` and not only for `h` uniform over hard orbits.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Twist

open Finset

/-- `∑_{q(e)=1} (-1)^{B(e,n)} = 32 δ_{n,0} - 4 (-1)^{q(n)}` (exact check over `64 × 64` pairs). -/
theorem hard_char_int : ∀ n : Tw, ∑ e ∈ univ.filter (fun e => q e = 1), (-1 : ℤ) ^ (pair e n).val =
    32 * (if n = 0 then 1 else 0) - 4 * (-1) ^ (q n).val := by
  refine forall_tw ?_
  intro a b c d f g
  rw [Finset.sum_filter, sum_tw]
  revert a b c d f g
  decide +kernel

theorem hard_char (n : Tw) : ∑ e ∈ univ.filter (fun e => q e = 1), (-1 : ℝ) ^ (pair e n).val =
    32 * (if n = 0 then 1 else 0) - 4 * (-1) ^ (q n).val := by
  have h := congrArg (Int.cast : ℤ → ℝ) (hard_char_int n)
  push_cast at h
  exact h

/-- `∑_{q(e)=1} (DZ)[e] = 4 Z[0] - (1/2) ∑_n (-1)^{q(n)} Z[n]`, for every `Z`. -/
theorem hard_DZ_sum (Z : Tw → ℝ) : ∑ e ∈ univ.filter (fun e => q e = 1), DZ Z e =
    4 * Z 0 - (1 / 2) * ∑ n, (-1 : ℝ) ^ (q n).val * Z n := by
  have h1 : ∑ e ∈ univ.filter (fun e => q e = 1), DZ Z e =
      (1 / 8) * ∑ n, (32 * (if n = 0 then Z n else 0) - 4 * ((-1 : ℝ) ^ (q n).val * Z n)) := by
    simp only [DZ, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_mul, hard_char]
    split_ifs <;> ring
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_ite_eq']
  ring

/-- `∑_n (-1)^{q(n)} Z[n] = Z[0] + ∑_{soft, n≠0} Z - ∑_{hard} Z`. -/
theorem signed_split (Z : Tw → ℝ) : ∑ n, (-1 : ℝ) ^ (q n).val * Z n =
    Z 0 + (∑ n ∈ univ.filter (fun n => q n = 0 ∧ n ≠ 0), Z n) -
      ∑ n ∈ univ.filter (fun n => q n = 1), Z n := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Fintype.sum_ite_eq' (0 : Tw) Z,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases (q n) with hq | hq
  · by_cases hn : n = 0
    · subst hn; simp [hq, h01, hv0]
    · simp [hq, hn, h01, hv0]
  · have hn : n ≠ 0 := by
      rintro rfl; exact h01 ((by decide : q 0 = 0).symm.trans hq)
    simp [hq, hn, h10, hv1]

/-- From `DZ ≥ 0` (all 64 values): `∑_{soft, n≠0} Z - ∑_{hard} Z ≤ 7 Z[0]` (`P(hard) ≥ 0`). -/
theorem soft_sub_hard_le (Z : Tw → ℝ) (hDZ : ∀ e, 0 ≤ DZ Z e) :
    (∑ n ∈ univ.filter (fun n => q n = 0 ∧ n ≠ 0), Z n) -
      ∑ n ∈ univ.filter (fun n => q n = 1), Z n ≤ 7 * Z 0 := by
  have h : 0 ≤ ∑ e ∈ univ.filter (fun e => q e = 1), DZ Z e := Finset.sum_nonneg fun e _ => hDZ e
  rw [hard_DZ_sum, signed_split] at h
  linarith

/-- The repaired lock: under thm:duality + `S₄` + `DZ ≥ 0` (and `Z[0] > 0`), thm:lock (i) both
ways, (ii), and the strip (iii) `(4h-1)/3 ≤ Z̄_soft ≤ (1+4h)/5` with `h = Z̄_hard`. -/
theorem lock_repaired (Z : Tw → ℝ) (hD : Duality Z) (hS : S4Symm Z) (hDZ : ∀ e, 0 ≤ DZ Z e)
    (h0 : 0 < Z 0) :
    ((zSoft Z = 1 → zHard Z = 1) ∧ (zHard Z = 1 → zSoft Z = 1)) ∧
      (zHard Z = 0 → zSoft Z ≤ 1 / 5) ∧
      ((4 * zHard Z - 1) / 3 ≤ zSoft Z ∧ zSoft Z ≤ (1 + 4 * zHard Z) / 5) := by
  have hSH := zHard_le_zSoft Z hD hS h0
  have hU : 35 * zSoft Z - 28 * zHard Z ≤ 7 := by
    have h := soft_sub_hard_le Z hDZ
    rw [← zSoft_mul Z h0.ne', ← zHard_mul Z h0.ne'] at h
    by_contra hc; rw [not_le] at hc
    nlinarith [mul_pos h0 (sub_pos.mpr hc)]
  refine ⟨⟨fun h => le_antisymm (by linarith) (by linarith),
    fun h => le_antisymm (by linarith) (by linarith)⟩, fun h => by linarith, by linarith, by linarith⟩

/-- thm:lock as worded (`LockAsWorded`'s hypotheses) plus the single extra hypothesis `DZ ≥ 0`. -/
theorem lock_as_worded_with_DZ (Z : Tw → ℝ) (h1 : Z 0 = 1) (hA : DualityAll Z) (hS : S4Symm Z)
    (hDZ : ∀ e, 0 ≤ DZ Z e) :
    ((zSoft Z = 1 → zHard Z = 1) ∧ (zHard Z = 1 → zSoft Z = 1)) ∧ (zHard Z = 0 → zSoft Z ≤ 1 / 5) :=
  let r := lock_repaired Z (duality_of_all hA) hS hDZ (by rw [h1]; norm_num)
  ⟨r.1, r.2.1⟩

end YMCentre.Twist
