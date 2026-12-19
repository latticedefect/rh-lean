import YMCentre.Twist.Action
import YMCentre.Twist.PfGauss
import YMCentre.Twist.SoftHardFarkas

/-!
# thm:lock (i)/(ii) as worded is false: `Z = 1_{q=0}` (`YMCentre/Twist/LockCounterexample.lean`)

The owner's wording (v2-10:365-373), quoted:
  "Theorem (positivity lock). PROVED --- finite exact LP. Under Theorem [thm:duality] (positivity in
   every slicing) and `S₄` symmetry:
   (i) `Z̄_soft = 1 ⇒ Z̄_hard = 1` and `Z̄_hard = 1 ⇒ Z̄_soft = 1`.
   (ii) `Z̄_hard = 0 ⇒ Z̄_soft ≤ 1/5`: at most 7 soft sectors can be degenerate, ...
   (iii) For `Z̄_hard = h` uniform over hard orbits, `(4h-1)/3 ≤ Z̄_soft ≤ (1+4h)/5` ..."

Hypothesis map (`LockAsWorded`):
* "Theorem [thm:duality] (positivity in every slicing)" ↦ `DualityAll Z`: thm:duality's inequality
  `Z_e[m_s,k] ≥ 0` (v2-10:257) with the time axis chosen as each of `0,1,2,3` (as in prop:Fnonneg's
  proof, v2-10:271), base point `m_t = 0`;
* "`S₄` symmetry" ↦ `S4Symm Z`;
* `Z̄_soft`, `Z̄_hard` ↦ `zSoft`, `zHard` (v2-10:360, normalised by `Z[0]`);
* added, only weakening the claim: `Z[0] = 1` and `0 ≤ Z ≤ 1` (thm:mid's normalisation, v2-10:332).

Witness `Z = 1_{q=0}` (T1 §5b(c) D6; AG T1_REFUTE §1.2): all hypotheses hold, `Z̄_soft = 1`,
`Z̄_hard = 0`, so (i) first half, (ii) and the upper bound of (iii) at `h = 0` fail. It violates
exactly the 6D Bochner positivity `DZ ≥ 0` (`indQ0_DZ_neg`), the hypothesis of the repair
(`RepairedLock.lean`). The other half of (i) and the lower bound of (iii) do hold given
`Z ≤ Z[0]` (prop:Fnonneg, v2-10:267): `lock_i_reverse_holds`, `strip_lower_holds`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Twist

open Finset

/-- The witness `Z = 1_{q=0}`. -/
def indQ0 (n : Tw) : ℝ := if q n = 0 then 1 else 0

theorem indQ0_zero : indQ0 0 = 1 := by
  unfold indQ0; exact if_pos (by decide)

theorem indQ0_box (n : Tw) : 0 ≤ indQ0 n ∧ indQ0 n ≤ 1 := by
  unfold indQ0; split_ifs <;> norm_num

theorem indQ0_S4 : S4Symm indQ0 := fun σ n => by simp only [indQ0, q_act]

theorem indQ0_Ze_aux : ∀ a b c d e g : ZMod 2, 0 ≤ ∑ x : ZMod 2, ∑ y : ZMod 2, ∑ z : ZMod 2,
    (-1 : ℤ) ^ (dot ![d, e, g] ![x, y, z]).val * (if q (tw ![x, y, z] ![a, b, c]) = 0 then 1 else 0) := by
  decide +kernel

/-- thm:duality (time axis 0) holds for `1_{q=0}`: `Z_e[m_s,k] = 4δ_{k,0} + 4δ_{k,m̃_s} ≥ 0`. -/
theorem indQ0_duality : Duality indQ0 := by
  intro ms k
  revert k; refine forall3 ?_; intro d e g
  revert ms; refine forall3 ?_; intro a b c
  have h := Int.cast_nonneg (R := ℝ) (indQ0_Ze_aux a b c d e g)
  push_cast at h
  unfold Ze indQ0
  rw [sum3]
  exact h

/-- "positivity in every slicing" holds for `1_{q=0}`. -/
theorem indQ0_dualityAll : DualityAll indQ0 := dualityAll_of_symm indQ0_duality indQ0_S4

theorem indQ0_zSoft : zSoft indQ0 = 1 := by
  have h : ∑ n ∈ univ.filter (fun n => q n = 0 ∧ n ≠ 0), indQ0 n / indQ0 0 = 35 := by
    rw [indQ0_zero]
    calc ∑ n ∈ univ.filter (fun n => q n = 0 ∧ n ≠ 0), indQ0 n / 1
        = ∑ n ∈ univ.filter (fun n => q n = 0 ∧ n ≠ 0), (1 : ℝ) :=
          Finset.sum_congr rfl fun n hn => by
            rw [div_one]; unfold indQ0; rw [if_pos (Finset.mem_filter.1 hn).2.1]
      _ = 35 := by
          simp only [Finset.sum_const, card_soft_ne_zero, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  unfold zSoft; rw [h]; norm_num

theorem indQ0_zHard : zHard indQ0 = 0 := by
  have h : ∀ n ∈ univ.filter (fun n => q n = 1), indQ0 n / indQ0 0 = 0 := by
    intro n hn
    have h1 : ¬ q n = 0 := by rw [(Finset.mem_filter.1 hn).2]; decide
    unfold indQ0; rw [if_neg h1, zero_div]
  unfold zHard; rw [Finset.sum_eq_zero h, mul_zero]

/-- All 35 nonzero soft sectors are degenerate (`Z[n] = Z[0]`), against "(ii) at most 7". -/
theorem indQ0_soft_degenerate (n : Tw) (hn : q n = 0) : indQ0 n = indQ0 0 := by
  rw [indQ0_zero]; unfold indQ0; rw [if_pos hn]

theorem lock_i_forward_false : ¬ (zSoft indQ0 = 1 → zHard indQ0 = 1) := by
  rw [indQ0_zSoft, indQ0_zHard]; norm_num

theorem lock_ii_false : ¬ (zHard indQ0 = 0 → zSoft indQ0 ≤ 1 / 5) := by
  rw [indQ0_zSoft, indQ0_zHard]; norm_num

/-- (iii)'s upper bound at `h = 0` (all hard sectors equal `0`, so `h` is uniform) also fails. -/
theorem strip_upper_false : ¬ (zSoft indQ0 ≤ (1 + 4 * zHard indQ0) / 5) := by
  rw [indQ0_zSoft, indQ0_zHard]; norm_num

/-- thm:lock (i)-(ii) exactly as worded, for every spectrum obeying its hypotheses (plus the
normalisation `Z[0] = 1`, `0 ≤ Z ≤ 1`, which only weakens the claim). -/
def LockAsWorded : Prop :=
  ∀ Z : Tw → ℝ, Z 0 = 1 → (∀ n, 0 ≤ Z n ∧ Z n ≤ 1) → DualityAll Z → S4Symm Z →
    ((zSoft Z = 1 → zHard Z = 1) ∧ (zHard Z = 1 → zSoft Z = 1)) ∧ (zHard Z = 0 → zSoft Z ≤ 1 / 5)

theorem lockAsWorded_false : ¬ LockAsWorded := fun h =>
  lock_ii_false (h indQ0 indQ0_zero indQ0_box indQ0_dualityAll indQ0_S4).2

theorem indQ0_DZ_aux : ∑ n : Tw, (-1 : ℤ) ^ (pair ![1, 0, 0, 0, 0, 1] n).val *
    (if q n = 0 then 1 else 0) = -4 := by
  rw [sum_tw]; decide +kernel

/-- The witness violates 6D Bochner positivity: at the hard class `e = (01)+(23)`,
`(DZ)[e] = -1/2`, i.e. the ledger's `P(e) = (DZ)[e]/8 = -1/16`. -/
theorem indQ0_DZ_neg : q ![1, 0, 0, 0, 0, 1] = 1 ∧ DZ indQ0 ![1, 0, 0, 0, 0, 1] = -1 / 2 := by
  refine ⟨by decide, ?_⟩
  have h := congrArg (Int.cast : ℤ → ℝ) indQ0_DZ_aux
  push_cast at h
  unfold DZ indQ0; rw [h]; norm_num

/-! ### The halves that do hold (given `Z ≤ Z[0]`, the owner's prop:Fnonneg) -/

theorem zSoft_le_one (Z : Tw → ℝ) (h0 : 0 < Z 0) (hbox : ∀ n, Z n ≤ Z 0) : zSoft Z ≤ 1 := by
  have hs := zSoft_mul Z h0.ne'
  have hle : ∑ n ∈ univ.filter (fun n => q n = 0 ∧ n ≠ 0), Z n ≤ 35 * Z 0 := by
    calc ∑ n ∈ univ.filter (fun n => q n = 0 ∧ n ≠ 0), Z n
        ≤ ∑ n ∈ univ.filter (fun n => q n = 0 ∧ n ≠ 0), Z 0 := Finset.sum_le_sum fun n _ => hbox n
      _ = 35 * Z 0 := by simp only [Finset.sum_const, card_soft_ne_zero, nsmul_eq_mul, Nat.cast_ofNat]
  by_contra hc; rw [not_le] at hc
  nlinarith [mul_pos h0 (sub_pos.mpr hc)]

theorem zHard_le_one (Z : Tw → ℝ) (h0 : 0 < Z 0) (hbox : ∀ n, Z n ≤ Z 0) : zHard Z ≤ 1 := by
  have hs := zHard_mul Z h0.ne'
  have hle : ∑ n ∈ univ.filter (fun n => q n = 1), Z n ≤ 28 * Z 0 := by
    calc ∑ n ∈ univ.filter (fun n => q n = 1), Z n
        ≤ ∑ n ∈ univ.filter (fun n => q n = 1), Z 0 := Finset.sum_le_sum fun n _ => hbox n
      _ = 28 * Z 0 := by simp only [Finset.sum_const, card_hard, nsmul_eq_mul, Nat.cast_ofNat]
  by_contra hc; rw [not_le] at hc
  nlinarith [mul_pos h0 (sub_pos.mpr hc)]

/-- (i), second half, holds under thm:duality + `S₄` + `Z ≤ Z[0]`. -/
theorem lock_i_reverse_holds (Z : Tw → ℝ) (hD : Duality Z) (hS : S4Symm Z) (h0 : 0 < Z 0)
    (hbox : ∀ n, Z n ≤ Z 0) : zHard Z = 1 → zSoft Z = 1 := fun h =>
  le_antisymm (zSoft_le_one Z h0 hbox) (by rw [← h]; exact zHard_le_zSoft Z hD hS h0)

/-- (iii)'s lower bound holds (for every `Z`, not only `h` uniform) under the same hypotheses. -/
theorem strip_lower_holds (Z : Tw → ℝ) (hD : Duality Z) (hS : S4Symm Z) (h0 : 0 < Z 0)
    (hbox : ∀ n, Z n ≤ Z 0) : (4 * zHard Z - 1) / 3 ≤ zSoft Z := by
  have h1 := zHard_le_zSoft Z hD hS h0
  have h2 := zHard_le_one Z h0 hbox
  linarith

end YMCentre.Twist
