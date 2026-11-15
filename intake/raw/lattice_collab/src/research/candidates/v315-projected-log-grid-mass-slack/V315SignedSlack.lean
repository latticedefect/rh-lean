import V315LogMass

noncomputable section

open Finset
open scoped BigOperators

namespace DesertTargetAudit.V315

def componentSlack (x w sigma M : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  M - sigma * V314.FlogPerp x w g n

def totalSlack (x w sigma M : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ interior x w, V314.logWeight x w n * componentSlack x w sigma M g n

/-- The original intercept, slope and every original interior F coordinate remain
attached, including when the signed coordinates vanish at sigma = 0. -/
structure RetainedData (x w : ℝ) where
  intercept : ℝ
  slope : ℝ
  bridge : {n : ℕ // n ∈ interior x w} → ℝ
  maximum : ℝ
  slack : {n : ℕ // n ∈ interior x w} → ℝ
  total : ℝ

def retainedData (x w sigma M : ℝ) (g : ℕ → ℝ) : RetainedData x w where
  intercept := V314.fitIntercept x w g
  slope := V314.fitSlope x w g
  bridge := fun n => V314.FlogPerp x w g n
  maximum := M
  slack := fun n => componentSlack x w sigma M g n
  total := totalSlack x w sigma M g

theorem retainedData_injective {x w : ℝ} (hx : 0 < x)
    (hc : 2 ≤ (V282.blk x w).card) (sigma M N : ℝ) (g h : ℕ → ℝ)
    (he : retainedData x w sigma M g = retainedData x w sigma N h) :
    ∀ n ∈ V282.blk x w, g n = h n := by
  apply V314.retained_bridge_injective hx hc g h
  · exact congrArg RetainedData.intercept he
  · exact congrArg RetainedData.slope he
  · intro n hn
    exact congrArg (fun d : RetainedData x w => d.bridge ⟨n, hn⟩) he

theorem signed_slack_identity {x : ℝ} (w sigma A : ℝ) (hx : 0 < x) (g : ℕ → ℝ) :
    sigma * V298.Dtilde x w g = logWeightMass x w * A - totalSlack x w sigma A g := by
  rw [V314.Dtilde_eq_logWeight_bridge w hx g]
  unfold logWeightMass totalSlack componentSlack
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem signed_max_exists {x w : ℝ} (hc : 3 ≤ (V282.blk x w).card)
    (sigma : ℝ) (g : ℕ → ℝ) :
    ∃ M : ℝ, (∃ n0 ∈ interior x w, M = sigma * V314.FlogPerp x w g n0) ∧
      ∀ n ∈ interior x w, sigma * V314.FlogPerp x w g n ≤ M := by
  obtain ⟨n0, hn0, hmax⟩ := Finset.exists_max_image (interior x w)
    (fun n => sigma * V314.FlogPerp x w g n) (V314.interior_nonempty_of_three_le_card hc)
  exact ⟨sigma * V314.FlogPerp x w g n0, ⟨n0, hn0, rfl⟩, hmax⟩

theorem signed_max_slack {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hc : 3 ≤ (V282.blk x w).card) (sigma M : ℝ) (g : ℕ → ℝ)
    (hattained : ∃ n0 ∈ interior x w, M = sigma * V314.FlogPerp x w g n0)
    (hmax : ∀ n ∈ interior x w, sigma * V314.FlogPerp x w g n ≤ M) :
    (∀ n ∈ interior x w, 0 ≤ componentSlack x w sigma M g n) ∧
      0 ≤ totalSlack x w sigma M g ∧
      sigma * V298.Dtilde x w g = logWeightMass x w * M - totalSlack x w sigma M g ∧
      sigma * V298.Dtilde x w g ≤ logWeightMass x w * M ∧
      ∃ n0 ∈ interior x w, componentSlack x w sigma M g n0 = 0 := by
  have hslack : ∀ n ∈ interior x w, 0 ≤ componentSlack x w sigma M g n :=
    fun n hn => sub_nonneg.mpr (hmax n hn)
  have htotal : 0 ≤ totalSlack x w sigma M g :=
    Finset.sum_nonneg (fun n hn => mul_nonneg (V314.logWeight_pos hx hw hc hn).le (hslack n hn))
  have he := signed_slack_identity w sigma M hx g
  refine ⟨hslack, htotal, he, by linarith, ?_⟩
  obtain ⟨n0, hn0, hM⟩ := hattained
  exact ⟨n0, hn0, by simp [componentSlack, hM]⟩

theorem short_block {x w : ℝ} (hx : 0 < x) (hc : (V282.blk x w).card ≤ 2)
    (g : ℕ → ℝ) : interior x w = ∅ ∧ logWeightMass x w = 0 ∧ V298.Dtilde x w g = 0 :=
  ⟨V314.interior_empty_of_card_le_two hc, logWeightMass_zero_of_card_le_two hc,
    V314.Dtilde_zero_of_card_le_two hx hc g⟩

theorem Dtilde_le_of_nonneg_Flog_majorant (x w sigma G : ℝ) (g : ℕ → ℝ)
    (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) (hG : 0 ≤ G)
    (hmajorant : ∀ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2),
      sigma * V314.FlogPerp x w g n ≤ G) :
    sigma * V298.Dtilde x w g ≤ (w - 1) * G / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hcard := two_width_card hx hw
  have hw16 : w ≤ 16 := by have := (two_width_bounds hw).2; linarith
  calc
    sigma * V298.Dtilde x w g =
        ∑ n ∈ interior x w, V314.logWeight x w n * (sigma * V314.FlogPerp x w g n) := by
      rw [V314.Dtilde_eq_logWeight_bridge w hx0 g, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ ≤ ∑ n ∈ interior x w, V314.logWeight x w n * G := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (hmajorant n hn) (V314.logWeight_pos hx0 hw16 hcard hn).le
    _ = logWeightMass x w * G := (Finset.sum_mul ..).symm
    _ ≤ ((w - 1) / Real.sqrt x) * G :=
      mul_le_mul_of_nonneg_right (logWeightMass_bounds hx hw).2 hG
    _ = (w - 1) * G / Real.sqrt x := by ring

end DesertTargetAudit.V315
