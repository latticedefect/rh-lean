import V304Gain
import V304Count
import V304Disjoint

noncomputable section
open Finset
namespace DesertTargetAudit.V304
open UnequalSplit

lemma actual_tent_dual_lower (x : ℕ) (hx256 : 256 ≤ x)
    (hentry : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Real.sqrt x / 4 →
      eta / (2 * Real.sqrt x) ≤ ktildeZeroExt x 2 (m*(center x m+1)))
    (hscale2 : 2 ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ)) :
    eta / 13824 * Real.sqrt (scaleCut x : ℝ) ≤
      dualValue (2*x) (ktildeZeroExt x 2) (test x (scaleCut x)) := by
  have hxpos : 0 < x := by omega
  have hM : 2 ≤ scaleCut x := Nat.le_floor hscale2
  have hgain (m : ℕ) (hmS : m ∈ evenSquarefree (scaleCut x)) :
      eta / (256 * Real.sqrt (m : ℝ)) ≤
        ∑ n ∈ Icc 1 (2*x),
          (mobiusLift (2*x) (ktildeZeroExt x 2) n -
            mobiusLift (2*x) (ktildeZeroExt x 2) (n+1)) * tent x m n := by
    obtain ⟨hm, hmM, he, hsf⟩ := mem_evenSquarefree.mp hmS
    have hscale : (m : ℝ) ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ) :=
      (show (m : ℝ) ≤ scaleCut x by exact_mod_cast hmM).trans (scaleCut_le x)
    have hbig := cube_bound_of_smallScale x m hscale
    have hcube : 4096 * m ^ 3 ≤ x := by nlinarith
    have hpow : m ^ 2 ≤ m ^ 3 := by
      have h := Nat.mul_le_mul_left (m*m) (show 1 ≤ m by omega)
      nlinarith
    have hnat : 16 * m ^ 2 ≤ x := by nlinarith
    have hroot : (4 : ℝ) * m ≤ Real.sqrt (x : ℝ) :=
      Real.le_sqrt_of_sq_le (by
        norm_num [mul_pow]
        exact_mod_cast hnat)
    have hmroot : (m : ℝ) ≤ Real.sqrt x / 4 := by linarith
    exact single_tent_gain x m hx256 hm hcube he hsf hscale (hentry m hm hmroot)
  have hsum := Finset.sum_le_sum hgain
  have hcount := evenSquarefree_sum_inv_sqrt_lower (scaleCut x) hM
  have hcoef : 0 ≤ eta / 256 := div_nonneg eta_pos.le (by norm_num)
  calc
    eta / 13824 * Real.sqrt (scaleCut x : ℝ) =
        (eta / 256) * (Real.sqrt (scaleCut x : ℝ) / 54) := by ring
    _ ≤ (eta / 256) * ∑ m ∈ evenSquarefree (scaleCut x), 1 / Real.sqrt (m : ℝ) :=
      mul_le_mul_of_nonneg_left hcount hcoef
    _ = ∑ m ∈ evenSquarefree (scaleCut x), eta / (256 * Real.sqrt (m : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ ≤ ∑ m ∈ evenSquarefree (scaleCut x), ∑ n ∈ Icc 1 (2*x),
        (mobiusLift (2*x) (ktildeZeroExt x 2) n -
          mobiusLift (2*x) (ktildeZeroExt x 2) (n+1)) * tent x m n := hsum
    _ = dualValue (2*x) (ktildeZeroExt x 2) (test x (scaleCut x)) := by
      rw [dualValue_eq_jump (2*x) (ktildeZeroExt x 2) (ktildeZeroExt_support hxpos)
        (test x (scaleCut x)) (test_zero x (scaleCut x))]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      exact (Finset.mul_sum _ _ _).symm

/-- Every complete-column representation has a polynomial absolute cost.
This concerns the fixed rho price, not the signed reader or RH. -/
theorem actual_unequal_split_representation_cost_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ c : ℕ × ℕ → ℝ, ColumnRep (2*x) c (ktildeZeroExt x 2) →
        c₁ * (x : ℝ) ^ (1 / 6 : ℝ) ≤
          ∑ p ∈ splitPairs (2*x), rho p.1 p.2 * |c p| := by
  obtain ⟨E, hE⟩ := entry_positive
  obtain ⟨T, hT⟩ := exists_scaleCut_threshold
  let c₁ : ℝ := eta / 13824 * Real.sqrt (smallScale / 2)
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    exact mul_pos (div_pos eta_pos (by norm_num))
      (Real.sqrt_pos.2 (div_pos smallScale_pos (by norm_num)))
  refine ⟨c₁, hc₁, max 256 (max E T), ?_⟩
  intro x hx c hc
  have hx256 : 256 ≤ x := (le_max_left _ _).trans hx
  have hxE : E ≤ x := (le_max_left E T).trans ((le_max_right _ _).trans hx)
  have hxT : T ≤ x := (le_max_right E T).trans ((le_max_right _ _).trans hx)
  have hxpos : 0 < x := by omega
  have hs := hT x hxT
  have hdual := actual_tent_dual_lower x hx256 (fun m hm hms => hE x m hxE hm hms) hs
  have hroot := scaleCut_sqrt_lower x hs
  have hmul := mul_le_mul_of_nonneg_left hroot (div_nonneg eta_pos.le (by norm_num : (0 : ℝ) ≤ 13824))
  have hscale : c₁ * (x : ℝ) ^ (1 / 6 : ℝ) ≤
      eta / 13824 * Real.sqrt (scaleCut x : ℝ) := by
    dsimp [c₁]
    nlinarith
  have hbig := scaleCut_cube_bound x
  have hcube : 4096 * (scaleCut x) ^ 3 ≤ x := by nlinarith
  have hsep := aggregate_hsep_of_cube_bound x (scaleCut x) hcube
  have hadm := aggregate_dualAdmissible x (scaleCut x) hsep
  have hcost := dualValue_le_cost (2*x) c (ktildeZeroExt x 2)
    (ktildeZeroExt_support hxpos) hc (test x (scaleCut x))
    (test_zero x (scaleCut x)) hadm
  exact hscale.trans (hdual.trans ((le_abs_self _).trans hcost))

theorem actual_unequal_split_repBounded_cost_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ B : ℝ, RepBounded (2*x) B (mobiusLift (2*x) (ktildeZeroExt x 2)) →
        c₁ * (x : ℝ) ^ (1 / 6 : ℝ) ≤ B := by
  obtain ⟨c₁, hc₁, X₀, h⟩ := actual_unequal_split_representation_cost_lower_bound
  refine ⟨c₁, hc₁, max 1 X₀, ?_⟩
  intro x hx B hB
  have hxpos : 0 < x := by omega
  obtain ⟨c, _, hc, hcost⟩ :=
    universal_of_repBounded (2*x) B (ktildeZeroExt x 2) (ktildeZeroExt_support hxpos) hB
  exact (h x (by omega) c hc).trans hcost

end DesertTargetAudit.V304
