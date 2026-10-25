-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Hurwitz.lean @ 677706748 :: BrandtBridge.Bridge.Hurwitz.riemannHypothesis_of_zeta_ne_zero
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans): the declaration verbatim,
-- docstring stripped, binding renamed `solution`, placed in namespace P2MW.S_<id>. The source's `import Mathlib` is
-- replaced by the Mathlib modules the proof's constants live in (Stage 1 used-constants at the source pin, filtered to
-- those present at 0df444a) plus the tactic front doors. No other edit. Source pin Lean v4.34.1; this pin v4.33.1.
-- Do not edit; regenerate.
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Filter Topology Metric

namespace P2MW.S_RH_riemann_hypothesis_of_zeta_ne_zero

theorem solution (hzf : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hs htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs0 : s ≠ 0 := by
      intro h0; rw [h0, riemannZeta_zero] at hs; norm_num at hs
    have hn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
      intro n h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hfe := riemannZeta_one_sub (s := 1 - s) hn (by intro h; apply hs0; linear_combination -h)
    rw [sub_sub_cancel] at hfe
    have hre : 1 / 2 < (1 - s).re := by simp; linarith
    have hζ := hzf _ hre
    rw [hfe] at hs
    have hG : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hn
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have h3 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
      apply (Complex.cpow_ne_zero_iff_of_exponent_ne_zero ?_).mpr
      · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hc : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = 0 := by
      rcases mul_eq_zero.mp hs with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h h2
            · exact absurd h h3
          · exact absurd h hG
        · exact h
      · exact absurd h hζ
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsk : s = -2 * (k : ℂ) := by
      have : (Real.pi : ℂ) * (1 - s) = (Real.pi : ℂ) * (2 * k + 1) := by linear_combination 2 * hk
      have := mul_left_cancel₀ hpi this
      linear_combination -this
    have hk0 : (0 : ℤ) ≤ k := by
      have := congrArg Complex.re hsk
      simp at this
      by_contra hkn
      have hk1 : k ≤ -1 := by omega
      have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      linarith
    rcases hk0.eq_or_lt with h | h
    · apply hs0; rw [hsk, ← h]; simp
    · apply htriv
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk0
      refine ⟨m - 1, ?_⟩
      have hm1 : 1 ≤ m := by omega
      rw [hsk, hm]
      have : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
        rw [Nat.cast_sub hm1]; simp
      rw [this]; push_cast; ring
  · exact hzf s (by linarith) hs

end P2MW.S_RH_riemann_hypothesis_of_zeta_ne_zero
