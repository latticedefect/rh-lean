-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Hurwitz.lean @ 406163015 :: BrandtBridge.Bridge.Hurwitz.riemannHypothesis_of_zeroFree_limit
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['riemannHypothesis_of_zeta_ne_zero'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_Hurwitz_ne_zero_of_zeroFree_limit'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Theorems.Thm_RH_Hurwitz_ne_zero_of_zeroFree_limit
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

-- ---- from Hurwitz.lean
namespace RH

noncomputable section
open Filter Topology Metric

namespace Hurwitz

/-- `ζ ≠ 0` on `Re s > ½` gives Mathlib's `RiemannHypothesis`. Proved from the functional equation (the
OpenAI tree reached this through its `DeBruijnLadder`). -/
private theorem riemannHypothesis_of_zeta_ne_zero (hzf : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) :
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

/-- **The forcing condition.** Zero-free analytic `F_k` on `Re s > ½`, converging locally uniformly there to an
`L` that is analytic on `Re s > ½`, nonzero at `2`, and vanishes wherever `ζ` does (in the OpenAI tree,
`L(η₀, s) = ζ(s)·(…)`), give Mathlib's `RiemannHypothesis`. -/
theorem _root_.P2MW.S_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit.solution (L : ℂ → ℂ) (_hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F L atTop {s : ℂ | 1 / 2 < s.re}) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_zeta_ne_zero
  intro s hs hz
  by_cases h1 : s = 1
  · exact riemannZeta_one_ne_zero (h1 ▸ hz)
  exact ne_zero_of_zeroFree_limit L _hL hL2 F hF hFne hconv s hs (hLζ s hs h1 hz)

end Hurwitz

end

end RH
