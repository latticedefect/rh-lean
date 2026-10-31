-- GENERATED from new-physics/brandt_bridge/BrandtBridge/FreeItems.lean @ 406163015 :: BrandtBridge.Bridge.FreeItems.cosTransform_decay
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_FreeItems_cosTransform_decay.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_FreeItems_cosTransform_eq_fourier'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_DigammaSeries_LogGammaSeq
import Definitions.Def_RH_Ostmann_DensityDigammaTerm
import Theorems.Thm_RH_FreeItems_cosTransform_eq_fourier
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from FreeItems.lean
/-! ## The digamma series on `Re z > 0` (verbatim from PrimeNumberTheoremAnd, Robby Sneiderman) -/

namespace RH.DigammaSeries

open Filter Topology Finset Nat Complex

/-! ## Elementary helper lemmas -/

/-! ## The complex logarithmic Gamma sequence -/

/-! ## The series on the right half-plane -/

end RH.DigammaSeries

/-! ## The sharp digamma bound on the strip `1/8 ≤ Re z ≤ 3` (verbatim from OpenAI's `Ostmann.ZeroDensity`) -/

namespace RH

noncomputable section

namespace FreeItems

/-! ## Item 1: the conductor term of the level's logarithmic derivative -/

/-! ## Item 3: the archimedean integrand of a test function is integrable -/

section Arch
open MeasureTheory Complex
open scoped FourierTransform ContDiff Real
open WeilParity

/-- **Decay of the cosine transform of a test function:** it is continuous and `|ĝ(r)| (1+|r|)³` is bounded
(Schwartz decay of the Fourier transform of a smooth compactly supported function). -/
lemma _root_.P2MW.S_RH_FreeItems_cosTransform_decay.solution {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Continuous (cosTransform g) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |cosTransform g r| * (1 + |r|) ^ 3 ≤ C := by
  have hg : Continuous g := hs.continuous
  let F : SchwartzMap ℝ ℂ := (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hs)
  have hcos : ∀ r, cosTransform g r = ((SchwartzMap.fourierTransformCLM ℂ F) (r / (2 * π))).re := by
    intro r
    rw [cosTransform_eq_fourier hg hc r]
    rfl
  set G := SchwartzMap.fourierTransformCLM ℂ F with hG
  refine ⟨?_, ?_⟩
  · have : cosTransform g = fun r => (G (r / (2 * π))).re := funext hcos
    rw [this]
    exact Complex.continuous_re.comp (G.continuous.comp (by fun_prop))
  · obtain ⟨C0, hC0⟩ := G.decay 0 0
    obtain ⟨C3, hC3⟩ := G.decay 3 0
    refine ⟨343 * 4 * (C0 + C3), ?_, fun r => ?_⟩
    · have := hC0.1
      have := hC3.1
      positivity
    · set x : ℝ := r / (2 * π) with hx
      have h0 := hC0.2 x
      have h3 := hC3.2 x
      simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs] at h0 h3
      have hpi : π < 7 / 2 := by
        have := Real.pi_lt_d2
        norm_num at this ⊢
        linarith
      have hpi0 := Real.pi_pos
      have hr : |r| = 2 * π * |x| := by
        rw [hx, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
        field_simp
      have h1 : 1 + |r| ≤ 7 * (1 + |x|) := by
        rw [hr]; nlinarith [abs_nonneg x]
      have h1' : (1 + |r|) ^ 3 ≤ 343 * (1 + |x|) ^ 3 := by
        calc (1 + |r|) ^ 3 ≤ (7 * (1 + |x|)) ^ 3 := by
              apply pow_le_pow_left₀ (by positivity) h1
          _ = 343 * (1 + |x|) ^ 3 := by ring
      have h2 : (1 + |x|) ^ 3 ≤ 4 * (1 + |x| ^ 3) := by
        nlinarith [mul_nonneg (sq_nonneg (|x| - 1)) (by positivity : (0:ℝ) ≤ 1 + |x|)]
      have hcr : |cosTransform g r| ≤ ‖G x‖ := by
        rw [hcos r]; exact Complex.abs_re_le_norm _
      have hn : 0 ≤ ‖G x‖ := norm_nonneg _
      calc |cosTransform g r| * (1 + |r|) ^ 3 ≤ ‖G x‖ * (343 * (1 + |x|) ^ 3) := by
            apply mul_le_mul hcr h1' (by positivity) hn
        _ ≤ ‖G x‖ * (343 * (4 * (1 + |x| ^ 3))) := by
            gcongr
        _ = 343 * 4 * (‖G x‖ + |x| ^ 3 * ‖G x‖) := by ring
        _ ≤ 343 * 4 * (C0 + C3) := by
            gcongr

end Arch

end FreeItems

end

end RH
