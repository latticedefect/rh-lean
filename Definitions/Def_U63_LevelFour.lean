-- GENERATED definitions from intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: LevelFour) :: RH.QiLevelFour.QK, RH.QiLevelFour.KQ, RH.QiLevelFour.MagicK.noConfusion, RH.QiLevelFour.MagicK.rec, RH.QiLevelFour.MagicK, RH.QiLevelFour.MagicK.casesOn, RH.QiLevelFour.MagicK.mk.noConfusion, RH.QiLevelFour.MagicK.mk, RH.QiLevelFour.MagicKW.noConfusion, RH.QiLevelFour.MagicKW.casesOn, RH.QiLevelFour.MagicKW.rec, RH.QiLevelFour.MagicKW, RH.QiLevelFour.MagicKW.mk, RH.QiLevelFour.MagicKW.mk.noConfusion
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean; laid out at the pin as module Plans.Nov11.LevelFour = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.QiLevelFour

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- The level-3 expression of the `ℚ(i)` form:
`2 M₀² + (1/π)(∫₀^∞ ĝ² k + ∫₀^∞ ĝ² k_χ) − 2 (log 2/√2) A_g(log 2)`. -/
def QK (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2
    + (1 / Real.pi) * ((∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      + ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ)
    - 2 * (Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2))

end

end RH.QiLevelFour

namespace RH.QiLevelFour

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- The level-4 `ℚ(i)` kernel: `K(τ) = k(τ) + k_χ(τ) − √2 log 2 · cos(τ log 2)`. -/
def KQ (τ : ℝ) : ℝ := archKernel τ + archKernelChi τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)

end

end RH.QiLevelFour

namespace RH.QiLevelFour

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- **A dual certificate at level 4**: far cosines (frequencies beyond `log 4`) and a multiple of the photon kernel
`Π_{log 4}` that lift `K` to a nonnegative function on `τ > 0`. -/
structure MagicK where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  far : ∀ j, Real.log 4 < s j
  c : ℝ
  lift : ∀ τ, 0 < τ →
    0 ≤ KQ τ + ∑ j, d j * Real.cos (τ * s j) + c * RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ

end

end RH.QiLevelFour

namespace RH.QiLevelFour

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- **A weighted dual certificate at level 4**: with the pole-free preimage (`g = h/4 − h''`, `ĝ = (τ² + ¼) ĥ`), the
weight `(τ² + ¼)²` multiplies the kernel and the photon term, and far cosines are added: the weighted shape grows like
`τ⁴ log τ`, so a bounded cosine sum cannot break it at large `τ`. With `c = 0` it is the `WeilMagic` shape. -/
structure MagicKW where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  far : ∀ j, Real.log 4 < s j
  c : ℝ
  lift : ∀ τ, 0 < τ →
    0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (KQ τ + c * RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ)
      + ∑ j, d j * Real.cos (τ * s j)

end

end RH.QiLevelFour
