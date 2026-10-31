-- GENERATED from new-physics/brandt_bridge/BrandtBridge/FreeItems.lean @ 406163015 :: BrandtBridge.Bridge.FreeItems.archWeight_abs_le
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_FreeItems_archWeight_abs_le.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_FreeItems_archWeight_eq_digamma', 'RH_Ostmann_sharp_digamma_strip'].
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
import Theorems.Thm_RH_FreeItems_archWeight_eq_digamma
import Theorems.Thm_RH_Ostmann_sharp_digamma_strip
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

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

/-- **The digamma bound** `|Re ψ(¼ + ir/2)| ≤ (59 + |γ|) + log(|r|/2 + 2)`, from the sharp positive-strip estimate
`BrandtBridge.Ostmann.sharp_digamma_strip`. -/
theorem _root_.P2MW.S_RH_FreeItems_archWeight_abs_le.solution (r : ℝ) :
    |archWeight r| ≤ (59 + |Real.eulerMascheroniConstant|) + Real.log (|r| / 2 + 2) := by
  set z : ℂ := 1 / 4 + ((r / 2 : ℝ) : ℂ) * I with hz
  have hre : z.re = 1 / 4 := by simp [hz]
  have him : z.im = r / 2 := by simp [hz]
  have h := RH.Ostmann.sharp_digamma_strip z (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rw [him, abs_div, abs_two] at h
  have h1 : ‖Complex.digamma z‖ ≤ Real.log (|r| / 2 + 2) + (59 + |Real.eulerMascheroniConstant|) := by
    have hx : (1 : ℝ) ≤ |r| / 2 + 2 := by linarith [abs_nonneg r]
    have hL : ‖((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ = Real.log (|r| / 2 + 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx)]
    calc ‖Complex.digamma z‖ = ‖(Complex.digamma z - ((Real.log (|r| / 2 + 2) : ℝ) : ℂ)) +
          ((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖Complex.digamma z - ((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ +
          ‖((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hL]; linarith
  rw [archWeight_eq_digamma]
  calc |(Complex.digamma z).re| ≤ ‖Complex.digamma z‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by linarith

end Arch

end FreeItems

end

end RH
