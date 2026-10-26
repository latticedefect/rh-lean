-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicit.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.boundary_zero_free
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_boundary_zero_free.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_ArgumentPrinciple_openRect_eq', 'RH_CMStrip_StripLevel_Lam_ne_zero_of_large_re'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_CMStrip_Window
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_Qlevel
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Theorems.Thm_RH_ArgumentPrinciple_openRect_eq
import Theorems.Thm_RH_CMStrip_StripLevel_Lam_ne_zero_of_large_re
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from LevelExplicit.lean
namespace RH

noncomputable section
open Filter Topology Complex MeasureTheory intervalIntegral
open scoped Real

namespace CMStrip
open WeilWindow CMWindow Theta
open RH.ArgumentPrinciple

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### 1. The rectangle and its zeros -/

/-- **The boundary of the rectangle is zero-free**, given zero-freeness on the horizontal segments and on the
left segment (the right edge `Re s = b ≥ 7/2` is automatic). -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_boundary_zero_free.solution {a b T : ℝ} (hab : a ≤ b) (hb : 7 / 2 ≤ b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0) :
    ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0 := by
  intro s ⟨hsR, hsO⟩
  have hTT : -T ≤ T := by linarith
  simp only [rect, Complex.mem_reProdIm, llc_re, llc_im, urc_re, urc_im, Set.uIcc_of_le hab,
    Set.uIcc_of_le hTT, Set.mem_Icc] at hsR
  rw [openRect_eq (by simpa using hab) (by simpa using hTT)] at hsO
  simp only [llc_re, llc_im, urc_re, urc_im, Complex.mem_reProdIm, Set.mem_Ioo, not_and_or, not_lt] at hsO
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsR
  have habs : |s.im| ≤ T := abs_le.2 ⟨h3, h4⟩
  rcases hsO with (h | h) | (h | h)
  · exact hleft s (le_antisymm h h1) habs
  · exact L.Lam_ne_zero_of_large_re (by rw [le_antisymm h2 h]; exact hb)
  · exact hhor s h1 h2 (by rw [abs_of_nonpos (by linarith)]; linarith)
  · exact hhor s h1 h2 (by rw [abs_of_nonneg (by linarith)]; linarith)

/-! ### 3. The window form of the level at finite height -/

end StripLevel

end CMStrip
end
end RH
