-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicitEdges.lean @ 406163015 :: BrandtBridge.Bridge.CMWindow.Level.LSeries_ne_zero
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['norm_LSeries_sub_six_lt', 'norm_term_le', 'summable_term'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMWindow_Level_LSeries_ne_zero.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMWindow_Level_coeff_one', 'RH_CMWindow_Level_norm_coeff_le'].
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
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Theorems.Thm_RH_CMWindow_Level_coeff_one
import Theorems.Thm_RH_CMWindow_Level_norm_coeff_le
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.RelClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LevelExplicitEdges.lean
namespace RH

noncomputable section
open Filter Topology Complex
open scoped Real

namespace CMWindow.Level

variable (L : Level)

/-- Each term past `n = 1` is at most `6/n²` on `Re s ≥ 7/2`. -/
private theorem norm_term_le (s : ℂ) (hs : 7 / 2 ≤ s.re) (n : ℕ) :
    ‖LSeries.term L.coeff s n‖ ≤ 6 * (1 / (n : ℝ) ^ 2) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · positivity
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hle : (n : ℝ) ^ ((7 : ℝ) / 2) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le h1 hs
    have h72 : (n : ℝ) ^ ((7 : ℝ) / 2) = (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos _)]
    calc ‖L.coeff n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := L.norm_coeff_le n
      _ = 6 * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ ((7 : ℝ) / 2) := by
          rw [h72]; field_simp
      _ ≤ 6 * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ s.re :=
          mul_le_mul_of_nonneg_left hle (by positivity)

private theorem summable_term (s : ℂ) (hs : 7 / 2 ≤ s.re) : Summable (LSeries.term L.coeff s) :=
  Summable.of_norm_bounded (hasSum_zeta_two.summable.mul_left 6) (L.norm_term_le s hs)

/-- **Zero-free half-plane at every level:** `|𝒮(s) − 6| ≤ 6(π²/6 − 1) < 6` on `Re s ≥ 7/2`. -/
private theorem norm_LSeries_sub_six_lt (s : ℂ) (hs : 7 / 2 ≤ s.re) :
    ‖LSeries L.coeff s - 6‖ < 6 := by
  have hsum := L.summable_term s hs
  have hsplit := hsum.tsum_eq_add_tsum_ite 1
  have h1 : LSeries.term L.coeff s 1 = 6 := by
    rw [LSeries.term_def]; simp [L.coeff_one]
  have hrest : LSeries L.coeff s - 6 =
      ∑' n, (if n = 1 then 0 else LSeries.term L.coeff s n) := by
    unfold LSeries; rw [hsplit, h1]; ring
  -- the comparison series `Σ_{n ≠ 1} 6/n² = 6(π²/6 − 1)`
  have hz : HasSum (Function.update (fun n : ℕ => 1 / (n : ℝ) ^ 2) 1 0) (0 - 1 + Real.pi ^ 2 / 6) := by
    have := hasSum_zeta_two.update 1 0
    simpa using this
  have hcmp : ∀ n, ‖(if n = 1 then 0 else LSeries.term L.coeff s n)‖ ≤
      6 * Function.update (fun n : ℕ => 1 / (n : ℝ) ^ 2) 1 0 n := by
    intro n
    by_cases hn : n = 1
    · subst hn; simp
    · rw [Function.update_of_ne hn]
      simp only [hn, ↓reduceIte]
      exact L.norm_term_le s hs n
  have hbound : ‖∑' n, (if n = 1 then 0 else LSeries.term L.coeff s n)‖ ≤
      6 * (0 - 1 + Real.pi ^ 2 / 6) :=
    tsum_of_norm_bounded (hz.mul_left 6) hcmp
  have hpi : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [hrest]
  linarith

theorem _root_.P2MW.S_RH_CMWindow_Level_LSeries_ne_zero.solution (s : ℂ) (hs : 7 / 2 ≤ s.re) : LSeries L.coeff s ≠ 0 := by
  intro h
  have := L.norm_LSeries_sub_six_lt s hs
  rw [h, zero_sub, norm_neg] at this
  norm_num at this

end CMWindow.Level

namespace CMStrip
open WeilWindow CMWindow Theta

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### The right edge -/

/-! ### The left edge -/

/-! ### The zeros in a box, and the horizontal edges -/

end StripLevel

end CMStrip
end
end RH
