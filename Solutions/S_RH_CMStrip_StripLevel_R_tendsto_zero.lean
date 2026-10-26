-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LeftEdge.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.R_tendsto_zero
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['norm_R_le', 'summable_Rmaj', 'tendsto_geom'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_R_tendsto_zero.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_N0_ne_zero'].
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
import Definitions.Def_RH_CMStrip_Rmaj
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Theorems.Thm_RH_CMStrip_StripLevel_N0_ne_zero
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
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
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.RelClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LeftEdge.lean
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

/-! ### 0. A first nonzero dual index exists -/

/-! ### 1. The remainder `R` tends to `0` -/

section RBound

variable {N₀ : ℕ} (hN₀ : L.D N₀ ≠ 0)

include hN₀ in
private lemma summable_Rmaj : Summable (Rmaj L N₀) := by
  have hN0 := N0_ne_zero L hN₀
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hDN : 0 < ‖L.D N₀‖ := norm_pos_iff.mpr hN₀
  have hs : Summable (fun n : ℕ => (6 * (N₀ : ℝ) ^ (3 : ℝ) / ‖L.D N₀‖) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · unfold Rmaj; split_ifs <;> positivity
  · unfold Rmaj
    split_ifs with h
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) h)
      have hb := L.dual_bound n
      have e1 : (((n : ℝ) / N₀) ^ (-(3 : ℝ))) = (N₀ : ℝ) ^ (3 : ℝ) * ((n : ℝ) ^ (3 : ℝ))⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow hn0.le hNpos.le, inv_div]
        field_simp
      have e2 : ((n : ℝ) ^ (3 : ℝ))⁻¹ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [← mul_inv, ← Real.rpow_add hn0]; norm_num
      rw [norm_div, e1, e2]
      have hpos : 0 < ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
      have hnn : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
      calc ‖L.D n‖ / ‖L.D N₀‖ * ((N₀ : ℝ) ^ (3 : ℝ) *
            (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹))
          ≤ (6 * (n : ℝ) ^ ((3 : ℝ) / 2)) / ‖L.D N₀‖ * ((N₀ : ℝ) ^ (3 : ℝ) *
            (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)) := by
            gcongr
        _ = _ := by field_simp
    · positivity

include hN₀ in
/-- **Norm bound for the remainder.** For `Re w ≥ 3`, `‖R w‖ ≤ C · ρ^{Re w − 3}` with `ρ = N₀/(N₀+1)` and
`C = Σ_{n>N₀} ‖D n/D N₀‖ (n/N₀)^{−3}` (finite, `summable_Rmaj`; `C ≤ (6 N₀³/‖D N₀‖) Σ n^{−3/2}`). -/
private theorem norm_R_le {w : ℂ} (hw : 3 ≤ w.re) :
    ‖R L N₀ w‖ ≤ (∑' n, Rmaj L N₀ n) * (((N₀ : ℝ) / ((N₀ : ℝ) + 1)) ^ (w.re - 3)) := by
  have hN0 := N0_ne_zero L hN₀
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
  set ρ : ℝ := (N₀ : ℝ) / ((N₀ : ℝ) + 1) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set t : ℝ := w.re - 3 with ht
  have ht0 : 0 ≤ t := by linarith
  have hHS : HasSum (fun n => Rmaj L N₀ n * ρ ^ t) ((∑' n, Rmaj L N₀ n) * ρ ^ t) :=
    (summable_Rmaj L hN₀).hasSum.mul_right _
  unfold R
  refine tsum_of_norm_bounded hHS (fun n => ?_)
  by_cases h : N₀ < n
  · simp only [h, ite_true, Rmaj]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) h)
    set x : ℝ := (n : ℝ) / N₀ with hx
    have hx0 : 0 < x := by positivity
    have hcast : ((n : ℂ) / N₀) = (x : ℂ) := by rw [hx]; push_cast; rfl
    have hxge : ((N₀ : ℝ) + 1) / N₀ ≤ x := by
      rw [hx]; gcongr
      exact_mod_cast h
    have hxinv : x⁻¹ ≤ ρ := by
      calc x⁻¹ ≤ (((N₀ : ℝ) + 1) / N₀)⁻¹ := inv_anti₀ (by positivity) hxge
        _ = ρ := by rw [hρ, inv_div]
    rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have e1 : x ^ (-w).re = x ^ (-(3 : ℝ)) * x⁻¹ ^ t := by
      rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
      congr 1
      simp [ht]; ring
    rw [e1]
    have e2 : x⁻¹ ^ t ≤ ρ ^ t := Real.rpow_le_rpow (by positivity) hxinv ht0
    calc ‖L.D n / L.D N₀‖ * (x ^ (-(3 : ℝ)) * x⁻¹ ^ t)
        = (‖L.D n / L.D N₀‖ * x ^ (-(3 : ℝ))) * x⁻¹ ^ t := by ring
      _ ≤ (‖L.D n / L.D N₀‖ * x ^ (-(3 : ℝ))) * ρ ^ t := by gcongr
  · simp [h, Rmaj]

include hN₀ in
/-- The geometric factor tends to `0`. -/
private lemma tendsto_geom : Tendsto (fun t : ℝ => ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) ^ t) atTop (𝓝 0) := by
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero (N0_ne_zero L hN₀)
  have hpos : 0 < (N₀ : ℝ) / ((N₀ : ℝ) + 1) := by positivity
  refine tendsto_rpow_atTop_of_base_lt_one _ (by linarith) ?_
  rw [div_lt_one (by positivity)]; linarith

include hN₀ in
/-- **`R → 0` as `Re w → ∞`.** -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_R_tendsto_zero.solution :
    Tendsto (fun w : ℂ => R L N₀ w) (comap Complex.re atTop) (𝓝 0) := by
  have hre : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  have hg : Tendsto (fun w : ℂ => (∑' n, Rmaj L N₀ n) *
      (((N₀ : ℝ) / ((N₀ : ℝ) + 1)) ^ (w.re - 3))) (comap Complex.re atTop) (𝓝 0) := by
    have h1 := (tendsto_geom L hN₀).comp (tendsto_atTop_add_const_right _ (-3) hre)
    have := h1.const_mul (∑' n, Rmaj L N₀ n)
    simpa [Function.comp_def, sub_eq_add_neg] using this
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hre.eventually (eventually_ge_atTop 3)] with w hw
  exact norm_R_le L hN₀ hw

end RBound

/-! ### 2. `Λ ≠ 0` far to the left -/

/-! ### 3. The explicit formula without `hleft` -/

end StripLevel

end CMStrip
end
end RH
