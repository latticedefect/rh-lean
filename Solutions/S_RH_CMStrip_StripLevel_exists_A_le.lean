-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LeftEdge.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.exists_A_le
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['exists_D_ne_zero', 'exists_R_lt_one', 'exists_first_D'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_exists_A_le.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_LSeries_dual_factor', 'RH_CMStrip_StripLevel_Lam_analyticOnNhd', 'RH_CMStrip_StripLevel_Lam_not_identically_zero', 'RH_CMStrip_StripLevel_N0_ne_zero', 'RH_CMStrip_StripLevel_R_tendsto_zero', 'RH_CMStrip_StripLevel_sqrtScale_ne', 'RH_CMStrip_completed_dual_eq_LSeries'].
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
import Theorems.Thm_RH_CMStrip_LSeries_dual_factor
import Theorems.Thm_RH_CMStrip_StripLevel_Lam_analyticOnNhd
import Theorems.Thm_RH_CMStrip_StripLevel_Lam_not_identically_zero
import Theorems.Thm_RH_CMStrip_StripLevel_N0_ne_zero
import Theorems.Thm_RH_CMStrip_StripLevel_R_tendsto_zero
import Theorems.Thm_RH_CMStrip_StripLevel_sqrtScale_ne
import Theorems.Thm_RH_CMStrip_completed_dual_eq_LSeries
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Map
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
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

/-- The dual has a nonzero coefficient (else `Λ ≡ 0` on `Re s < −1/2`, hence everywhere). -/
private lemma exists_D_ne_zero : ∃ n, L.D n ≠ 0 := by
  by_contra hcon'
  have hcon : ∀ n, L.D n = 0 := fun n => by_contra fun h => hcon' ⟨n, h⟩
  have hLS : ∀ w, LSeries L.D w = 0 := by
    intro w
    have : L.D = 0 := funext hcon
    rw [this, LSeries_zero]; rfl
  have hzero : ∀ s : ℂ, s.re < -1 / 2 → L.Lam s = 0 := by
    intro s hs
    show completed L.coeff L.D L.q s = 0
    rw [completed_dual_eq_LSeries L hs, hLS]; simp
  have hopen : IsOpen {s : ℂ | s.re < -1 / 2} := isOpen_lt Complex.continuous_re continuous_const
  have h0 : ((-1 : ℂ)) ∈ {s : ℂ | s.re < -1 / 2} := by simp; norm_num
  have hev : L.Lam =ᶠ[𝓝 (-1 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds h0] with s hs
    exact hzero s hs
  have hall := (Lam_analyticOnNhd L).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ _) hev
  obtain ⟨s, hs⟩ := Lam_not_identically_zero L
  exact hs (hall (Set.mem_univ s))

/-- The first nonzero dual index `N₀`: nonzero, and all earlier coefficients vanish. -/
private lemma exists_first_D : ∃ N₀ : ℕ, L.D N₀ ≠ 0 ∧ ∀ n < N₀, L.D n = 0 := by
  classical
  refine ⟨Nat.find (exists_D_ne_zero L), Nat.find_spec (exists_D_ne_zero L), fun n hn => ?_⟩
  have := Nat.find_min (exists_D_ne_zero L) hn
  simpa using this

/-! ### 1. The remainder `R` tends to `0` -/

section RBound

variable {N₀ : ℕ} (hN₀ : L.D N₀ ≠ 0)

include hN₀ in
/-- **`‖R w‖ < 1` for `Re w` large.** -/
private theorem exists_R_lt_one : ∃ W : ℝ, ∀ w : ℂ, W ≤ w.re → ‖R L N₀ w‖ < 1 := by
  have h := (R_tendsto_zero L hN₀).eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  rw [eventually_comap] at h
  obtain ⟨W, hW⟩ := (h.and (eventually_ge_atTop 0)).exists_forall_of_atTop |>.imp fun W hW => hW
  refine ⟨W, fun w hw => ?_⟩
  have := (hW w.re hw).1 w rfl
  simpa using this

end RBound

/-! ### 2. `Λ ≠ 0` far to the left -/

/-- **The left edge is zero-free far enough left.** There is `A ≤ −1` with `Λ(s) ≠ 0` whenever `Re s ≤ A`. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_exists_A_le.solution : ∃ A : ℝ, A ≤ -1 ∧ ∀ s : ℂ, s.re ≤ A → L.Lam s ≠ 0 := by
  obtain ⟨N₀, hN₀, hbelow⟩ := exists_first_D L
  obtain ⟨W, hW⟩ := exists_R_lt_one L hN₀
  refine ⟨2 - max W 3, ?_, fun s hs => ?_⟩
  · have := le_max_right W 3; linarith
  have hw3 : 3 ≤ (2 - s).re := by
    have := le_max_right W 3; simp; linarith
  have hwW : W ≤ (2 - s).re := by
    have := le_max_left W 3; simp; linarith
  have hs : s.re < -1 / 2 := by simp at hw3; linarith
  have hR := hW _ hwW
  have h1R : 1 + R L N₀ (2 - s) ≠ 0 := by
    intro h
    have : R L N₀ (2 - s) = -1 := by linear_combination h
    rw [this] at hR; simp at hR
  have hN0 := N0_ne_zero L hN₀
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hw0 : (2 - s) ≠ 0 := fun h => by simp [h] at hw3; linarith
  have hNp : (N₀ : ℂ) ^ (-(2 - s)) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (neg_ne_zero.mpr hw0)).mpr hNc
  have hA : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ (2 - s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl (sqrtScale_ne L)
  have hΓ : Complex.Gamma (2 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  show completed L.coeff L.D L.q s ≠ 0
  rw [completed_dual_eq_LSeries L hs, LSeries_dual_factor L N₀ hN₀ hbelow (by linarith)]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hA hΓ) (mul_ne_zero (mul_ne_zero hN₀ hNp) h1R))

/-! ### 3. The explicit formula without `hleft` -/

end StripLevel

end CMStrip
end
end RH
