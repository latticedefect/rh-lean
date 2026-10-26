-- GENERATED from new-physics/brandt_bridge/BrandtBridge/DualConductor.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.completed_dual_eq_LSeries
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['sqrt_div_cpow_eq', 'theta_dual_fricke'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_completed_dual_eq_LSeries.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_completed_swap', 'RH_CMWindow_Level_norm_coeff_le', 'RH_Theta_ThetaAux_mellin_theta_eq', 'RH_Theta_ThetaAux_mellin_theta_split', 'RH_Theta_ThetaAux_rate_pos'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Theorems.Thm_RH_CMStrip_completed_swap
import Theorems.Thm_RH_CMWindow_Level_norm_coeff_le
import Theorems.Thm_RH_Theta_ThetaAux_mellin_theta_eq
import Theorems.Thm_RH_Theta_ThetaAux_mellin_theta_split
import Theorems.Thm_RH_Theta_ThetaAux_rate_pos
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from DualConductor.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-- **Item 1.** The Fricke identity read for the dual: `θ_D(1/y) = −y² θ_S(y)`. -/
private theorem theta_dual_fricke (L : StripLevel T) {y : ℝ} (hy : 0 < y) :
    theta L.D L.q (1 / y) = -((y : ℂ) ^ 2) * theta L.coeff L.q y := by
  have h := L.fricke (1 / y) (one_div_pos.mpr hy)
  rw [one_div_one_div] at h
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have h2 : theta L.D L.q (1 / y) = -((y : ℂ) ^ 2) * theta L.coeff L.q y := by
    have : theta L.coeff L.q y = -(((1 / y : ℝ) : ℂ) ^ 2) * theta L.D L.q (1 / y) := h
    rw [this]
    push_cast
    field_simp
  exact h2

private lemma sqrt_div_cpow_eq {q : ℝ} (hq : 0 < q) (w : ℂ) :
    (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) ^ w = (((2 * π / Real.sqrt q : ℝ) : ℂ)) ^ (-w) := by
  have hρ : 0 < 2 * π / Real.sqrt q := Theta.ThetaAux.rate_pos hq
  have h1 : (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) = (((2 * π / Real.sqrt q : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, inv_div]
  rw [h1, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hρ.le]; exact Real.pi_pos.ne),
    Complex.cpow_neg]

/-- **Item 3.** On `Re s < −1/2` the completed function is the dual's Dirichlet series. -/
theorem _root_.P2MW.S_RH_CMStrip_completed_dual_eq_LSeries.solution (L : StripLevel T) {s : ℂ} (hs : s.re < -1 / 2) :
    completed L.coeff L.D L.q s =
      -((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ) ^ (2 - s)) * Complex.Gamma (2 - s) *
        LSeries L.D (2 - s)) := by
  have hs2 : 5 / 2 < (2 - s).re := by simp; linarith
  have hsplit := (Theta.ThetaAux.mellin_theta_split (S := L.D) (D := L.coeff) L.q_pos L.dual_bound
    L.norm_coeff_le (fun y hy => theta_dual_fricke L hy) (2 - s)).2
  have hE := Theta.ThetaAux.mellin_theta_eq L.dual_bound L.q_pos hs2
  rw [completed_swap, ← hsplit, hE, sqrt_div_cpow_eq L.q_pos]
  ring

end CMStrip

end

end RH
