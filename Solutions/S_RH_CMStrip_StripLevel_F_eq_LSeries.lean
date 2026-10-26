-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripLevel.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.F_eq_LSeries
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_F_eq_LSeries.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMWindow_Level_norm_coeff_le', 'RH_Theta_ThetaAux_mellin_theta_eq', 'RH_Theta_ThetaAux_mellin_theta_split', 'RH_Theta_ThetaAux_rate_pos'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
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
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from StripLevel.lean
namespace RH

noncomputable section
open scoped Classical BigOperators
open Complex Real

namespace CMStrip
open CMWindow

open Theta

namespace StripLevel

variable {T : StripTarget} (L : StripLevel T)

/-- The continued evolution is the level's Dirichlet series where that converges (by the Fricke
identity, splitting `∫_0^∞ θ_S t^{s−1}` at `1`). -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_F_eq_LSeries.solution {s : ℂ} (hs : 5 / 2 < s.re) : L.F s = L.c⁻¹ * LSeries L.coeff s := by
  have hs0 : 0 < s.re := by linarith
  have hsplit := (ThetaAux.mellin_theta_split L.q_pos L.norm_coeff_le L.dual_bound L.fricke s).2
  have hE1 := ThetaAux.mellin_theta_eq L.norm_coeff_le L.q_pos hs
  have hρ : 0 < 2 * π / Real.sqrt L.q := ThetaAux.rate_pos L.q_pos
  have hA : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s =
      (((2 * π / Real.sqrt L.q : ℝ) : ℂ)) ^ (-s) := by
    have h1 : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) = (((2 * π / Real.sqrt L.q : ℝ) : ℂ))⁻¹ := by
      rw [← Complex.ofReal_inv, inv_div]
    rw [h1, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hρ.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg]
  have hρc : (((2 * π / Real.sqrt L.q : ℝ) : ℂ)) ^ (-s) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [neg_eq_zero.mp h] at hs0)).mpr
      (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  unfold StripLevel.F
  rw [← hsplit, hE1, hA]
  have hc := L.c_ne
  field_simp

end StripLevel

end CMStrip

end

end RH
