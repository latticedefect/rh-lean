-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Theta.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Theta.ThetaAux.mellin_theta_eq as RH.Theta.ThetaAux.mellin_theta_eq (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Theta_ThetaAux_mellin_theta_eq
import Definitions.Def_RH_Theta
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Theta

/-! ### Auxiliary analysis of the theta functions and the split Mellin integral -/

namespace ThetaAux

open Set

/-- **The Mellin transform of the theta function is the Dirichlet series.** -/
@[blueprint "thm:theta-thetaaux-mellin-theta-eq"]
lemma mellin_theta_eq {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) {s : ℂ} (hs : 5 / 2 < s.re) :
    mellin (theta a q) s =
      Complex.Gamma s * (((2 * π / Real.sqrt q : ℝ) : ℂ)) ^ (-s) * LSeries a s := by p2m_exact_reverting @P2MW.S_RH_Theta_ThetaAux_mellin_theta_eq.solution

end ThetaAux

end Theta

end

end RH
