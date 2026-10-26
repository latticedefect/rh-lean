-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Theta.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Theta.ThetaAux.mellin_theta_split as RH.Theta.ThetaAux.mellin_theta_split (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Theta_ThetaAux_mellin_theta_split
import Definitions.Def_RH_Theta
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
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

@[blueprint "thm:theta-thetaaux-mellin-theta-split"]
lemma mellin_theta_split {S D : ℕ → ℂ} {q : ℝ} (hq : 0 < q)
    (hS : ∀ n : ℕ, ‖S n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hfr : ∀ y : ℝ, 0 < y → theta S q (1 / y) = -((y : ℂ) ^ 2) * theta D q y) (s : ℂ) :
    MellinConvergent (theta S q) s ∧ mellin (theta S q) s = completed S D q s := by p2m_exact_reverting @P2MW.S_RH_Theta_ThetaAux_mellin_theta_split.solution

end ThetaAux

end Theta

end

end RH
