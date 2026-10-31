-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelFull.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtTower.ip_mulVec_split_of_eigen as RH.BrandtTower.ip_mulVec_split_of_eigen (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_ip_mulVec_split_of_eigen
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- The exact split with an arbitrary real photon eigenvalue `c` in place of `σ₁(n)`. -/
@[blueprint "thm:brandttower-ip-mulvec-split-of-eigen"]
theorem ip_mulVec_split_of_eigen (hH : 0 < B.H) (n : ℕ) (c : ℝ)
    (hc : B.T n *ᵥ photon B.H = ((c : ℝ) : ℂ) • photon B.H) (v : Fin B.H → ℂ) :
    B.ip v (B.T n *ᵥ v) =
      ((c * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ) +
        B.ip (B.cusp v) (B.T n *ᵥ B.cusp v) := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_ip_mulVec_split_of_eigen.solution

end BrandtTower

end

end RH
