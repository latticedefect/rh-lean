-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Spectral.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtTower.exists_level as RH.BrandtTower.exists_level (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_exists_level
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- **O2.2** A `CMWindow.Level` whose coefficients are the pairings of `P`, when the cusp mass is `6`. The eigenvalues at
indices not coprime to `p` (and at `0`) may be set to anything satisfying `Level.deligne`, e.g. `0`. -/
@[blueprint "thm:brandttower-exists-level"]
theorem exists_level (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0)
    (hmass : (B.ip P P).re = 6) :
    ∃ L : CMWindow.Level, ∀ n, 0 < n → Nat.Coprime n p → L.coeff n = B.ip P (B.T n *ᵥ P) := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_exists_level.solution

end BrandtTower

end

end RH
