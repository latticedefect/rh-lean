-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Spectral.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtTower.eigen_all as RH.BrandtTower.eigen_all (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_eigen_all
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- A joint eigenvector of the `T ℓ` at the primes `ℓ` prime to the level is an eigenvector of every `T n`,
`n ≥ 1` prime to the level (`T_mul` and the recursion `T_rec`). -/
@[blueprint "thm:brandt-eigen-all"]
lemma eigen_all (x : EuclideanSpace ℂ (Fin B.H))
    (hx : ∀ ℓ, ℓ.Prime → Nat.Coprime ℓ p → ∃ c : ℂ, B.Op ℓ x = c • x) :
    ∀ n, 0 < n → Nat.Coprime n p → ∃ c : ℂ, B.Op n x = c • x := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_eigen_all.solution

end BrandtTower

end

end RH
