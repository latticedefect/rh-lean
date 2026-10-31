-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Spectral.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtTower.exists_cusp_spectral_data as RH.BrandtTower.exists_cusp_spectral_data (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_exists_cusp_spectral_data
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Divisors

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- **O2.1** The joint spectral data of the cusp space, for one cusp vector `P`. -/
@[blueprint "thm:brandttower-exists-cusp-spectral-data"]
theorem exists_cusp_spectral_data (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (lam : Fin m → ℕ → ℝ),
      (∀ f, 0 ≤ w f) ∧
      (∑ f, w f = (B.ip P P).re) ∧
      (∀ f, lam f 1 = 1) ∧
      (∀ f n, 0 < n → Nat.Coprime n p → |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n) ∧
      (∀ n, 0 < n → Nat.Coprime n p → B.ip P (B.T n *ᵥ P) = ((∑ f, w f * lam f n : ℝ) : ℂ)) := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_exists_cusp_spectral_data.solution

end BrandtTower

end

end RH
