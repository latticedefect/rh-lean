-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtTower.ip_photon_photon as RH.BrandtTower.ip_photon_photon (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_ip_photon_photon
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

/-! ### Self-adjointness and the photon -/

@[blueprint "thm:brandttower-ip-photon-photon"]
lemma ip_photon_photon : B.ip (photon B.H) (photon B.H) = (B.mass : ℂ) := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_ip_photon_photon.solution

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

end BrandtTower

end

end RH
