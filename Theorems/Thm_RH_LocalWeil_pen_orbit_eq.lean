-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.LocalWeil.pen_orbit_eq as RH.LocalWeil.pen_orbit_eq (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_LocalWeil_pen_orbit_eq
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
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace LocalWeil
open BrandtTower WeilWindow BrandtProbe CMStrip

variable {p : ℕ} (B : BrandtTower p)

/-! ### 0. Small inner-product lemmas -/

/-! ### 1. Pole-paid positivity -/

/-! ### 2. The Fricke-odd sector and photon-free vectors -/

/-! ### 3. The Hecke relation at a prime `ℓ ∤ p` -/

/-! ### 3b. The pencil Gram of a Hecke orbit is a local Weil (Chebyshev) form -/

section Orbit
variable {ℓ : ℕ}

/-- **The pencil Gram of the `ℓ`-power Hecke orbit is an explicit local Weil (Chebyshev) form** in the row
coefficients. The identity is as stated in the work package; checked on paper:
`pen ℓ (T_j v) (T_k v) = ⟪v, [4ℓ T_j T_k − T_j T_ℓ² T_k] v⟫`, `T_ℓ² = T(ℓ²) + ℓ`, so the bracket is
`(3ℓ − T(ℓ²)) T_j T_k`, and `T_j T_k = Σ_{i ≤ min(j,k)} ℓ^i T(ℓ^{j+k−2i})` (`T_pow_mul_T_pow`). The constant `3ℓ` and
the index set `range (min j k + 1)` are correct. -/
@[blueprint "thm:localweil-pen-orbit-eq"]
theorem pen_orbit_eq (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (v : Fin B.H → ℂ) (j k : ℕ) :
    B.pen ℓ (B.T (ℓ ^ j) *ᵥ v) (B.T (ℓ ^ k) *ᵥ v) =
      ∑ i ∈ Finset.range (min j k + 1), (ℓ : ℂ) ^ i *
        (3 * ℓ * B.ip v (B.T (ℓ ^ (j + k - 2 * i)) *ᵥ v) -
          B.ip v (B.T (ℓ ^ 2) *ᵥ (B.T (ℓ ^ (j + k - 2 * i)) *ᵥ v))) := by p2m_exact_reverting @P2MW.S_RH_LocalWeil_pen_orbit_eq.solution

/-! ### 4. Positivity of the orbit Gram matrix -/

/-! ### 5. The named recipe: Fricke-parity Gram (a definition, not a theorem) -/

end Orbit

end LocalWeil

end

end RH
