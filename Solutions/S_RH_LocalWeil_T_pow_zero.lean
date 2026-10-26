-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015 :: BrandtBridge.Bridge.LocalWeil.T_pow_zero
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_LocalWeil_T_pow_zero.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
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
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from LocalWeil.lean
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

section Hecke
variable {ℓ : ℕ}

lemma _root_.P2MW.S_RH_LocalWeil_T_pow_zero.solution : B.T (ℓ ^ 0) = 1 := by simp [B.T_one]

end Hecke

/-! ### 3b. The pencil Gram of a Hecke orbit is a local Weil (Chebyshev) form -/

section Orbit
variable {ℓ : ℕ}

/-! ### 4. Positivity of the orbit Gram matrix -/

/-! ### 5. The named recipe: Fricke-parity Gram (a definition, not a theorem) -/

end Orbit

end LocalWeil

end

end RH
