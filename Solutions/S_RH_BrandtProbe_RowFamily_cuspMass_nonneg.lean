-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 406163015 :: BrandtBridge.Bridge.BrandtProbe.RowFamily.cuspMass_nonneg
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtProbe_RowFamily_cuspMass_nonneg.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_self_re_nonneg'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_BrandtProbe_ShortSum
import Definitions.Def_RH_BrandtProbe_RowSieve
import Definitions.Def_RH_BrandtProbe_ProbeClauses
import Theorems.Thm_RH_BrandtTower_ip_self_re_nonneg
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from BrandtProbe.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace BrandtProbe
open BrandtTower

variable {p : ℕ}

variable {B : BrandtTower p} {T : Target} (F : RowFamily B T)

lemma _root_.P2MW.S_RH_BrandtProbe_RowFamily_cuspMass_nonneg.solution (r : F.R) : 0 ≤ F.cuspMass r := B.ip_self_re_nonneg _

/-! ### Named inputs -/

/-! ### Work package O1 (O1.3, O1.4) -/

/-! ### Work package O4 (O4.1, O4.2) -/

end BrandtProbe

end

end RH
