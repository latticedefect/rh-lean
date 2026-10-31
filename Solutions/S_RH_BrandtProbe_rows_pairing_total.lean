-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 406163015 :: BrandtBridge.Bridge.BrandtProbe.rows_pairing_total
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtProbe_rows_pairing_total.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_mulVec_split'].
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
import Theorems.Thm_RH_BrandtTower_ip_mulVec_split
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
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

/-! ### Named inputs -/

/-! ### Work package O1 (O1.3, O1.4) -/

/-- **O1.4** Summed over the rows, the photon enters only through the principal row. -/
theorem _root_.P2MW.S_RH_BrandtProbe_rows_pairing_total.solution (F : RowFamily B T) (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) :
    ∑ r, B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r) =
      ((sigma n * ‖B.ip (photon B.H) (F.rowVec F.principal)‖ ^ 2 / B.mass : ℝ) : ℂ) +
        ∑ r, B.ip (F.cuspRow r) (B.T n *ᵥ F.cuspRow r) := by
  have h1 : ∀ r, B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r) =
      ((sigma n * ‖B.ip (photon B.H) (F.rowVec r)‖ ^ 2 / B.mass : ℝ) : ℂ) +
        B.ip (F.cuspRow r) (B.T n *ᵥ F.cuspRow r) := fun r => B.ip_mulVec_split hH n hn (F.rowVec r)
  rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single F.principal]
  · intro r _ hr
    rw [F.photon_free r hr]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Work package O4 (O4.1, O4.2) -/

end BrandtProbe

end

end RH
