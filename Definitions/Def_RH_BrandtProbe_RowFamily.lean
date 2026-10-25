-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_BrandtProbe_RowFamily: RowFamily, cuspRow, cuspMass, coeff.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace BrandtProbe
open BrandtTower

variable {p : ℕ}

/-- **The row family at a Brandt level**: class-group twists of the CM vector, one row per character; each row has
its own target (`rowChar r`), and the principal row's target is `T`. -/
structure RowFamily (B : BrandtTower p) (T : Target) where
  R : Type
  [fin : Fintype R]
  rowChar : R → Target
  rowVec : R → Fin B.H → ℂ
  principal : R
  principal_target : rowChar principal = T
  c : ℂ
  c_ne : c ≠ 0
  N : ℕ
  /-- Deuring's window, row by row (input; measured exactly). -/
  window : ∀ r n, n < N →
    B.ip (rowVec r) (B.T n *ᵥ rowVec r) = c * (rowChar r).a n
  /-- Orthogonality of the rows (input; exact). -/
  orth : ∀ r r', r ≠ r' → B.ip (rowVec r) (rowVec r') = 0
  /-- A nonprincipal row sees no photon (input; Gross, measured 2026-10-18). -/
  photon_free : ∀ r, r ≠ principal → B.ip (photon B.H) (rowVec r) = 0

attribute [instance] RowFamily.fin

variable {B : BrandtTower p} {T : Target} (F : RowFamily B T)

/-- The cusp part of a row. -/
def RowFamily.cuspRow (r : F.R) : Fin B.H → ℂ := B.cusp (F.rowVec r)

/-- The cusp mass of a row, `⟪P_r^c, P_r^c⟫`, a nonnegative real. -/
def RowFamily.cuspMass (r : F.R) : ℝ := (B.ip (F.cuspRow r) (F.cuspRow r)).re

/-! ### Named inputs -/

/-! ### Work package O1 (O1.3, O1.4) -/

/-! ### Work package O4 (O4.1, O4.2) -/

/-- The row's coefficient sequence. -/
def RowFamily.coeff (F : RowFamily B T) (r : F.R) (n : ℕ) : ℂ := B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)

end BrandtProbe

end

end RH
