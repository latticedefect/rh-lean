-- GENERATED definitions from intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean@85a4e3cf (whole file; commit 85a4e3cf, plans 2026-11-11/brandt sites: BrandtSites) :: RH.BrandtSites.certJ
-- (intake copy intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean; laid out at the pin as module Plans.Nov11.BrandtSites = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Defs.Filter

namespace RH.BrandtSites

noncomputable section
open Complex Filter Topology Metric Set Matrix RH.FillM8

/-- The Brandt ferromagnet of a level: `J i j = (B i j + B j i)/6`. -/
def certJ {n : ℕ} (c : BrandtCert n) (i j : Fin n) : ℝ := ((c.B i j + c.B j i : ℤ) : ℝ) / 6

end

end RH.BrandtSites
