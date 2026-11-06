-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and real-zero approximant doors) :: RH.ConnectLeeYang.xiLine, RH.ConnectLeeYang.toT, RH.ConnectLeeYang.siteProd
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean; laid out at the pin as module Plans.Nov01.Ruelle.RealZeroDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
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

namespace RH.ConnectLeeYang

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- Pólya's `Ξ(t) = ξ(1/2 + i t)`. -/
noncomputable def xiLine (t : ℂ) : ℂ := xi (1 / 2 + t * I)

end

end RH.ConnectLeeYang

namespace RH.ConnectLeeYang

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- `s ↦ -i (s - 1/2)`, the inverse of `t ↦ 1/2 + i t`. -/
noncomputable def toT (s : ℂ) : ℂ := -I * (s - 1 / 2)

end

end RH.ConnectLeeYang

namespace RH.ConnectLeeYang

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- the uncoupled spin chain restricted to the diagonal fugacity: `∏ (1 - c i z + z²)`. -/
noncomputable def siteProd {ι : Type*} (F : Finset ι) (c : ι → ℝ) (z : ℂ) : ℂ :=
  ∏ i ∈ F, (1 - (c i : ℂ) * z + z ^ 2)

end

end RH.ConnectLeeYang
