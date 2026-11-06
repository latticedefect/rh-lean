-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.pencil263
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_pencil263
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- `HodgeHyp (pencilForm LD263.m (2 * Real.sqrt 2) (LD263.B 2)) (fun _ => 1)`: the pencil form of `LD263`, built from the integer data `c263`, satisfies the Hodge index property with the constant photon `1`, from the kernel-checked certificates `good263`, `r263`, `ram263`. Proof path: ramanujan chain — pencil HodgeHyp at q=263 -/
@[blueprint "thm:rh-fillm8-pencil263"]
theorem pencil263 : HodgeHyp (pencilForm LD263.m (2 * Real.sqrt 2) (LD263.B 2)) (fun _ => 1) := by p2m_exact_reverting @P2MW.S_RH_FillM8_pencil263.solution

end

end RH.FillM8
