-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Deg501.map167_501T
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Deg501_map167_501T
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_CascadeBridge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- With `T = towerLevel c501 good501 4` and `e = pull deg501 m167 (fun k => (c501.mass k : ℝ))`, `T.B (e a) (e b) = C167.B a b`, `e C167.H = T.H`, `e` commutes with the Fricke maps, and with `T 2`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the same transition map in the tower normalisation, with form J/psi^2 and Laplacian Lap/psi. -/
@[blueprint "thm:rh-fillm8-deg501-map167-501t"]
theorem map167_501T :
    (∀ a b, (towerLevel c501 good501 ((4 : ℕ) : ℝ) (by norm_num)).B (pull deg501 m167 (fun k => (c501.mass k : ℝ)) a)
        (pull deg501 m167 (fun k => (c501.mass k : ℝ)) b) = C167.B a b) ∧
    pull deg501 m167 (fun k => (c501.mass k : ℝ)) C167.H = (towerLevel c501 good501 ((4 : ℕ) : ℝ) (by norm_num)).H ∧
    (∀ v, pull deg501 m167 (fun k => (c501.mass k : ℝ)) (C167.F v)
        = (towerLevel c501 good501 ((4 : ℕ) : ℝ) (by norm_num)).F (pull deg501 m167 (fun k => (c501.mass k : ℝ)) v)) ∧
    ∀ v, pull deg501 m167 (fun k => (c501.mass k : ℝ)) (C167.T 2 v)
        = (towerLevel c501 good501 ((4 : ℕ) : ℝ) (by norm_num)).T 2 (pull deg501 m167 (fun k => (c501.mass k : ℝ)) v) := by p2m_exact_reverting @P2MW.S_RH_FillM8_Deg501_map167_501T.solution

end

end RH.FillM8.Deg501
