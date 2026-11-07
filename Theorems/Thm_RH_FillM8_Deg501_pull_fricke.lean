-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Deg501.pull_fricke
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Deg501_pull_fricke
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- If the fibre map intertwines the involutions and masses are invariant, the pullback commutes with the involutions. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the Fricke involution commutes with pullback. -/
@[blueprint "thm:rh-fillm8-deg501-pull-fricke"]
theorem pull_fricke {ι κ : Type} {a : κ → ι} {m1 : ι → ℝ} {m3 : κ → ℝ} {f1 : ι → ι} {f3 : κ → κ}
    (hfr : ∀ c, a (f3 c) = f1 (a c)) (hm3 : ∀ c, m3 (f3 c) = m3 c) (hm1 : ∀ j, m1 (f1 j) = m1 j) (x : ι → ℝ) :
    pull a m1 m3 (fun j => x (f1 j)) = fun c => pull a m1 m3 x (f3 c) := by p2m_exact_reverting @P2MW.S_RH_FillM8_Deg501_pull_fricke.solution

end

end RH.FillM8.Deg501
