-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Deg501.formC_pull
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Deg501_formC_pull
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Under fibre-mass and fibre-Hecke hypotheses, the c-scaled form of pulled-back vectors equals ψ times the (cψ)-scaled form of the originals. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — under pullback the form J scales by psi squared and the Laplacian by psi, so pullback is an isometry up to these two scalings. -/
@[blueprint "thm:rh-fillm8-deg501-formc-pull"]
theorem formC_pull {a : κ → ι} {m1 : ι → ℝ} {m3 : κ → ℝ} {B1 : Matrix ι ι ℝ} {B3 : Matrix κ κ ℝ} (ψ : ℝ)
    (hm1 : ∀ j, m1 j ≠ 0) (hm3 : ∀ c, m3 c ≠ 0)
    (hfib : ∀ j, ∑ c ∈ Finset.univ.filter (fun c => a c = j), m3 c = ψ * m1 j)
    (hH : ∀ c j, ∑ c' ∈ Finset.univ.filter (fun c' => a c' = j), B3 c c' = B1 (a c) j) (c μ : ℝ) (x y : ι → ℝ) :
    formC c μ m3 B3 (pull a m1 m3 x) (pull a m1 m3 y) = ψ * formC (c * ψ) μ m1 B1 x y := by p2m_exact_reverting @P2MW.S_RH_FillM8_Deg501_formC_pull.solution

end

end RH.FillM8.Deg501
