-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Deg501.towerLevel_transition
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Deg501_towerLevel_transition
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_CascadeBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- For any Eichler-type Brandt certificate data with fibre masses ψ·m167, fibre-Hecke and Fricke compatibility of deg, the pullback along deg is an isometry preserving photon, Fricke and T₂ into the tower level. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — a transition from level 167 to 167*N follows from decidable fibre-mass, Hecke and Fricke facts. -/
@[blueprint "thm:rh-fillm8-deg501-towerlevel-transition"]
theorem towerLevel_transition {n : ℕ} [NeZero n] (c : BrandtCert n) (hg : c.GoodW) (deg : Fin n → Fin 15) (ψ : ℕ)
    (hψ : 0 < ψ)
    (hfib : ∀ j, ∑ k ∈ Finset.univ.filter (fun k => deg k = j), c.mass k = ψ * c167.mass j)
    (hH : ∀ k j, ∑ k' ∈ Finset.univ.filter (fun k' => deg k' = j), c.B k k' = c167.B (deg k) j)
    (hfr : ∀ k, deg (c.fr k) = c167.fr (deg k)) :
    let T := towerLevel c hg (ψ : ℝ) (by exact_mod_cast hψ)
    let e := pull deg m167 (fun k => (c.mass k : ℝ))
    (∀ a b, T.B (e a) (e b) = C167.B a b) ∧ e C167.H = T.H ∧
    (∀ v, e (C167.F v) = T.F (e v)) ∧ ∀ v, e (C167.T 2 v) = T.T 2 (e v) := by p2m_exact_reverting @P2MW.S_RH_FillM8_Deg501_towerLevel_transition.solution

end

end RH.FillM8.Deg501
