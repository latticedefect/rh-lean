-- GENERATED statement from intake/raw/plans_2026-11-10/wire_rungs/WireRungs.lean@d5336cf4 (whole file; commit d5336cf4, plans 2026-11-10/wire rungs: WireRungs) :: RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap
-- (intake copy intake/raw/plans_2026-11-10/wire_rungs/WireRungs.lean; laid out at the pin as module Plans.Nov10.WireRungs = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimit_Wire_rh_of_brandtSystem_windowMap
import Definitions.Def_U63_TowerLimit
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed

namespace RH.TowerLimit.Wire

section
open RH.Thesis RH.TowerLimit

/-- For a directed system `S` of Brandt levels of one prime level `p` (nonempty, directed index type with decidable
equality), Mathlib's `RiemannHypothesis` follows from linear maps `U x` from functions `ℝ → ℝ` to the limit `S.Lim` such
that, for every `x > 1` and every window `g` of level `x` with `poleMoment g = 0`, `S.limForm (U x g) S.photonLim = 0` and
`weilForm x g = -S.limForm (U x g) (U x g)`. Proof path: rh_of_hodgeRealisation (RH from a Hodge realisation: a
symmetric form, a class of positive square with the Hodge hypothesis, and a linear window map realising the Weil form as
minus the form, orthogonal to the class) — the limit of the Brandt levels supplies the form, the photon and the Hodge
hypothesis, leaving the window map into the limit as this door's input. -/
@[blueprint "thm:rh-towerlimit-wire-rh-of-brandtsystem-windowmap"]
theorem rh_of_brandtSystem_windowMap {p : ℕ} {ι : Type} [Preorder ι] [DecidableEq ι] [IsDirectedOrder ι]
    [Nonempty ι] (S : BrandtSystem p ι) (U : ℝ → (ℝ → ℝ) →ₗ[ℝ] S.Lim)
    (horth : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      S.limForm (U x g) S.photonLim = 0)
    (hweil : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      weilForm x g = -(S.limForm (U x g) (U x g))) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_TowerLimit_Wire_rh_of_brandtSystem_windowMap.solution

end

end RH.TowerLimit.Wire
