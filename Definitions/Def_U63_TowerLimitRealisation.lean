-- GENERATED definitions from intake/raw/plans_2026-11-12/tower_limit/TowerLimitRealisation.lean@44ab38ed (whole file; commit 44ab38ed, plans 2026-11-12/tower limit: TowerLimitRealisation) :: RH.TowerLimitRealisation.LimitWindowRealisation, RH.TowerLimitRealisation.LimitWindowRealisation.noConfusion, RH.TowerLimitRealisation.LimitWindowRealisation.rec, RH.TowerLimitRealisation.LimitWindowRealisation.casesOn, RH.TowerLimitRealisation.LimitWindowRealisation.mk, RH.TowerLimitRealisation.LimitWindowRealisation.mk.noConfusion, RH.TowerLimitRealisation.limitWindowRealisation_statement
-- (intake copy intake/raw/plans_2026-11-12/tower_limit/TowerLimitRealisation.lean; laid out at the pin as module Plans.Nov12.TowerLimitRealisation = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U63_TowerLimit
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_HodgeRealisation
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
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
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed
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

namespace RH.TowerLimitRealisation

section
open RH.Thesis RH.TowerLimit

/-- A prime level `p`, a nonempty directed index type `I` with decidable equality, a directed system `S` of Brandt
levels of level `p` indexed by `I`, and for each `x` a linear map `U x` from functions `ℝ → ℝ` to the direct limit
`S.Lim`, such that for every `x > 1` and every window `g` of level `x` with `poleMoment g = 0`:
`S.limForm (U x g) S.photonLim = 0` and `weilForm x g = -S.limForm (U x g) (U x g)`.
Proof path: the tower-limit route; its open input, the realisation of the natural Hodge route with the finite Brandt
level of each scale replaced by the limit of the levels and only the fields of a Hodge realisation kept. -/
structure LimitWindowRealisation where
  p : ℕ
  I : Type
  [pre : Preorder I]
  [dec : DecidableEq I]
  [dir : IsDirectedOrder I]
  [nonempty : Nonempty I]
  S : BrandtSystem p I
  U : ℝ → (ℝ → ℝ) →ₗ[ℝ] S.Lim
  orth : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    S.limForm (U x g) S.photonLim = 0
  weil_eq : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = -(S.limForm (U x g) (U x g))

attribute [instance] LimitWindowRealisation.pre LimitWindowRealisation.dec LimitWindowRealisation.dir

end

end RH.TowerLimitRealisation

namespace RH.TowerLimitRealisation

section
open RH.Thesis RH.TowerLimit

/-- A `LimitWindowRealisation` exists.
Proof path: the tower-limit route; its open input. -/
def limitWindowRealisation_statement : Prop := Nonempty LimitWindowRealisation

end

end RH.TowerLimitRealisation
