-- GENERATED definitions from intake/raw/plans_2026-10-31/hub/Hub.lean@dbc2b90 (namespace RH.Hub) :: RH.Hub.Leaf, RH.Hub.SelfAdjointFace
-- (intake copy intake/raw/plans_2026-10-31/hub/Hub.lean; laid out at the pin as module Plans.Oct31.Hub = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Hub

/-- the leaf -/
def Leaf : Prop := ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0

/-- the operator face (`hsa` of the self-adjoint door) -/
def SelfAdjointFace : Prop := ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0

end RH.Hub
