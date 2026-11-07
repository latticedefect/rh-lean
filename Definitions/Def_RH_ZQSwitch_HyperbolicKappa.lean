-- GENERATED definitions from intake/raw/plans_2026-11-07/zq_switch/HyperbolicKappa.lean@9413496b (whole file; commit 9413496b, the hyperbolic Witt plane and its negative planes) :: RH.ZQSwitch.Witt.hypH, RH.ZQSwitch.Witt.plusHyp
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/HyperbolicKappa.lean; laid out at the pin as module Plans.Nov07.HyperbolicKappa = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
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

namespace RH.ZQSwitch.Witt

section
open Complex
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The Hermitian hyperbolic plane on `ℂ × ℂ`: `hypH h h' = conj h.1 * h'.2 + conj h.2 * h'.1`. -/
def hypH (h h' : ℂ × ℂ) : ℂ := starRingEnd ℂ h.1 * h'.2 + starRingEnd ℂ h.2 * h'.1

end

end RH.ZQSwitch.Witt

namespace RH.ZQSwitch.Witt

section
open Complex
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The hyperbolic plane orthogonally added to a form `fW` on `W`: the form on `(ℂ × ℂ) × W`. -/
def plusHyp (fW : W → W → ℂ) (x y : (ℂ × ℂ) × W) : ℂ := hypH x.1 y.1 + fW x.2 y.2

end

end RH.ZQSwitch.Witt
