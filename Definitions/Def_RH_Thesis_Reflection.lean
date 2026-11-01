-- GENERATED definitions from intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/Reflection.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.Reflection.reflect
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Reflection.lean; laid out at the pin as module Plans.Nov01.Reflection = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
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

namespace RH.Thesis.Reflection

section
open Complex
open scoped ComplexConjugate

/-- The reflection of `ℂ` in the critical line `Re s = ½`. -/
def reflect (s : ℂ) : ℂ := 1 - conj s

end

end RH.Thesis.Reflection
