-- GENERATED definitions from intake/raw/plans_2026-11-01/ricci_brandt/SpectralSlice.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md) :: RiemannHypothesis.SpectralBridge.Vec
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/SpectralSlice.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.SpectralSlice = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Basic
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

namespace RH.Thesis.SpectralBridge

section
open scoped InnerProductSpace Pointwise

/-- The ambient rank-`n` real inner product space: `ℝ^n` realized as `EuclideanSpace`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

end

end RH.Thesis.SpectralBridge
