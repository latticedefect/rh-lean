-- GENERATED definitions from intake/raw/plans_2026-11-14/sections/SectionsLevel.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: SectionsLevel) :: RH.Sections.eulerDet, RH.Sections.primesLe
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsLevel.lean; laid out at the pin as module Plans.Nov14.SectionsLevel = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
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

namespace RH.Sections

noncomputable section

/-- The Mellin multiplier of the Grassmann determinant over the finite set `S`: `∏_{p ∈ S}(1 − p^{−s})`. -/
def eulerDet (S : Finset ℕ) (s : ℂ) : ℂ := ∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s))

end

end RH.Sections

namespace RH.Sections

noncomputable section

/-- The primes `≤ x`, as the level kernel indexes them. -/
def primesLe (x : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime

end

end RH.Sections
