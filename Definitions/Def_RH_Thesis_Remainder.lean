-- GENERATED definitions from intake/raw/plans_2026-10-31/ricci/RemainderProfile.lean@affcf1d (namespace RH.Thesis.Remainder) :: RH.Thesis.Remainder.profile, RH.Thesis.Remainder.rem
-- (intake copy intake/raw/plans_2026-10-31/ricci/RemainderProfile.lean; laid out at the pin as module Plans.Oct31.RemainderProfile = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.MapFold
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

namespace RH.Thesis.Remainder

section
open Polynomial
variable {K : Type*} [Field K]

noncomputable def profile (s : Multiset K) : K[X] := (s.map fun a => X - C a).prod

end

end RH.Thesis.Remainder

namespace RH.Thesis.Remainder

section
open Polynomial
variable {K : Type*} [Field K]

/-- the remainder of a root multiset at `β`: `Σ λ/(β − λ)` -/
def rem (s : Multiset K) (β : K) : K := (s.map fun a => a / (β - a)).sum

end

end RH.Thesis.Remainder
