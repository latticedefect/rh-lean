-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/RemainderProfile.lean@affcf1d (namespace RH.Thesis.Remainder) :: RH.Thesis.Remainder.rem_add
-- (intake copy intake/raw/plans_2026-10-31/ricci/RemainderProfile.lean; laid out at the pin as module Plans.Oct31.RemainderProfile = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Remainder_rem_add
import Definitions.Def_RH_Thesis_Remainder
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Defs

namespace RH.Thesis.Remainder

section
open Polynomial
variable {K : Type*} [Field K]

/-- Additivity over factors (the sector split). -/
@[blueprint "thm:thesis-remainder-rem-add"]
theorem rem_add (s t : Multiset K) (β : K) : rem (s + t) β = rem s β + rem t β := by p2m_exact_reverting @P2MW.S_RH_Thesis_Remainder_rem_add.solution

end

end RH.Thesis.Remainder
