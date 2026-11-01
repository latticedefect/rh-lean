-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/RemainderProfile.lean@affcf1d (namespace RH.Thesis.Remainder) :: RH.Thesis.Remainder.atkinLehner_logRatio
-- (intake copy intake/raw/plans_2026-10-31/ricci/RemainderProfile.lean; laid out at the pin as module Plans.Oct31.RemainderProfile = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Remainder_atkinLehner_logRatio
import Definitions.Def_RH_Thesis_Remainder
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Cast.Defs

namespace RH.Thesis.Remainder

section
open Polynomial
variable {K : Type*} [Field K]

/-- **The Atkin–Lehner log-ratio.** `β·(Q'/Q − P'/P)(β) = (N₊ − N₋) + (rem₊ − rem₋)`. -/
@[blueprint "thm:thesis-remainder-atkinlehner-logratio"]
theorem atkinLehner_logRatio (sp sm : Multiset K) (β : K) (hp : ∀ a ∈ sp, β - a ≠ 0) (hm : ∀ a ∈ sm, β - a ≠ 0)
    (hQ : (profile sp).eval β ≠ 0) (hPm : (profile sm).eval β ≠ 0) :
    β * (derivative (profile sp)).eval β / (profile sp).eval β
      - β * (derivative (profile sm)).eval β / (profile sm).eval β
      = ((Multiset.card sp : K) - Multiset.card sm) + (rem sp β - rem sm β) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Remainder_atkinLehner_logRatio.solution

end

end RH.Thesis.Remainder
