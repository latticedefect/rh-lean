-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.pair_identity
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_pair_identity
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex

/-- An explicit algebraic identity for the difference of two products of sums of squares. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — M13 Part 3 where it ends: RealRooted 0 ↔ RH, Λ_T ≤ 0 ⇒ RH -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-pair-identity"]
theorem pair_identity (ξ Y a y : ℝ) :
    (ξ ^ 2 + (Y + a - y) ^ 2) * (ξ ^ 2 + (Y + a + y) ^ 2)
      - (ξ ^ 2 + (Y - a - y) ^ 2) * (ξ ^ 2 + (Y - a + y) ^ 2)
      = 8 * a * Y * (ξ ^ 2 + Y ^ 2 + a ^ 2 - y ^ 2) := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_pair_identity.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
