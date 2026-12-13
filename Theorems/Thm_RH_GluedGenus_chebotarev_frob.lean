-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: FrobBridge) :: RH.GluedGenus.chebotarev_frob
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean; laid out at the pin as module Plans.Dec12.FrobBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_chebotarev_frob
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.Defs.Basic

namespace RH.GluedGenus

section
open NumberField

/-- **Chebotarev for our Frobenius elements.** Every nonempty open set `W` of `Gal(ℚ̄/ℚ)` contains, for any finite set `S`
of primes, a Frobenius element at some prime `p ∉ S`. On the proof path it is the density step of the descent hypothesis
`QuadraticDescent`: traces of continuous representations that agree at Frobenius elements agree on open sets. -/
@[blueprint "thm:rh-gluedgenus-chebotarev-frob"]
theorem chebotarev_frob {W : Set (Field.absoluteGaloisGroup ℚ)} (hW : IsOpen W) (hne : W.Nonempty) (S : Finset ℕ) :
    ∃ p ∉ S, p.Prime ∧ ∃ σ ∈ W, IsFrobeniusAt σ p := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_chebotarev_frob.solution

end

end RH.GluedGenus
