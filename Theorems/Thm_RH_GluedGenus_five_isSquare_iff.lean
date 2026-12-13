-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Chirality.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Chirality) :: RH.GluedGenus.five_isSquare_iff
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Chirality.lean; laid out at the pin as module Plans.Dec12.Chirality = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_five_isSquare_iff
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic

namespace RH.GluedGenus

section
open Real

/-- **Quadratic reciprocity at 5.** For a prime `p ∉ {2, 5}`, `5` is a square mod `p` iff `p ≡ ±1 (mod 5)`. On the proof
path it decides which chirality Frobenius picks at `p`. -/
@[blueprint "thm:rh-gluedgenus-five-issquare-iff"]
theorem five_isSquare_iff (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    IsSquare (5 : ZMod p) ↔ p % 5 = 1 ∨ p % 5 = 4 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_five_isSquare_iff.solution

end

end RH.GluedGenus
