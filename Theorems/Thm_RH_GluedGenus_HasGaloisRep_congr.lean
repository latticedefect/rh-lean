-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.HasGaloisRep.congr
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_HasGaloisRep_congr
import Definitions.Def_U64_GluedGenus
import Mathlib.Data.Nat.Prime.Defs

namespace RH.GluedGenus

section

/-- `HasGaloisRep` reads `a` only at primes. -/
@[blueprint "thm:rh-gluedgenus-hasgaloisrep-congr"]
theorem HasGaloisRep.congr {n : ℕ} {a b : ℕ → ℚ} (h : ∀ p, p.Prime → a p = b p)
    (ha : HasGaloisRep n a) : HasGaloisRep n b := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_HasGaloisRep_congr.solution

end

end RH.GluedGenus
