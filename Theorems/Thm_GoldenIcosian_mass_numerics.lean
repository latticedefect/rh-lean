-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean@1fa2b209 (whole file; commit 1fa2b209, primes in Q(sqrt5) and chi5 arithmetic) :: GoldenIcosian.mass_numerics
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean; laid out at the pin as module Plans.Oct31.GoldenSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_mass_numerics

namespace GoldenIcosian

section

/-- In `ℚ`, `(1/2) * (1/12) * ((4/5)/2) = 1 / ((120 : ℚ)/2)`. -/
@[blueprint "thm:goldenicosian-mass-numerics"]
theorem mass_numerics : (1 / 2 : ℚ) * (1 / 12) * ((4 / 5) / 2) = 1 / ((120 : ℚ) / 2) := by p2m_exact_reverting @P2MW.S_GoldenIcosian_mass_numerics.solution

end

end GoldenIcosian
