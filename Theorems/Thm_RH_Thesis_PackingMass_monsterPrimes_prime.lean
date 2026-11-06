-- GENERATED statement from intake/raw/plans_2026-11-01/packing/MassFormula.lean@3fa75e06 (whole file; commit 3fa75e06, Eichler mass formula at 41/83/167) :: RH.Thesis.PackingMass.monsterPrimes_prime
-- (intake copy intake/raw/plans_2026-11-01/packing/MassFormula.lean; laid out at the pin as module Plans.Nov01.MassFormula = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMass_monsterPrimes_prime
import Definitions.Def_RH_Lattice_MassFormula
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.PackingMass

section
open Matrix

/-- Every element of `monsterPrimes` is prime. -/
@[blueprint "thm:thesis-packingmass-monsterprimes-prime"]
theorem monsterPrimes_prime : ∀ p ∈ monsterPrimes, p.Prime := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMass_monsterPrimes_prime.solution

end

end RH.Thesis.PackingMass
