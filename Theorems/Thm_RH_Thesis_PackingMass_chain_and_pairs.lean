-- GENERATED statement from intake/raw/plans_2026-11-01/packing/MassFormula.lean@3fa75e06 (whole file; commit 3fa75e06, Eichler mass formula at 41/83/167) :: RH.Thesis.PackingMass.chain_and_pairs
-- (intake copy intake/raw/plans_2026-11-01/packing/MassFormula.lean; laid out at the pin as module Plans.Nov01.MassFormula = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMass_chain_and_pairs
import Definitions.Def_RH_Lattice_MassFormula
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.PackingMass

section
open Matrix

/-- 41, 83 and 167 are primes with 83 = 2·41+1 and 167 = 2·83+1, and the Frobenius swaps 0, 1 and 2 pairs at levels 41, 83, 167. -/
@[blueprint "thm:thesis-packingmass-chain-and-pairs"]
theorem chain_and_pairs :
    Nat.Prime 41 ∧ Nat.Prime 83 ∧ Nat.Prime 167 ∧ 83 = 2 * 41 + 1 ∧ 167 = 2 * 83 + 1 ∧
      swappedPairs frob41 = 0 ∧ swappedPairs frob83 = 1 ∧
      swappedPairs RH.Thesis.Ramanujan167.frob167 = 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMass_chain_and_pairs.solution

end

end RH.Thesis.PackingMass
