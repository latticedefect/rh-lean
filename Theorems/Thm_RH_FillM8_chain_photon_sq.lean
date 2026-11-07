-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.chain_photon_sq
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_chain_photon_sq
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_CascadeBridge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge RH.EsTower

/-- `N23`, `N67`, `N107` and `N167`, the normalised levels of `c23`, `c67`, `c107`, `c167`, each satisfy `B H H = 83 ^ 2`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the chain of levels 23, 67, 107, 167 has a single photon self-pairing 83^2, equal to that at level 167. -/
@[blueprint "thm:rh-fillm8-chain-photon-sq"]
theorem chain_photon_sq :
    N23.B N23.H N23.H = 83 ^ 2 ∧ N67.B N67.H N67.H = 83 ^ 2 ∧
    N107.B N107.H N107.H = 83 ^ 2 ∧ N167.B N167.H N167.H = 83 ^ 2 := by p2m_exact_reverting @P2MW.S_RH_FillM8_chain_photon_sq.solution

end

end RH.FillM8
