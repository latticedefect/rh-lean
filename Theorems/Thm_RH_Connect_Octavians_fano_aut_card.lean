-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.fano_aut_card
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_Octavians_fano_aut_card
import Definitions.Def_RH_Lattice_Octavians
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs

namespace RH.Connect.Octavians

section
open Matrix

/-- The number of permutations of `Fin 7` that preserve `lineSets` is 168. -/
@[blueprint "thm:rh-connect-octavians-fano-aut-card"]
theorem fano_aut_card :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 7) => ∀ l ∈ lineSets, l.map σ.toEmbedding ∈ lineSets)).card = 168 := by p2m_exact_reverting @P2MW.S_RH_Connect_Octavians_fano_aut_card.solution

end

end RH.Connect.Octavians
