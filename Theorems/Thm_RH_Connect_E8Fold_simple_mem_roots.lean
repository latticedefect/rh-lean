-- GENERATED statement from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.simple_mem_roots
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Fold_simple_mem_roots
import Definitions.Def_RH_Lattice_E8Fold
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Fold

section
open Matrix

/-- Each standard basis vector is a root. -/
@[blueprint "thm:rh-connect-e8fold-simple-mem-roots"]
theorem simple_mem_roots : ∀ i : Fin 8, (fun j => if j = i then (1 : ℤ) else 0) ∈ roots := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Fold_simple_mem_roots.solution

end

end RH.Connect.E8Fold
