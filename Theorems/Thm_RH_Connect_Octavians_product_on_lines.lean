-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.product_on_lines
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_Octavians_product_on_lines
import Definitions.Def_RH_Lattice_Octavians
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.Octavians

section
open Matrix

/-- The product of two distinct imaginary octonion units is plus or minus the unit at the third point of their Fano line. -/
@[blueprint "thm:rh-connect-octavians-product-on-lines"]
theorem product_on_lines : ∀ i j : Fin 7, i ≠ j → ∀ k : Fin 7, thirdPoint i j = some k →
    (Oct.mul (eI i) (eI j) = eI k ∨ Oct.mul (eI i) (eI j) = (eI k).neg) := by p2m_exact_reverting @P2MW.S_RH_Connect_Octavians_product_on_lines.solution

end

end RH.Connect.Octavians
