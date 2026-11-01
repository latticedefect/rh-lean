-- GENERATED statement from intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean@ccc75e8 (whole file; imports the sealed unit-23 vendored module Vendor.Nov01.Ramanujan167 as it is) :: RicciBrandt167.brandt167_annihilated
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.Ricci167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_RicciBrandt167_brandt167_annihilated
import Definitions.Def_RH_Thesis_RicciBrandt167
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167

set_option maxRecDepth 100000 in
/-- **The characteristic factorization, as a matrix identity checked by the kernel:**
`(B - 3)(B² + B - 1) Q₁₂(B) = 0` over `ℤ`. This is the statement `ConcreteRamanujan167` assumes of `B₂(167)`
(`charpoly = (T - 3)(T² + T - 1) Q₁₂(T)`), here as an annihilation, which is all the Ramanujan argument needs. -/
@[blueprint "thm:thesis-riccibrandt167-brandt167-annihilated"]
theorem brandt167_annihilated :
    (brandt167 - (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ)) * (brandt167 ^ 2 + brandt167 - 1) *
      Q12Mat brandt167 = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_RicciBrandt167_brandt167_annihilated.solution

end

end RH.Thesis.RicciBrandt167
