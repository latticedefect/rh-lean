-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frob2_167
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FrobeniusTrace_frob2_167
import Definitions.Def_RH_Thesis_Brandt167
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial
variable {H N : ℕ}
open RH.Thesis.BrandtData RH.Thesis.HeckeComposition

/-- `Tr(F_2²) = T_4 − 2 = T_2² − 4` at 167: the closed form and the recursion agree on the literals. -/
@[blueprint "thm:thesis-frobeniustrace-frob2-167"]
theorem frob2_167 :
    B4 - (2 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) = B167 * B167 - (4 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by p2m_exact_reverting @P2MW.S_RH_Thesis_FrobeniusTrace_frob2_167.solution

end RH.Thesis.FrobeniusTrace
