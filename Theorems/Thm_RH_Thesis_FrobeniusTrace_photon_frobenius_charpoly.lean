-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.photon_frobenius_charpoly
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FrobeniusTrace_photon_frobenius_charpoly
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial
variable {H N : ℕ}

/-- The photon companion `[[p+1, −p],[1, 0]]` has characteristic polynomial `(X − 1)(X − p)`: eigenvalues `1`
and `p`, the weights `0` and `2` — non-unitary after `/√p` by exactly `√p`, determinant `1`. -/
@[blueprint "thm:thesis-frobeniustrace-photon-frobenius-charpoly"]
theorem photon_frobenius_charpoly (p : ℕ) :
    (!![(p : ℤ) + 1, -(p : ℤ); 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).charpoly
      = (X - 1) * (X - C (p : ℤ)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_FrobeniusTrace_photon_frobenius_charpoly.solution

end RH.Thesis.FrobeniusTrace
