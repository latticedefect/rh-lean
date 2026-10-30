-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frobTrace_photon
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean; laid out at the pin as module RHClose.FrobeniusTrace = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FrobeniusTrace_frobTrace_photon
import Definitions.Def_RH_Thesis_Frobenius
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator
variable {H N : ℕ}

/-- **The photon's Frobenius traces**: `Tr(F_p^k) 𝟙 = (1 + p^k) 𝟙` — the photon Frobenius is `diag(1, p)`. -/
@[blueprint "thm:thesis-frobeniustrace-frobtrace-photon"]
theorem frobTrace_photon (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) (k : ℕ) :
    frobTrace S p k *ᵥ photon H = ((1 : ℤ) + (p : ℤ) ^ k) • photon H := by p2m_exact_reverting @P2MW.S_RH_Thesis_FrobeniusTrace_frobTrace_photon.solution

end RH.Thesis.FrobeniusTrace
