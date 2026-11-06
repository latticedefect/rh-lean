-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.coxE8_eigenvalue_iff
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_coxE8_eigenvalue_iff
import Definitions.Def_RH_Lattice_E8Arithmetic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- $\zeta^m$ is an eigenvalue of the E8 Coxeter element exactly when m is coprime to 30. -/
@[blueprint "thm:rh-connect-e8arithmetic-coxe8-eigenvalue-iff"]
theorem coxE8_eigenvalue_iff (m : ℕ) :
    (coxE8.charpoly.map (Int.castRingHom ℂ)).IsRoot (Complex.exp (2 * Real.pi * Complex.I / 30) ^ m) ↔ m.Coprime 30 := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_coxE8_eigenvalue_iff.solution

end

end RH.Connect.E8Arithmetic
