-- GENERATED statement from intake/raw/plans_2026-11-01/connect_flt/Cert41.lean@ccc75e8 (whole file; namespace RH.Thesis.Cert41) :: RH.Thesis.Cert41.brandt_ramanujan
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Cert41.lean; laid out at the pin as module Plans.Nov01.Cert41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Cert41_brandt_ramanujan
import Definitions.Def_RH_Thesis_Cert41
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.Cert41

section
open Matrix

/-- **Ramanujan at 41, p = 2.** A real eigenvector of `B₂(41)` that is mass-orthogonal to the photon has `λ² ≤ 8`. -/
@[blueprint "thm:thesis-cert41-brandt-ramanujan"]
theorem brandt_ramanujan (v : Fin 4 → ℝ) (lam : ℝ)
    (hv : brandt.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (mass i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) : lam ^ 2 ≤ 8 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Cert41_brandt_ramanujan.solution

end

end RH.Thesis.Cert41
