-- GENERATED statement from intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean@ccc75e8 (whole file; imports the sealed unit-23 vendored module Vendor.Nov01.Ramanujan167 as it is) :: RicciBrandt167.concrete_ramanujan_eigen
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.Ricci167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_RicciBrandt167_concrete_ramanujan_eigen
import Definitions.Def_RH_Thesis_RicciBrandt167
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167

/-- **Concrete Ramanujan, for the eigenvectors of the sealed matrix.** Every real eigenvector `v ≠ 0` of
`brandt167` whose eigenvalue is not the Eisenstein `3` has `|λ| ≤ 2√2`: the root `λ` of `(T-3)(T²+T-1)Q₁₂` that is
not `3` lies in the Ramanujan interval (`ConcreteRamanujan167.ramanujan_bound_167`). -/
@[blueprint "thm:thesis-riccibrandt167-concrete-ramanujan-eigen"]
theorem concrete_ramanujan_eigen (v : Fin 15 → ℝ) (l : ℝ) (hv : Bℝ *ᵥ v = l • v) (hne : v ≠ 0) (hl : l ≠ 3) :
    |l| ≤ 2 * Real.sqrt 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_RicciBrandt167_concrete_ramanujan_eigen.solution

end

end RH.Thesis.RicciBrandt167
