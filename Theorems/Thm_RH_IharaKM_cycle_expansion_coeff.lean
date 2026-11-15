-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.cycle_expansion_coeff
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_cycle_expansion_coeff
import Definitions.Def_U63_IharaKM
import Definitions.Def_U63_WilsonCycles
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- The cycle expansion coefficient by coefficient: with `c_m` the coefficients of `ζ⁻¹ = det(1 − X W)` and `N_k` the
Wilson-loop sums, `(n + 1) c_{n+1} + Σ_{i + j = n} c_i N_{j+1} = 0`. -/
@[blueprint "thm:rh-iharakm-cycle-expansion-coeff"]
theorem cycle_expansion_coeff (n : ℕ) :
    (W G X).charpolyRev.coeff (n + 1) * ((n : 𝕜) + 1) +
      ∑ p ∈ antidiagonal n, (W G X).charpolyRev.coeff p.1 * loopSum G X p.2 = 0 := by p2m_exact_reverting @P2MW.S_RH_IharaKM_cycle_expansion_coeff.solution

end

end RH.IharaKM
