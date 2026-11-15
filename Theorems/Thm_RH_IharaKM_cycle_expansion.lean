-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.cycle_expansion
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_cycle_expansion
import Definitions.Def_U63_IharaKM
import Definitions.Def_U63_WilsonCycles
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- **The cycle expansion** (Matsuura–Ohta (2.10)), in its logarithmic-derivative form: with `P = det(1 − X W) = ζ⁻¹`
and `N_k` the sum of the Wilson loops over the closed reduced paths of length `k`, `P′ + P · Σ_{k ≤ N} N_k X^{k−1}` is
divisible by `X^N` for every `N`; that is, `u ζ′/ζ = Σ_k N_k u^k` as power series. -/
@[blueprint "thm:rh-iharakm-cycle-expansion"]
theorem cycle_expansion (N : ℕ) :
    ∃ Q : 𝕜[X], derivative (W G X).charpolyRev +
      (W G X).charpolyRev * ∑ j ∈ range N, C (loopSum G X j) * (Polynomial.X : 𝕜[X]) ^ j =
        (Polynomial.X : 𝕜[X]) ^ N * Q := by p2m_exact_reverting @P2MW.S_RH_IharaKM_cycle_expansion.solution

end

end RH.IharaKM
