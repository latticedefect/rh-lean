-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.sum_powerset_signed_prod
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_sum_powerset_signed_prod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Σ_{t ⊆ s} (−1)^{#t} ∏_{i ∈ t} g i = ∏_{i ∈ s} (1 − g i)`, for any index type (the `ℕ`-indexed form is
`sum_powerset_neg_one_pow_mul_prod`). -/
@[blueprint "thm:rh-sections-sum-powerset-signed-prod"]
theorem sum_powerset_signed_prod {α : Type*} [DecidableEq α] {A : Type*} [CommRing A] (s : Finset α) (g : α → A) :
    ∑ t ∈ s.powerset, (-1 : A) ^ t.card * ∏ i ∈ t, g i = ∏ i ∈ s, (1 - g i) := by p2m_exact_reverting @P2MW.S_RH_Sections_sum_powerset_signed_prod.solution

end

end RH.Sections
