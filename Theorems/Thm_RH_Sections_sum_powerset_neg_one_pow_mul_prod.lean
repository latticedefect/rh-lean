-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.sum_powerset_neg_one_pow_mul_prod
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_sum_powerset_neg_one_pow_mul_prod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Sections

noncomputable section
open MeasureTheory

/-- `Σ_{T ⊆ S} (−1)^{#T} ∏_{p ∈ T} g(p) = ∏_{p ∈ S} (1 − g(p))`.
Proof path: the signed sum over subsets is the product over the primes, on values, on the pole term and on Mellin transforms. -/
@[blueprint "thm:rh-sections-sum-powerset-neg-one-pow-mul-prod"]
lemma sum_powerset_neg_one_pow_mul_prod {R : Type*} [CommRing R] (S : Finset ℕ) (g : ℕ → R) :
    ∑ T ∈ S.powerset, (-1 : R) ^ T.card * ∏ p ∈ T, g p = ∏ p ∈ S, (1 - g p) := by p2m_exact_reverting @P2MW.S_RH_Sections_sum_powerset_neg_one_pow_mul_prod.solution

end

end RH.Sections
