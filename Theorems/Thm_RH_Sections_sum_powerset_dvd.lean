-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.sum_powerset_dvd
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_sum_powerset_dvd
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Sections

noncomputable section
open MeasureTheory

/-- For a set `S` of primes: `Σ_{T ⊆ S, ∏T ∣ N} (−1)^{#T}` is `1` if no prime of `S` divides `N` and `0` otherwise.
Proof path: the sieve identity behind the determinant's action on the Poisson sum. -/
@[blueprint "thm:rh-sections-sum-powerset-dvd"]
lemma sum_powerset_dvd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ∑ T ∈ S.powerset, (if (∏ p ∈ T, p) ∣ N then (-1 : ℝ) ^ T.card else 0)
      = if ∀ p ∈ S, ¬ p ∣ N then 1 else 0 := by p2m_exact_reverting @P2MW.S_RH_Sections_sum_powerset_dvd.solution

end

end RH.Sections
