-- GENERATED definitions from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.grass, RH.Sections.roughTail
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat

/-- The Grassmann determinant over the finite set `S` applied to `f`: `Σ_{T ⊆ S} (−1)^{#T} f((∏ T) · u)`, the expansion of
`∏_{p ∈ S}(1 − D_p)` with `D_p f(u) = f(p u)`. -/
def grass (S : Finset ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * f (((∏ p ∈ T, p : ℕ) : ℝ) * u)

end

end RH.Sections

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat

/-- The tail the determinant leaves: the sum of `ξ(n u)` over `n ≥ 2` with no prime factor in `S`. -/
def roughTail (S : Finset ℕ) (u : ℝ) : ℝ :=
  ∑' m : ℕ, if ∀ p ∈ S, ¬ p ∣ m + 2 then xi (((m : ℝ) + 2) * u) else 0

end

end RH.Sections
