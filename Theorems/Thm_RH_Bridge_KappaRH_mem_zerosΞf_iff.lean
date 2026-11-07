-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.KappaRH.mem_zerosΞf_iff
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_KappaRH_mem_zerosΞf_iff
import Definitions.Def_RH_Kappa_BridgeKappaRH
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Bridge.KappaRH

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.SymmetricLevels
variable (f : ℂ → ℂ)

/-- For `a ≤ b` and `0 ≤ T₀`, `ρ` is in `zerosΞf f` exactly when `a ≤ Re ρ ≤ b`, `|Im ρ| ≤ T₀` and `f ρ = 0`. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — the visible zeros of a level. -/
@[blueprint "thm:rh-bridge-kapparh-mem-zeros-f-iff"]
lemma mem_zerosΞf_iff {hent : Differentiable ℂ f} {hne : ∃ s, f s ≠ 0} {a b T₀ : ℝ}
    (hab : a ≤ b) (hT₀ : 0 ≤ T₀) {ρ : ℂ} :
    ρ ∈ zerosΞf f hent hne a b T₀ ↔ (a ≤ ρ.re ∧ ρ.re ≤ b ∧ |ρ.im| ≤ T₀) ∧ f ρ = 0 := by p2m_exact_reverting @P2MW.S_RH_Bridge_KappaRH_mem_zerosΞf_iff.solution

end

end RH.Bridge.KappaRH
