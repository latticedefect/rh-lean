-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.KappaRH.visible_on_line_of_κf
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_KappaRH_visible_on_line_of_κf
import Definitions.Def_RH_Kappa_BridgeKappaRH
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_DoorsMisc_BridgeVisibleZeros
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Bridge.KappaRH

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.VisibleZeros RH.Bridge.BrandtTower RH.Bridge.SymmetricLevels
variable (f : ℂ → ℂ)
variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)

/-- Let `f` be entire and not identically zero with `f s = 0 → f (1 − conj s) = 0`; let `a ≤ b`, `0 ≤ T₀`, `f` zero-free on the boundary of the rectangle, every `Φ i` entire, every zero in the rectangle simple, every zero with `|Im s| < T₀` in `a ≤ Re s ≤ b`, and the functionals `evLin Φ ρ` of those zeros together with `P` linearly independent. If the form `QΞf f a b T₀ (comb Φ u) (comb Φ v) − conj (P u) · P v` has no negative-definite plane, then every zero `s` of `f` with `|Im s| < T₀` has `Re s = ½`. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — for a bare level, no negative plane of the ghosted window form puts its visible zeros on the critical line. -/
@[blueprint "thm:rh-bridge-kapparh-visible-on-line-of-f"]
theorem visible_on_line_of_κf (hpartner : ∀ s, f s = 0 → f (1 - starRingEnd ℂ s) = 0)
    (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), f s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞf f hent hne a b T₀, analyticOrderNatAt f ρ = 1)
    (hstrip : ∀ s : ℂ, |s.im| < T₀ → f s = 0 → a ≤ s.re ∧ s.re ≤ b)
    (P : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (hres : LinearIndependent ℂ
      (Sum.elim (fun s : {x // x ∈ zerosΞf f hent hne a b T₀} => evLin Φ s.1)
        (fun _ : Unit => P)))
    (hκ : ∀ u v : Fin m → ℂ, ¬ NegPlaneG
      (fun u v => QΞf f a b T₀ (comb Φ u) (comb Φ v) - starRingEnd ℂ (P u) * P v) u v) :
    ∀ s : ℂ, |s.im| < T₀ → f s = 0 → s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Bridge_KappaRH_visible_on_line_of_κf.solution

end

end RH.Bridge.KappaRH
