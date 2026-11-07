-- GENERATED definitions from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.CMStrip.StripLevel.llc, RH.Bridge.CMStrip.StripLevel.urc, RH.Bridge.CMStrip.StripLevel.reflectFn, RH.Bridge.SymmetricLevels.evAt, RH.Bridge.SymmetricLevels.hPairHalf, RH.Bridge.SymmetricLevels.comb, RH.Bridge.SymmetricLevels.evLin, RH.Bridge.KappaRH.QΞf, RH.Bridge.KappaRH.zerosΞf, RH.Bridge.KappaRH.QΞVf
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect

namespace RH.Bridge.CMStrip.StripLevel

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple

/-- Lower-left corner `a − T·I` of the rectangle `[a,b] × [−T,T]`. -/
def llc (a T : ℝ) : ℂ := (a : ℂ) - (T : ℂ) * I

end

end RH.Bridge.CMStrip.StripLevel

namespace RH.Bridge.CMStrip.StripLevel

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple

/-- Upper-right corner `b + T·I`. -/
def urc (b T : ℝ) : ℂ := (b : ℂ) + (T : ℂ) * I

end

end RH.Bridge.CMStrip.StripLevel

namespace RH.Bridge.CMStrip.StripLevel

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple

/-- The reflected transform `Φ^*(w) = conj (Φ (conj w))`; entire if `Φ` is. -/
def reflectFn (Φ : ℂ → ℂ) : ℂ → ℂ := fun w => starRingEnd ℂ (Φ (starRingEnd ℂ w))

end

end RH.Bridge.CMStrip.StripLevel

namespace RH.Bridge.SymmetricLevels

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel

/-- Evaluation of a transform at the zero `s`: `evAt Φ s = Φ((s − ½)/i)` (`ev s φ = φ̂((s − ½)/i)`). -/
def evAt (Φ : ℂ → ℂ) (s : ℂ) : ℂ := Φ ((s - 1 / 2) / I)

end

end RH.Bridge.SymmetricLevels

namespace RH.Bridge.SymmetricLevels

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel

/-- **The pairing `h_{Φ,Ψ}` centred at `Re s = ½`:** with `γ = (s − ½)/i`,
`hPairHalf Φ Ψ s = conj (Φ (conj γ)) · Ψ γ`. -/
def hPairHalf (Φ Ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  reflectFn Φ ((s - 1 / 2) / I) * Ψ ((s - 1 / 2) / I)

end

end RH.Bridge.SymmetricLevels

namespace RH.Bridge.SymmetricLevels

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel
variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)

/-- The transform `Σ uᵢ Φᵢ` of the coefficient vector `u`. -/
def comb (u : Fin m → ℂ) : ℂ → ℂ := fun z => ∑ i, u i * Φ i z

end

end RH.Bridge.SymmetricLevels

namespace RH.Bridge.SymmetricLevels

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel
variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)

/-- **`ev s`:** `u ↦ (Σ uᵢ Φᵢ)((s − ½)/i)`, as a linear functional on the coefficient space. -/
def evLin (s : ℂ) : (Fin m → ℂ) →ₗ[ℂ] ℂ where
  toFun u := evAt (comb Φ u) s
  map_add' u v := by
    simp only [evAt, comb, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [evAt, comb, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

end

end RH.Bridge.SymmetricLevels

namespace RH.Bridge.KappaRH

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.SymmetricLevels
variable (f : ℂ → ℂ)

/-- The window form of a bare level `f`: `(2πi)⁻¹` times the boundary integral of `hPairHalf Φ Ψ · logDeriv f` round
the rectangle with corners `a − T₀·I` and `b + T₀·I`. -/
def QΞf (a b T₀ : ℝ) (Φ Ψ : ℂ → ℂ) : ℂ :=
  (2 * π * I)⁻¹ *
    rectIntegral (fun s => hPairHalf Φ Ψ s * logDeriv f s) (llc a T₀) (urc b T₀)

end

end RH.Bridge.KappaRH

namespace RH.Bridge.KappaRH

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.SymmetricLevels
variable (f : ℂ → ℂ)

/-- The zeros of `f` in the closed rectangle with corners `a − T₀·I` and `b + T₀·I`, as a finite set. -/
def zerosΞf (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0) (a b T₀ : ℝ) : Finset ℂ :=
  (finite_zeros_rect hent hne (llc a T₀) (urc b T₀)).toFinset

end

end RH.Bridge.KappaRH

namespace RH.Bridge.KappaRH

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.SymmetricLevels
variable (f : ℂ → ℂ)
variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)

/-- The window form of `f` on the coefficient space. -/
def QΞVf (a b T₀ : ℝ) (u v : Fin m → ℂ) : ℂ :=
  QΞf f a b T₀ (comb Φ u) (comb Φ v)

end

end RH.Bridge.KappaRH
