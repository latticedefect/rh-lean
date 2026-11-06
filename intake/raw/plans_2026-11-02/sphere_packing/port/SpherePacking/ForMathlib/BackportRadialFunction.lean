/-
Backport for the Mathlib pin 0df444a (Lean v4.33.1): Sphere-Packing-Lean imports
`Mathlib.Analysis.Normed.Group.RadialFunction` (`Function.IsRadial`), absent from this Mathlib.
This file provides the part of that API which the project uses, written locally.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Algebra.Group.EvenFunction

@[expose] public section

namespace Function

variable {E F : Type*}

/-- A function on a normed space is radial if its value depends only on the norm of the argument. -/
def IsRadial [Norm E] (f : E → F) : Prop := ∀ ⦃x y : E⦄, ‖x‖ = ‖y‖ → f x = f y

lemma isRadial_def [Norm E] {f : E → F} : IsRadial f ↔ ∀ ⦃x y : E⦄, ‖x‖ = ‖y‖ → f x = f y :=
  Iff.rfl

lemma IsRadial.even [NormedAddCommGroup E] {f : E → F} (hf : IsRadial f) : f.Even :=
  fun x ↦ hf (by simp)

lemma isRadial_iff_comp_linearIsometryEquiv [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → F) : IsRadial f ↔ ∀ g : E ≃ₗᵢ[ℝ] E, f ∘ g = f := by
  refine ⟨fun hf g ↦ ?_, fun h x y hxy ↦ ?_⟩
  · funext x
    exact hf (by simp)
  · have := congrFun (h (Submodule.reflection (Submodule.span ℝ {x - y})ᗮ)) x
    simpa [Submodule.reflection_sub hxy] using this.symm

end Function
