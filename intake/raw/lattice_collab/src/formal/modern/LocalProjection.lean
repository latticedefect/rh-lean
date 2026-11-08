import EnvelopeCore
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace DesertOctavian.V168

/-- An injective strict derivative gives local injection on the original pair
space. No regularity or manifold hypothesis on a collision set is required. -/
theorem exists_isOpen_injOn_of_strict_derivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : V164.PairR → F) (D : V164.PairR →L[ℝ] F) (p : V164.PairR)
    (hf : HasStrictFDerivAt f D p) (hD : Function.Injective D) :
    ∃ U : Set V164.PairR, IsOpen U ∧ p ∈ U ∧ Set.InjOn f U := by
  obtain ⟨L, hL⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hD)
  let Lc : F →L[ℝ] V164.PairR := L.toContinuousLinearMap
  have hLD : Lc.comp D = ContinuousLinearMap.id ℝ V164.PairR := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun A : V164.PairR →ₗ[ℝ] V164.PairR => A x) hL
  have hg : HasStrictFDerivAt (fun x => Lc (f x))
      ((ContinuousLinearEquiv.refl ℝ V164.PairR) : V164.PairR →L[ℝ] V164.PairR) p := by
    simpa only [hLD] using (Lc.hasStrictFDerivAt.comp p hf)
  let e := hg.toOpenPartialHomeomorph (fun x => Lc (f x))
  refine ⟨e.source, e.open_source, hg.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro x hx y hy hxy
  apply e.injOn hx hy
  exact congrArg Lc hxy

end DesertOctavian.V168
