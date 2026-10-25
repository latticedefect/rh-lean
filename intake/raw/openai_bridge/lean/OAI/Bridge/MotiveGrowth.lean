import OAI.Bridge.MotiveHecke
import OAI.NumberTheory.CubicMoment.Estimates.PublishedAngularHecke
import OAI.NumberTheory.CubicMoment.Estimates.GammaInverseGrowth

/-!
# The motive's L-function grows polynomially in vertical strips (2026-10-24)

`MotiveHecke.primL η` is OpenAI's entire `L(ψ θ_{−6}, w)` for the primitive character inducing `η⁶`. OpenAI's
angular Hecke theorem also carries its completed functional equation and finite order, and OpenAI turns that into
strip growth by Phragmén–Lindelöf (`CubicFirstMoment.shifted_hecke_analyticData_of_completed`, Γ input
`gammaInverseFiniteOrder`, all standard axioms).

* `primL_eq_published` (**proved**): `primL η` is that `L` (both are entire and agree with the series on `Re w > 1`).
* **`primL_strip_growth`** (**proved**): for every `m`, `‖primL η (σ + iu)‖ ≤ C (1 + |u|)^n` on `½ − m ≤ σ ≤ 2`.

This is what the descent's step B needs in place of OpenAI's `‖globalClosedCorrection − 1‖ ≤ ½`: at `Re x ≥ θ_B` the
global correction is `motiveL S η (x + z − 1/6)` times an absolutely convergent residual
(`DescentBGlobal.residualClosed_global_bound`), and the motive factor is polynomial in height.
-/

namespace OAI

noncomputable section
open scoped Classical
open Complex

namespace Bridge.MotiveGrowth
open SevenEighths SevenEighths.HeckeFamily Bridge.MotiveHecke

/-- OpenAI's published analytic data for `ψ θ_{−6}`, with OpenAI's own Γ input. -/
lemma published_data (η : Character) :
    ∃ (root : ℂ) (L Ldual : ℂ → ℂ), ‖root‖ = 1 ∧
      CubicFirstMoment.ShiftedPrimitiveHeckeAnalyticData
        (CubicFirstMoment.angularResidueIdealChar (primData η).d (primData η).ψ (-6))
        (CubicFirstMoment.angularResidueIdealChar (primData η).d (star (primData η).ψ) (-(-6)))
        (CubicFirstMoment.residueHeckeScale (primData η).d) (|((-6 : ℤ) : ℝ)| / 2) root L Ldual :=
  CubicFirstMoment.primitive_angular_analytic_data CubicFirstMoment.primitiveAngularHeckeInput_proved
    (primData η).d_ne (primData η).ψ (primData η).prim (primData η).unitCompatible (Or.inl (by norm_num))
    (fun _ => CubicFirstMoment.gammaInverseFiniteOrder _ _)

/-- **`primL η` is OpenAI's published `L`**: two entire functions equal to the same series on `Re w > 1`. -/
theorem primL_eq_published (η : Character) {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hs : ∀ w : ℂ, 1 < w.re → L w = CubicFirstMoment.normDirichletSeries
      (CubicFirstMoment.angularResidueIdealChar (primData η).d (primData η).ψ (-6))
      CubicFirstMoment.idealExponentNorm w) :
    primL η = L := by
  have h1 : AnalyticOnNhd ℂ (primL η) Set.univ :=
    (primL_differentiable η).differentiableOn.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ L Set.univ := hL.differentiableOn.analyticOnNhd isOpen_univ
  funext w
  refine h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (z₀ := (2 : ℂ)) (Set.mem_univ _) ?_
    (Set.mem_univ w)
  filter_upwards [(Complex.isOpen_re_gt (1 : ℝ)).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with v hv
  unfold primL
  rw [(Classical.choose_spec (primData η).entire).2 v hv, hs v hv]

/-- **The motive's L-function is polynomial in height on every vertical strip `½ − m ≤ σ ≤ 2`.** -/
theorem primL_strip_growth (η : Character) (m : ℕ) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ σ ∈ Set.Icc (1 / 2 - (m : ℝ)) 2, ∀ u : ℝ,
      ‖primL η (σ + (u : ℂ) * I)‖ ≤ C * (1 + |u|) ^ n := by
  obtain ⟨root, L, Ldual, -, hd⟩ := published_data η
  rw [primL_eq_published η hd.entire hd.right_series]
  exact hd.strip_growth m

end Bridge.MotiveGrowth

end

end OAI

#print axioms OAI.Bridge.MotiveGrowth.primL_strip_growth
