import SpherePacking.CohnElkies.LPBound
import SpherePacking.Dim8.MainTheorem
import SpherePacking.Dim24.MainTheorem
import SpherePacking.Dim24.Uniqueness.DistanceSpectrum.Reduction
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.CE.Rigidity

/-! # `LPBoundEngine` — the Cohn–Elkies engine and its sharp edge, imported.
Ported from 428 (kernel-checked there): the LP bound generic wrapper, the two
crown theorems, and the sharp-edge chain (equality forces vanishing, vanishing
forces even shells, composition forces the Leech distance spectrum). -/

namespace RiemannHypothesis.LPBoundEngine

noncomputable section

open MeasureTheory SpherePacking
open scoped FourierTransform SchwartzMap

theorem lp_bound_generic {d : ℕ} {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hne_zero : f ≠ 0)
    (hReal : ∀ x : EuclideanSpace ℝ (Fin d), (↑(f x).re : ℂ) = f x)
    (hRealFourier : ∀ x : EuclideanSpace ℝ (Fin d), (↑(𝓕 ⇑f x).re : ℂ) = 𝓕 ⇑f x)
    (hCE₁ : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≥ 1 → (f x).re ≤ 0)
    (hCE₂ : ∀ x : EuclideanSpace ℝ (Fin d), (𝓕 ⇑f x).re ≥ 0)
    (hd : 0 < d) :
    SpherePackingConstant d ≤ (f 0).re.toNNReal / (𝓕 ⇑f 0).re.toNNReal *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
  exact LinearProgrammingBound hne_zero hReal hRealFourier hCE₁ hCE₂ hd

theorem packing_constant_8 :
    SpherePackingConstant 8 = E8Packing.density := by
  exact Dim8.MainTheorem

theorem packing_constant_24 :
    SpherePackingConstant 24 = Dim24.LeechPacking.density ∧
      ∀ S : PeriodicSpherePacking 24,
        S.density = Dim24.LeechPacking.density →
          Dim24.IsometricToScaledLeech S := by
  exact Dim24.MainTheorem

theorem lp_equality_forces_vanishing (S : PeriodicSpherePacking 24)
    (hSep : S.separation = 2)
    (hS : S.density = Dim24.LeechPacking.density) :
    ∀ x y : S.centers, x ≠ y →
      Dim24.f ((x : EuclideanSpace ℝ (Fin 24)) -
        (y : EuclideanSpace ℝ (Fin 24))) = 0 := by
  exact Dim24.optimality_normalized_forces_f_of_sub_eq_zero S hSep hS

theorem magic_zero_forces_even_shell (x : EuclideanSpace ℝ (Fin 24))
    (hx : (2 : ℝ) ≤ ‖x‖) (hf : Dim24.f x = 0) :
    ∃ k : ℕ, 2 ≤ k ∧ ‖x‖ ^ 2 = (2 : ℝ) * k := by
  exact Dim24.norm_sq_eq_two_mul_of_f_eq_zero_of_two_le_norm x hx hf

theorem optimality_forces_distance_spectrum (S : PeriodicSpherePacking 24)
    (hSep : S.separation = 2)
    (hS : S.density = Dim24.LeechPacking.density) :
    Dim24.HasLeechDistanceSpectrum S := by
  exact Dim24.optimal_periodic_has_leech_distance_spectrum_normalized S hSep hS

end

/-! ## The rigidity terminus (completing the port, 2026-07-05) -/

noncomputable section

open MeasureTheory SpherePacking
open scoped FourierTransform SchwartzMap

/-- **The sharp edge, terminal** (package
`Dim24.Uniqueness.RigidityClassify.CE.leech_rigidity_normalized`): the
distance spectrum + the classification rigidify — the optimal packing IS
the Leech packing up to isometry. Equality case → spectrum → rigidity:
the complete death-by-uniqueness chain from one sharp inequality. -/
theorem lp_rigidity (S : PeriodicSpherePacking 24)
    (hSep : S.separation = 2)
    (hDens : S.density = Dim24.LeechPacking.density) :
    Dim24.PeriodicSpherePacking.Isometric S Dim24.LeechPacking := by
  exact Dim24.Uniqueness.RigidityClassify.CE.leech_rigidity_normalized S hSep hDens

end

end RiemannHypothesis.LPBoundEngine
