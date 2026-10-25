import SpherePacking.CohnElkies.LPBound
import SpherePacking.Dim8.MainTheorem
import SpherePacking.Dim24.MainTheorem
import SpherePacking.Dim24.Uniqueness.DistanceSpectrum.Reduction
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.CE.Rigidity

/-!
# `LPBoundEngine` — the Cohn–Elkies engine and its sharp edge, imported

The linear-programming bound is the package's load-bearing wall: a Schwartz
function with the two sign conditions caps the packing constant by
`f(0)/f̂(0)` × the half-ball volume. The magic functions make it SHARP at
d = 8 and d = 24 — and sharpness is not the end but the beginning: the
equality case FORCES vanishing on all center differences, which forces the
Leech distance spectrum, which forces rigidity. This is the package's own
(P)-shaped chain: an extremal identity whose equality case rigidifies the
extremizer — the exact template the ledger's (P) clause (norm identity ⟹
positivity ⟹ RH) instantiates in spectral coordinates.

Wrappers only (scout dossier 2026-07-02, signatures verbatim); fillers
adjust name resolution only, reported verbatim.
-/

namespace ClassicalRH.Confluence.LPBoundEngine

noncomputable section

open MeasureTheory SpherePacking
open scoped FourierTransform SchwartzMap

/-- **The Cohn–Elkies LP bound, generic** (package root-level
`LinearProgrammingBound`): five bare hypotheses — nonzero, real-valued,
real-valued transform, `Re f ≤ 0` outside the unit ball, `Re f̂ ≥ 0`
everywhere — cap the packing constant in ANY dimension. -/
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

/-- **Dimension 8 is closed sharp** (package `Dim8.MainTheorem`): the
packing constant IS the E₈ density — the magic function `g` meets the LP
wall exactly on the E₈ shells (`‖x‖² ∈ 2ℕ`, the Θ_E₈ support). -/
theorem packing_constant_8 :
    SpherePackingConstant 8 = E8Packing.density := by
  exact Dim8.MainTheorem

/-- **Dimension 24 is closed sharp with uniqueness** (package
`Dim24.MainTheorem`): the packing constant IS the Leech density, AND any
periodic packing attaining it is isometric to a scaled Leech. -/
theorem packing_constant_24 :
    SpherePackingConstant 24 = Dim24.LeechPacking.density ∧
      ∀ S : PeriodicSpherePacking 24,
        S.density = Dim24.LeechPacking.density →
          Dim24.IsometricToScaledLeech S := by
  exact Dim24.MainTheorem

/-- **The sharp edge, step 1** (package
`Dim24.optimality_normalized_forces_f_of_sub_eq_zero`): attaining the
Leech density at separation 2 forces the magic function to VANISH — full
complex vanishing, not just the real part — on every difference of
distinct centers. Equality in the LP bound is a rigidity statement. -/
theorem lp_equality_forces_vanishing (S : PeriodicSpherePacking 24)
    (hSep : S.separation = 2)
    (hS : S.density = Dim24.LeechPacking.density) :
    ∀ x y : S.centers, x ≠ y →
      Dim24.f ((x : EuclideanSpace ℝ (Fin 24)) -
        (y : EuclideanSpace ℝ (Fin 24))) = 0 := by
  exact Dim24.optimality_normalized_forces_f_of_sub_eq_zero S hSep hS

/-- **The sharp edge, step 2** (package
`Dim24.norm_sq_eq_two_mul_of_f_eq_zero_of_two_le_norm`): the magic
function's zeros beyond radius 2 sit exactly on the even-norm shells
`‖x‖² = 2k, k ≥ 2` — the node structure that turns vanishing into the
Leech distance spectrum. -/
theorem magic_zero_forces_even_shell (x : EuclideanSpace ℝ (Fin 24))
    (hx : (2 : ℝ) ≤ ‖x‖) (hf : Dim24.f x = 0) :
    ∃ k : ℕ, 2 ≤ k ∧ ‖x‖ ^ 2 = (2 : ℝ) * k := by
  exact Dim24.norm_sq_eq_two_mul_of_f_eq_zero_of_two_le_norm x hx hf

/-- **The sharp edge, step 3** (package
`Dim24.optimal_periodic_has_leech_distance_spectrum_normalized`):
steps 1 + 2 compose — optimality forces the full Leech distance
spectrum on the packing. -/
theorem optimality_forces_distance_spectrum (S : PeriodicSpherePacking 24)
    (hSep : S.separation = 2)
    (hS : S.density = Dim24.LeechPacking.density) :
    Dim24.HasLeechDistanceSpectrum S := by
  exact Dim24.optimal_periodic_has_leech_distance_spectrum_normalized S hSep hS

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

end ClassicalRH.Confluence.LPBoundEngine
