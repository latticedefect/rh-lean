-- VENDORED from intake/raw/plans_2026-11-14/sections/SectionsStep.lean@65e406e2 (whole file, sealed as it is; source sha256 402faa628f1562e25d6bbe04ab722344ad4460b63d7d84043506ee3e38261408): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. The easy half of the duality behind the sealed level-to-level step
-- `RH.Hammer.WeilCohnElkies.fullLevel_succ_of_domination`: if its domination inequality holds with any frequencies beyond
-- `log(n+1)`, then on every level-`(n+1)` window the level form is at least `(1 − ε)` times the stretched lower form; so a
-- window on which that fails refutes the inequality whatever the far terms.
import Mathlib
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Theorems.Thm_RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_full
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cossum
import Theorems.Thm_RH_Hammer_WeilCohnElkies_spectral_cossum_far

set_option autoImplicit false
noncomputable section

namespace RH.Sections

open MeasureTheory RH.Thesis RH.Hammer.WeilCohnElkies

/-- The stretched level-`n` kernel of the sealed step: `(K_n + 2Π_{log n})(λτ)`, `λ = log(n+1)/log n`. -/
def stretchedKernel (n : ℕ) (τ : ℝ) : ℝ :=
  Kx n (Real.log ((n : ℝ) + 1) / Real.log n * τ)
    + 2 * photonK (Real.log n) (Real.log ((n : ℝ) + 1) / Real.log n * τ)

/-- The stretched lower form of a level-`(n+1)` window: `(1/π)∫₀^∞ ĝ(τ)² (K_n + 2Π_{log n})(λτ) dτ`, the level-`n` Weil
form of the window compressed to level `n`. -/
def stretchedForm (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * stretchedKernel n τ

/-- **The step's inequality forces the step form to be nonnegative.** If, with frequencies `s_j > log(n+1)`,
`(1 − ε)(K_n + 2Π_{log n})(λτ) ≤ (K_{n+1} + 2Π_{log(n+1)})(τ) + Σ_j d_j cos(τ s_j)` for every `τ > 0`, then for every
level-`(n+1)` window `g` whose stretched integrand is integrable, `(1 − ε) · stretchedForm n g ≤ weilForm (n+1) g`.
Proof path: the hypothesis of the sealed step `fullLevel_succ_of_domination` implies an inequality between two forms; a
window violating it shows the step cannot be used at that `ε`. -/
theorem stepForm_nonneg_of_domination {n : ℕ} {ε : ℝ} {J : ℕ} (d s : Fin J → ℝ)
    (hs : ∀ j, Real.log ((n : ℝ) + 1) < s j)
    (hdom : ∀ τ, 0 < τ → (1 - ε) * stretchedKernel n τ
      ≤ Kx ((n : ℝ) + 1) τ + 2 * photonK (Real.log ((n : ℝ) + 1)) τ + ∑ j, d j * Real.cos (τ * s j))
    {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g)
    (hint : IntegrableOn (fun τ => cosTransform g τ ^ 2 * stretchedKernel n τ) (Set.Ioi 0)) :
    (1 - ε) * stretchedForm n g ≤ weilForm ((n : ℝ) + 1) g := by
  have h1 := integrableOn_sq_full hg
  have h2 := integrableOn_sq_cossum hg d s
  have hmono : ∫ τ in Set.Ioi (0 : ℝ), (1 - ε) * (cosTransform g τ ^ 2 * stretchedKernel n τ)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), (cosTransform g τ ^ 2 * (Kx ((n : ℝ) + 1) τ + 2 * photonK (Real.log ((n : ℝ) + 1)) τ)
          + cosTransform g τ ^ 2 * ∑ j, d j * Real.cos (τ * s j)) := by
    refine setIntegral_mono_on (hint.const_mul (1 - ε)) (h1.add h2) measurableSet_Ioi (fun τ hτ => ?_)
    calc (1 - ε) * (cosTransform g τ ^ 2 * stretchedKernel n τ)
        = cosTransform g τ ^ 2 * ((1 - ε) * stretchedKernel n τ) := by ring
      _ ≤ cosTransform g τ ^ 2 * (Kx ((n : ℝ) + 1) τ + 2 * photonK (Real.log ((n : ℝ) + 1)) τ
            + ∑ j, d j * Real.cos (τ * s j)) := mul_le_mul_of_nonneg_left (hdom τ hτ) (sq_nonneg _)
      _ = _ := by ring
  rw [integral_const_mul, integral_add h1 h2, spectral_cossum_far hg d s hs, add_zero] at hmono
  have hW := weilForm_eq_kernel_photon hg
  have hpi := Real.pi_pos
  unfold stretchedForm
  rw [hW]
  have h3 : (1 - ε) * (1 / Real.pi * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * stretchedKernel n τ)
      = 1 / Real.pi * ((1 - ε) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * stretchedKernel n τ) := by ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- **A window on which the step form is negative refutes the step.** If a level-`(n+1)` window has
`weilForm (n+1) g < (1 − ε) · stretchedForm n g`, then no frequencies beyond `log(n+1)` make the sealed step's
domination inequality hold for that `ε`.
Proof path: turns a computed window (the runs `step_domination`, `step_domination_v2`) into the statement that the sealed
step cannot carry the level at that weight. -/
theorem not_domination_of_stepForm_neg {n : ℕ} {ε : ℝ} {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g)
    (hint : IntegrableOn (fun τ => cosTransform g τ ^ 2 * stretchedKernel n τ) (Set.Ioi 0))
    (hneg : weilForm ((n : ℝ) + 1) g < (1 - ε) * stretchedForm n g) :
    ¬ ∃ (J : ℕ) (d s : Fin J → ℝ), (∀ j, Real.log ((n : ℝ) + 1) < s j) ∧
      ∀ τ, 0 < τ → (1 - ε) * stretchedKernel n τ
        ≤ Kx ((n : ℝ) + 1) τ + 2 * photonK (Real.log ((n : ℝ) + 1)) τ + ∑ j, d j * Real.cos (τ * s j) := by
  rintro ⟨J, d, s, hs, hdom⟩
  exact absurd (stepForm_nonneg_of_domination d s hs hdom hg hint) (not_le.mpr hneg)

end RH.Sections

#print axioms RH.Sections.stepForm_nonneg_of_domination
#print axioms RH.Sections.not_domination_of_stepForm_neg
