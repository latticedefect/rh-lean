-- VENDORED from intake/raw/plans_2026-11-15/wiring_pass/WiringPass3.lean@b6a15ee9 (whole file, sealed as it is; source sha256 0ff94ad5443fb86788b86cfb45b6aeab427e80f28a2e72dbdb16c85d43ac54a1): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_Flips_widenCore_of_dilation_galerkin
import Theorems.Thm_RH_Hammer_WeilCohnElkies_fullLevel_of_domination
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Paths_FirstFailure_rh_of_allLevels

/-!
# WiringPass3 — two reductions of the live path's open step, as doors
-/

namespace RH.WiringPass

open RH.Thesis

/-- A Galerkin family for the widening step at every integer level gives `RiemannHypothesis`: level-2 windows whose
dilations to level `n + 1` are continuous and non-degenerate along the dilation, and whose finite combinations approximate
every pole-free window of level `n + 1` in the form at level `n`. Route: the live path's widening step, which this is a
reduction of. -/
theorem riemannHypothesis_of_dilation_galerkin
    (H : ∀ n : ℕ, 2 ≤ n → ∃ ψ : ℕ → ℝ → ℝ,
      (∀ k : ℕ, IsWindow 2 (ψ k)) ∧
      (∀ N : ℕ, RH.Flips.DilationContinuous (fun i : Fin N => ψ (i : ℕ)) ((n : ℝ) + 1)) ∧
      (∀ N : ℕ, RH.Flips.NondegAlong (fun i : Fin N => ψ (i : ℕ)) ((n : ℝ) + 1)) ∧
      (∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
        ∃ (N : ℕ → ℕ) (v : (k : ℕ) → Fin (N k) → ℝ),
          (∀ k : ℕ, poleMoment (RH.ConnectWeil.combo
            (fun i : Fin (N k) => RH.Flips.dilate (RH.Flips.σ ((n : ℝ) + 1)) (ψ (i : ℕ))) (v k)) = 0) ∧
          Filter.Tendsto (fun k => weilForm (n : ℝ) (RH.ConnectWeil.combo
            (fun i : Fin (N k) => RH.Flips.dilate (RH.Flips.σ ((n : ℝ) + 1)) (ψ (i : ℕ))) (v k)))
            Filter.atTop (nhds (weilForm (n : ℝ) g)))) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ =>
    let ⟨ψ, h1, h2, h3, h4⟩ := H n hn
    RH.Flips.widenCore_of_dilation_galerkin (by omega) ψ h1 h2 h3 h4

/-- A dominated multiplier at every integer level gives `RiemannHypothesis`: a multiplier `M` that is non-negative
against every `ĝ²` and, up to a factor `1 - ε` with `ε ≤ 1`, lies below the level's kernel with the pole term and a
cosine sum beyond the level. Route: the level chain, each level in full from the domination. -/
theorem riemannHypothesis_of_domination
    (H : ∀ n : ℕ, 2 ≤ n → ∃ (ε : ℝ) (M : ℝ → ℝ) (J : ℕ) (d s : Fin J → ℝ),
      ε ≤ 1 ∧
      (∀ g : ℝ → ℝ, IsWindow (n : ℝ) g →
        MeasureTheory.IntegrableOn (fun τ => cosTransform g τ ^ 2 * M τ) (Set.Ioi 0) MeasureTheory.volume ∧
        0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * M τ) ∧
      (∀ j : Fin J, Real.log (n : ℝ) < s j) ∧
      (∀ τ : ℝ, 0 < τ → (1 - ε) * M τ ≤
        RH.Hammer.WeilCohnElkies.Kx (n : ℝ) τ + 2 * RH.Hammer.WeilCohnElkies.photonK (Real.log (n : ℝ)) τ
          + ∑ j, d j * Real.cos (τ * s j))) :
    _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn g hw _ =>
    let ⟨_, _, _, d, s, hε, hM, hs, hdom⟩ := H n hn
    RH.Hammer.WeilCohnElkies.fullLevel_of_domination hε hM d s hs hdom g hw

end RH.WiringPass
