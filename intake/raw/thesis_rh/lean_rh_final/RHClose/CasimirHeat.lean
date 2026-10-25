import RHClose.DeBruijnStrip
import RHClose.CasimirHinge

/-!
# RHClose.CasimirHeat — route 3's heat flow in Casimir coordinates

De Bruijn's Theorem 13 (`DeBruijnStrip.deBruijn_strip`) moves a strip of half-width `Δ` to half-width
`√(Δ² − λ²)` after heat time `λ²/2`. Give a strip its Casimir level

    stripCasimir Δ = casimir(½ + Δ) = ¼ − Δ²,

the Casimir of a zero at the strip's edge. Then:

* `deBruijn_strip_casimir`: heat time `t` raises the strip's Casimir level by exactly `2t`.
* `stripCasimir_half`: the trivial strip `Δ = ½` sits at Casimir `0`, the photon.
* `stripCasimir_eq_quarter_iff`: level `¼` (the floor) is width `0`, i.e. real zeros.
* `heat_time_to_floor`: from level `C` the floor is reached after heat time `(¼ − C)/2`, and then the
  approximants are real-rooted (`realRootedApprox_of_heat_to_floor`).
* `photon_step_to_floor`: from the photon level, one step of `t = 1/8 = (¼ − 0)/2` reaches the floor;
  this is `DeBruijnStrip.realRootedApprox_H_eighth` read in Casimir coordinates.

So `Λ ≤ (¼ − C)/2` for any strip of level `C` that `H 0` admits, and RH is the level `¼` at `t = 0`.
Nothing here moves the strip at `t = 0`; the known strip is the photon's, `C = 0`.

Corpus search (2026-09-23; five trees): no file relates `StripApprox`, `deBruijn_strip` or `Lambda` to
`casimir`.
-/

namespace RHClose.CasimirHeat

open RHClose.GraphCasimir RHClose.WaveDoor RHClose.DeBruijnNewman RHClose.DeBruijnStrip
open RHClose.StripApproxAlgebra

noncomputable section

/-- The Casimir level of a strip of half-width `Δ`: the Casimir of a zero on its edge. -/
def stripCasimir (Δ : ℝ) : ℝ := (casimir (((1 / 2 + Δ : ℝ) : ℂ))).re

theorem stripCasimir_eq (Δ : ℝ) : stripCasimir Δ = 1 / 4 - Δ ^ 2 := by
  unfold stripCasimir
  rw [RHClose.CasimirHinge.casimir_real_re]
  ring

/-- **The photon strip.** The trivial strip `Δ = ½` sits at Casimir `0`. -/
theorem stripCasimir_half : stripCasimir (1 / 2) = 0 := by
  rw [stripCasimir_eq]; norm_num

/-- **The floor is width zero.** -/
theorem stripCasimir_eq_quarter_iff (Δ : ℝ) : stripCasimir Δ = 1 / 4 ↔ Δ = 0 := by
  rw [stripCasimir_eq]
  constructor
  · intro h
    have h2 : Δ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  · intro h; rw [h]; norm_num

/-- **De Bruijn's Theorem 13 in Casimir coordinates**: heat time `λ²/2` raises the strip's Casimir level
by `λ²`, twice the time. -/
theorem deBruijn_strip_casimir {Δ : ℝ} (t₀ lam : ℝ) (hlam : 0 < lam) (hΔ : lam ≤ Δ)
    (h : StripApprox Δ (H t₀)) :
    ∃ Δ' : ℝ, 0 ≤ Δ' ∧ StripApprox Δ' (H (t₀ + lam ^ 2 / 2)) ∧
      stripCasimir Δ' = stripCasimir Δ + 2 * (lam ^ 2 / 2) := by
  refine ⟨Real.sqrt (Δ ^ 2 - lam ^ 2), Real.sqrt_nonneg _, deBruijn_strip t₀ lam hlam hΔ h, ?_⟩
  rw [stripCasimir_eq, stripCasimir_eq, Real.sq_sqrt (by nlinarith)]
  ring

/-- **From level `C` the floor is reached after heat time `(¼ − C)/2`.** -/
theorem heat_time_to_floor {Δ : ℝ} (hΔ : 0 < Δ) (t₀ : ℝ) (h : StripApprox Δ (H t₀)) :
    StripApprox 0 (H (t₀ + (1 / 4 - stripCasimir Δ) / 2)) := by
  have hs := deBruijn_strip t₀ Δ hΔ le_rfl h
  have h1 : Real.sqrt (Δ ^ 2 - Δ ^ 2) = 0 := by rw [sub_self, Real.sqrt_zero]
  have h2 : t₀ + Δ ^ 2 / 2 = t₀ + (1 / 4 - stripCasimir Δ) / 2 := by
    rw [stripCasimir_eq]; ring
  rw [h1, h2] at hs
  exact hs

/-- At the floor the approximants are real-rooted. -/
theorem realRootedApprox_of_heat_to_floor {Δ : ℝ} (hΔ : 0 < Δ) (t₀ : ℝ) (h : StripApprox Δ (H t₀)) :
    RHClose.LaguerrePolya.RealRootedApprox (H (t₀ + (1 / 4 - stripCasimir Δ) / 2)) :=
  realRootedApprox_of_stripApprox_zero (heat_time_to_floor hΔ t₀ h)

/-- **One photon step reaches the floor.** From the photon strip at `t = 0`, heat time
`(¼ − 0)/2 = 1/8` gives real-rooted approximants: `realRootedApprox_H_eighth` in Casimir form. -/
theorem photon_step_to_floor :
    RHClose.LaguerrePolya.RealRootedApprox (H ((1 / 4 - stripCasimir (1 / 2)) / 2)) ∧
      (1 / 4 - stripCasimir (1 / 2)) / 2 = 1 / 8 := by
  refine ⟨?_, by rw [stripCasimir_half]; norm_num⟩
  have h := realRootedApprox_of_heat_to_floor (Δ := 1 / 2) (by norm_num) 0 stripApprox_half_H_zero
  simpa using h

end

end RHClose.CasimirHeat

#print axioms RHClose.CasimirHeat.stripCasimir_eq
#print axioms RHClose.CasimirHeat.stripCasimir_half
#print axioms RHClose.CasimirHeat.stripCasimir_eq_quarter_iff
#print axioms RHClose.CasimirHeat.deBruijn_strip_casimir
#print axioms RHClose.CasimirHeat.heat_time_to_floor
#print axioms RHClose.CasimirHeat.realRootedApprox_of_heat_to_floor
#print axioms RHClose.CasimirHeat.photon_step_to_floor
