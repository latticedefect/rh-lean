-- VENDORED from intake/raw/plans_2026-11-18/overlap_gap/OverlapGap.lean@8e09fae48 (whole file, sealed as it is; source sha256 9e25f022910bd5979abd277aa5c39c0facc22d38d2b38b9c72ad6e53bf9641e3): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The overlap of a ground state with the cut kernel of `ξ`, from a spectral gap above the bottom of the level's form.

A gap `Δ` above the bottom `m` at level `x` (`GapForm`) gives, for every window `u` of level `x`, the lower bound
`(∫ θ u)² ≥ ∫ u² − (W_x(u) − m ∫ u²)/Δ` (`overlap_sq_of_gap`). With `u` the cut kernel at `X = (log x)/2 − 1`, a
window of level `x` once `x ≥ e²` (`xiCut_window_of_level`), this is the overlap input of
`RH.GroundExists.riemannHypothesis_of_ground_overlap`, and so gives the Riemann hypothesis
(`riemannHypothesis_of_gap`).
-/
import Vendor.Whole.Nov18.GroundStateExists
import Vendor.Whole.Nov17.KernelCut

open MeasureTheory Set Filter Topology RH.Thesis RH.Connections.NullWindow

namespace RH.OverlapGap

/-- A spectral gap `Δ` above `m` at level `x`, measured against `θ`: every window `u` of level `x` has
`m ∫ u² + Δ (∫ u² − (∫ θ u)²) ≤ W_x(u)`, where `W_x` is the Weil form at level `x` (`weilForm x`). On a window
orthogonal to `θ` it says `(m + Δ) ∫ u² ≤ W_x(u)`: with `θ` a unit ground state of eigenvalue `m`, the form is at
least `m + Δ` on the windows orthogonal to it. On the ground-state overlap route (the gap door
`riemannHypothesis_of_gap`). -/
def GapForm (x m Δ : ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ u : ℝ → ℝ, IsWindow x u → m * (∫ w, u w ^ 2) + Δ * ((∫ w, u w ^ 2) - (∫ w, θ w * u w) ^ 2) ≤ weilForm x u

/-- If the gap condition `GapForm x m Δ θ` holds with `Δ > 0`, every window `u` of level `x` has
`(∫ θ u)² ≥ ∫ u² − (W_x(u) − m ∫ u²)/Δ`: a window whose energy above `m` is small against the gap keeps an overlap
with `θ`. On the ground-state overlap route (the gap door `riemannHypothesis_of_gap`). -/
theorem overlap_sq_of_gap {x m Δ : ℝ} {θ u : ℝ → ℝ} (hg : GapForm x m Δ θ) (hΔ : 0 < Δ) (hu : IsWindow x u) :
    (∫ w, u w ^ 2) - (weilForm x u - m * ∫ w, u w ^ 2) / Δ ≤ (∫ w, θ w * u w) ^ 2 := by
  have h := hg u hu
  have h2 : (∫ w, u w ^ 2) - (∫ w, θ w * u w) ^ 2 ≤ (weilForm x u - m * ∫ w, u w ^ 2) / Δ := by
    rw [le_div_iff₀ hΔ]
    nlinarith [h]
  linarith

/-- For `x ≥ e²`, the cut kernel of `ξ` at `X = (log x)/2 − 1` (`xiCut`) is a window of level `x`. On the ground-state
overlap route (the gap door `riemannHypothesis_of_gap`). -/
theorem xiCut_window_of_level {x : ℝ} (hx : Real.exp 2 ≤ x) :
    IsWindow x (xiCut (Real.log x / 2 - 1)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hX : 0 ≤ Real.log x / 2 - 1 := by
    have := (Real.le_log_iff_exp_le hx0).mpr hx
    linarith
  have h := xiCut_isWindow hX
  rwa [show 2 * (Real.log x / 2 - 1 + 1) = Real.log x by ring, Real.exp_log hx0] at h

/-- The gap door. Take levels `x k ≥ e²` tending to infinity, one `Δ > 0` such that every ground state at the bottom
`m_k` of the form at level `x k` (`RH.GroundExists.bottom`) satisfies `GapForm (x k) m_k Δ θ`, and a `δ > 0` with
`δ² ≤ ∫ Φ_k² − (W_{x k}(Φ_k) − m_k ∫ Φ_k²)/Δ` for the cut kernel `Φ_k = xiCut ((log x k)/2 − 1)`. Then Mathlib's
`RiemannHypothesis` holds. On the ground-state overlap route: it supplies the overlap input of
`RH.GroundExists.riemannHypothesis_of_ground_overlap` from a gap at each level. -/
theorem riemannHypothesis_of_gap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (hxe : ∀ k, Real.exp 2 ≤ x k)
    (Δ δ : ℝ) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgap : ∀ k θ, IsGroundState (x k) (RH.GroundExists.bottom (x k)) θ →
      GapForm (x k) (RH.GroundExists.bottom (x k)) Δ θ)
    (hq : ∀ k, δ ^ 2 ≤ (∫ w, xiCut (Real.log (x k) / 2 - 1) w ^ 2) -
      (weilForm (x k) (xiCut (Real.log (x k) / 2 - 1)) -
        RH.GroundExists.bottom (x k) * ∫ w, xiCut (Real.log (x k) / 2 - 1) w ^ 2) / Δ) :
    _root_.RiemannHypothesis := by
  have hx1 : ∀ k, 1 < x k := fun k => lt_of_lt_of_le (by
    have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith) (hxe k)
  refine RH.GroundExists.riemannHypothesis_of_ground_overlap x hx hx1 δ hδ fun k θ hθ => ?_
  have hsq := (hq k).trans (overlap_sq_of_gap (hgap k θ hθ) hΔ (xiCut_window_of_level (hxe k)))
  have := sq_le_sq.mp hsq
  rwa [abs_of_pos hδ] at this

end RH.OverlapGap

#print axioms RH.OverlapGap.overlap_sq_of_gap
#print axioms RH.OverlapGap.riemannHypothesis_of_gap
