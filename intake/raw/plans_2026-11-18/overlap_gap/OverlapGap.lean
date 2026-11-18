/-
`RH.OverlapGap` — the overlap of the ground states with the cut kernel of `ξ` from a spectral gap above the bottom of
the level's form. A gap form at the bottom `m` with gap `Δ` (`GapForm`) gives, for every window `u` of the level,
`(∫ θ u)² ≥ ∫ u² − (W_x(u) − m ∫ u²)/Δ` (`overlap_sq_of_gap`); with `u` the cut kernel this is the overlap input of the
sealed `riemannHypothesis_of_ground_overlap` (`riemannHypothesis_of_gap`).
-/
import Vendor.Whole.Nov18.GroundStateExists
import Vendor.Whole.Nov17.KernelCut

open MeasureTheory Set Filter Topology RH.Thesis RH.Connections.NullWindow

namespace RH.OverlapGap

/-- **A gap above the bottom at level `x`**: for every window `u` of level `x`,
`m ∫ u² + Δ (∫ u² − (∫ θ u)²) ≤ W_x(u)`. For a unit ground state `θ` with eigenvalue `m`, this is the statement that the
form on the windows orthogonal to `θ` is at least `m + Δ`. On the null-window route: the spectral gap that forces the
ground state onto the cut kernel of `ξ`. -/
def GapForm (x m Δ : ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ u : ℝ → ℝ, IsWindow x u → m * (∫ w, u w ^ 2) + Δ * ((∫ w, u w ^ 2) - (∫ w, θ w * u w) ^ 2) ≤ weilForm x u

/-- **The overlap from the gap**: under `GapForm x m Δ θ` with `Δ > 0`, every window `u` of level `x` has
`∫ u² − (W_x(u) − m ∫ u²)/Δ ≤ (∫ θ u)²`. On the null-window route: a window of energy close to the bottom keeps an overlap
with the ground state. -/
theorem overlap_sq_of_gap {x m Δ : ℝ} {θ u : ℝ → ℝ} (hg : GapForm x m Δ θ) (hΔ : 0 < Δ) (hu : IsWindow x u) :
    (∫ w, u w ^ 2) - (weilForm x u - m * ∫ w, u w ^ 2) / Δ ≤ (∫ w, θ w * u w) ^ 2 := by
  have h := hg u hu
  have h2 : (∫ w, u w ^ 2) - (∫ w, θ w * u w) ^ 2 ≤ (weilForm x u - m * ∫ w, u w ^ 2) / Δ := by
    rw [le_div_iff₀ hΔ]
    nlinarith [h]
  linarith

/-- The cut kernel at `X = (log x)/2 − 1` is a window of level `x` when `x ≥ e²`. -/
theorem xiCut_window_of_level {x : ℝ} (hx : Real.exp 2 ≤ x) :
    IsWindow x (xiCut (Real.log x / 2 - 1)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hX : 0 ≤ Real.log x / 2 - 1 := by
    have := (Real.le_log_iff_exp_le hx0).mpr hx
    linarith
  have h := xiCut_isWindow hX
  rwa [show 2 * (Real.log x / 2 - 1 + 1) = Real.log x by ring, Real.exp_log hx0] at h

/-- **The gap door**: levels `x k ≥ e²` tending to infinity, a gap `Δ > 0` above the bottom of each level for every
ground state there, and a `δ > 0` with `δ² ≤ ∫ Φ_k² − (W_{x k}(Φ_k) − bottom(x k) ∫ Φ_k²)/Δ` for the cut kernel
`Φ_k = xiCut ((log x k)/2 − 1)`, give Mathlib's RH. On the null-window route: the sealed
`riemannHypothesis_of_ground_overlap` with its overlap from a spectral gap above the ground state, so that the route's
input is the gap at each level against the cut kernel's energy above the bottom. -/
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
