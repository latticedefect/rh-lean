-- VENDORED from intake/raw/plans_2026-11-12/ground_state_door/GroundStateDoor.lean@5f8563600 (whole file, sealed as it is; source sha256 15673051ff1150a70ce267eeac0cd6480587505f7e286d4cd6853145bbf5c13c): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. Applies the sealed `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` and the intake
-- `RH.ConnesVSQuad.theorem_6_1_weil`, `ftOn01_eq_ftl2`, `hU_of_ne_zero`, `ne_zero_of_H3`, `summable_sq_of_fourierCoeffOn`,
-- `RH.ConnesVSQuad.Wire.differentiable_ftOn01` (modules `WireConnes` and its imports in `.lake/intake_build/`).
import Vendor.Whole.Nov10.WireConnes
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable

/-!
# The ground-state door with a general limit

The intake door `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states` asks the ground states' transforms to converge
to `xiLine`. Measured (`compute/receipts/2026-11-12_door_ground_states`, `breathing_ladder_2`), the transforms approach `Ξ` times
a smooth envelope that is not constant. This door asks only that they converge, on `Re s > 1/2` in the variable
`s = 1/2 + i t`, to some analytic `L` with `L 2 ≠ 0` that vanishes at every zero of `ζ` there; Theorem 6.1 makes each
ground state's transform zero-free off the real line, and the sealed Hurwitz door closes.
-/

namespace RH.ConnesVSQuad.GroundLimit

open MeasureTheory Filter Topology Matrix RH.ConnesVS
open scoped ArithmeticFunction ComplexOrder

/-- Under H2 and H3 at level `x > 1`, every zero of the transform `ftOn01 g` of the ground state is real. This is
Theorem 6.1 (`RH.ConnesVSQuad.theorem_6_1_weil`) read through `ftOn01_eq_ftl2`; on the route of the Connes–van Suijlekom
door it is the step that makes the ground states' transforms admissible approximants. -/
theorem ftOn01_zero_real {x : ℝ} (hx : 1 < x) (δ : ℝ) (hδ : 0 < δ) (g : ℝ → ℂ)
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) (ξ : ℤ → ℝ)
    (hcoef : ∀ j, fourierCoeffOn zero_lt_one g j = ξ j)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lamStar x + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeil x) N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeil x) N *ᵥ u < lamStar x + ε)
    (hev : ∀ j, ξ (-j) = ξ j) (w : ℂ) (h0 : ftOn01 g w = 0) : w.im = 0 := by
  have hξ := RH.ConnesVSQuad.summable_sq_of_fourierCoeffOn g hg ξ hcoef
  have hU := RH.ConnesVSQuad.hU_of_ne_zero ξ hξ (RH.ConnesVSQuad.ne_zero_of_H3 ξ H3)
  by_contra hne
  have hz2 : ∀ j : ℤ, w ≠ 2 * Real.pi * j := fun j h => hne (by rw [h]; simp)
  rw [RH.ConnesVSQuad.ftOn01_eq_ftl2 g hg ξ hcoef _ hz2] at h0
  exact hne (RH.ConnesVSQuad.theorem_6_1_weil hx δ hδ ξ hξ H2 H3 hev hU _ h0)

/-- Mathlib's `RiemannHypothesis` follows from a sequence of levels `x k > 1` at which the Weil matrix `qWeil (x k)` has a gap
`δ k > 0` above `lamStar (x k)` on the vectors orthogonal to the ground state `ξ k` (H2) and even unit trial vectors close to
`ξ k` with energy below `lamStar (x k) + ε` (H3), `ξ k` even and the Fourier coefficients of `g k` on `(0, 1]`, provided
`c k s · ĝ_k(σ_k · (−i (s − 1/2)))` (`c k` differentiable and zero-free on `Re s > 1/2`, `σ k ≠ 0`, `ĝ = ftOn01 g`) converges locally uniformly on `Re s > 1/2` to an
analytic `L` with `L 2 ≠ 0` that vanishes at every zero of `ζ` with `Re s > 1/2`, `s ≠ 1`. On the Connes–van Suijlekom route
this replaces convergence to `Ξ` by convergence to any such limit, the shape `Ξ` times an envelope that the ground states show. -/
theorem riemannHypothesis_of_weil_ground_states_limit (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeil (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeil (x k)) N *ᵥ u < lamStar (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ)
    (hcd : ∀ k, DifferentiableOn ℂ (c k) {s : ℂ | 1 / 2 < s.re})
    (hc : ∀ k s, 1 / 2 < s.re → c k s ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn
      (fun k s => c k s * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2)))) L atTop {s : ℂ | 1 / 2 < s.re}) :
    _root_.RiemannHypothesis := by
  refine RH.Hurwitz.riemannHypothesis_of_zeroFree_limit L hL hL2 hLζ
    (fun k s => c k s * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2)))) (fun k => ?_) (fun k s hs => ?_) hconv
  · exact (hcd k).mul (((RH.ConnesVSQuad.Wire.differentiable_ftOn01 (hg k)).comp
      ((differentiable_id.sub_const _).const_mul _ |>.const_mul _))).differentiableOn
  · intro h
    have h0 := (mul_eq_zero.mp h).resolve_left (hc k s hs)
    have him := ftOn01_zero_real (hx k) (δ k) (hδ k) (g k) (hg k) (ξ k) (hcoef k) (H2 k) (H3 k) (hev k) _ h0
    have hre : (0 : ℝ) < s.re - 1 / 2 := by linarith [show (1 : ℝ) / 2 < s.re from hs]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_im] at him
    have : σ k * (s.re - 1 / 2) = 0 := by nlinarith [him]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hσ k h1
    · linarith

/-- `ξ` vanishes at every zero of `ζ` with `Re s > 1/2`, `s ≠ 1`: such a zero lies in the critical strip (`ζ ≠ 0` on `Re s ≥ 1`),
so it is a nontrivial zero (`RH.Thesis.Xi.xi_zero_iff`). On the ground-state route it is why a limit `E · ξ` carries every zero
the Hurwitz door asks about. -/
theorem xi_eq_zero_of_zeta {s : ℂ} (hs : 1 / 2 < s.re) (hz : riemannZeta s = 0) : RH.Thesis.Xi.xi s = 0 := by
  refine (RH.Thesis.Xi.xi_zero_iff s).mpr ⟨hz, by linarith, ?_⟩
  by_contra h
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz

/-- `ξ(2) ≠ 0`: `2` is not in the critical strip. -/
theorem xi_two_ne_zero : RH.Thesis.Xi.xi 2 ≠ 0 := by
  intro h
  have := ((RH.Thesis.Xi.xi_zero_iff 2).mp h).2.2
  norm_num at this

/-- **The ground-state door with an envelope.** As `riemannHypothesis_of_weil_ground_states_limit`, with the limit of the ground
states' transforms of the form `E · ξ`, `E` analytic on `Re s > 1/2` and `E 2 ≠ 0`. The zero condition of the general door is
then automatic (`xi_eq_zero_of_zeta`). Under RH that condition is vacuous for a general `L`, so the general door's content is
only in which functions converge; this form states the content the data shows: the ground states approach `Ξ` times a smooth
envelope. -/
theorem riemannHypothesis_of_weil_ground_states_envelope (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeil (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeil (x k)) N *ᵥ u < lamStar (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ)
    (hcd : ∀ k, DifferentiableOn ℂ (c k) {s : ℂ | 1 / 2 < s.re})
    (hc : ∀ k s, 1 / 2 < s.re → c k s ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (E : ℂ → ℂ) (hE : AnalyticOnNhd ℂ E {s : ℂ | 1 / 2 < s.re}) (hE2 : E 2 ≠ 0)
    (hconv : TendstoLocallyUniformlyOn
      (fun k s => c k s * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2))))
      (fun s => E s * RH.Thesis.Xi.xi s) atTop {s : ℂ | 1 / 2 < s.re}) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_weil_ground_states_limit x hx δ hδ g hg ξ hcoef H2 H3 hev c hcd hc σ hσ
    (fun s => E s * RH.Thesis.Xi.xi s) ?_ ?_ ?_ hconv
  · exact hE.mul fun s _ => RH.Thesis.Xi.xi_differentiable.analyticAt s
  · exact mul_ne_zero hE2 xi_two_ne_zero
  · intro s hs _ hz
    simp [xi_eq_zero_of_zeta hs hz]

end RH.ConnesVSQuad.GroundLimit

#print axioms RH.ConnesVSQuad.GroundLimit.ftOn01_zero_real
#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_limit
#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope
