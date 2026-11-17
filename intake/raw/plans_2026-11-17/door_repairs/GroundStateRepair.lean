/-
`RH.ConnesVSQuad.GroundLimit` (repair) — the ground-state doors of the Connes–van Suijlekom route with a prefactor that
may depend on `s`. The sealed `riemannHypothesis_of_weil_ground_states_limit` and `_envelope` put a constant `c k` in
front of the transform `ftOn01` of the ground state on `[0, 1]`. Here the prefactor is any function `c k` analytic and
zero-free on `Re s > ½`; the proof is the sealed one, with the zeros of the product still those of `ftOn01`.
-/
import Vendor.Whole.Nov12.GroundStateDoor

namespace RH.ConnesVSQuad.GroundLimit

open MeasureTheory Filter Topology Matrix RH.ConnesVS
open scoped ArithmeticFunction ComplexOrder

/-- Mathlib's `RiemannHypothesis` follows from levels `x k > 1` at which the Weil matrix `qWeil (x k)` has a gap `δ k > 0`
above `lamStar (x k)` on the vectors orthogonal to the ground state `ξ k` (H2) and even unit trial vectors close to `ξ k`
with energy below `lamStar (x k) + ε` (H3), `ξ k` even and the Fourier coefficients of `g k` on `(0, 1]`, provided
`c k s · ĝ_k(σ_k · (−i (s − ½)))` (`ĝ = ftOn01 g`, `σ k ≠ 0`, `c k` analytic and zero-free on `Re s > ½`) converges
locally uniformly on `Re s > ½` to an analytic `L` with `L 2 ≠ 0` that vanishes at every zero of `ζ` there with
`s ≠ 1`. On the Connes–van Suijlekom route: the ground states' transforms as admissible approximants, with a prefactor
allowed to vary with `s`. -/
theorem riemannHypothesis_of_weil_ground_states_limit_cfun (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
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

/-- The same with the limit `E · ξ`, `E` analytic on `Re s > ½` with `E 2 ≠ 0`: under H2, H3 and even ground states,
convergence of `c k s · ĝ_k(σ_k · (−i (s − ½)))` to `E · ξ` locally uniformly on `Re s > ½`, with `c k` analytic and
zero-free there, gives Mathlib's `RiemannHypothesis`. On the Connes–van Suijlekom route: `ξ` times an envelope as the
limit, with a prefactor allowed to vary with `s`. -/
theorem riemannHypothesis_of_weil_ground_states_envelope_cfun (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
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
  refine riemannHypothesis_of_weil_ground_states_limit_cfun x hx δ hδ g hg ξ hcoef H2 H3 hev c hcd hc σ hσ
    (fun s => E s * RH.Thesis.Xi.xi s) ?_ ?_ ?_ hconv
  · exact hE.mul fun s _ => RH.Thesis.Xi.xi_differentiable.analyticAt s
  · exact mul_ne_zero hE2 xi_two_ne_zero
  · intro s hs _ hz
    simp [xi_eq_zero_of_zeta hs hz]

end RH.ConnesVSQuad.GroundLimit

#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_limit_cfun
#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope_cfun
