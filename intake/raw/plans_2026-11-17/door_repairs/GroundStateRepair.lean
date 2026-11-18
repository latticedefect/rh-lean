/-
The ground-state doors of the Connes–van Suijlekom route with a prefactor that may vary with the point, in front of the
transform of the ground state (`ftOn01` on `[0, 1]`, or the Toeplitz polynomial at `e^(iσt)`): any function `c k`
holomorphic and zero-free on the door's domain, the zeros of the product still those of the transform. The sealed doors
carry the same prefactor under their original names; these are the same statements under `_cfun` names.
`RH.ConnesVSQuad.GroundLimit`: `riemannHypothesis_of_weil_ground_states_limit`, `_envelope` (the half plane).
`RH.ConnesVSQuad.Wire`: `riemannHypothesis_of_specialQ_ground_states`, `riemannHypothesis_of_weil_ground_states`,
`rh_of_toeplitz_ground_states` (the whole plane).
`RH.ConnesVSQuad.QiGround`: `riemannHypothesis_of_specialQ_ground_states_limit`, `riemannHypothesis_of_weilK_ground_states_limit`.
-/
import Vendor.Whole.Nov12.GroundStateDoor
import Vendor.Whole.Nov12.QiGroundStateDoor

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

namespace RH.ConnesVSQuad.Wire

open MeasureTheory Filter Topology Matrix RH.ConnesVS
open scoped ArithmeticFunction ComplexOrder

/-- Mathlib's `RiemannHypothesis` follows from real kernels `q k` of the special form with truncations bounded below by
`lam k` (H1), a gap `δ k > 0` above `lam k` on the vectors orthogonal to `ξ k` (H2) and even unit trial vectors close to
`ξ k` with energy below `lam k + ε` (H3), `ξ k` even and the Fourier coefficients of `g k` on `(0, 1]`, provided
`c k z · ĝ_k(σ_k z)` (`ĝ = ftOn01 g`, `σ k ≠ 0`, `c k` entire and zero-free) converges locally uniformly to `xiLine`.
On the Connes–van Suijlekom route: the ground states' transforms as real-rooted approximants of `Ξ`, with a prefactor
allowed to vary with `z`. -/
theorem riemannHypothesis_of_specialQ_ground_states_cfun (q : ℕ → ℤ → ℤ → ℝ) (a b : ℕ → ℤ → ℝ)
    (hq : ∀ k, SpecialQ (q k) (a k) (b k)) (lam δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1))) (ξ : ℕ → ℤ → ℝ)
    (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H1 : ∀ k (N : ℕ) (v : Idx N → ℝ), lam k * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lam k + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (q k) N *ᵥ u < lam k + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ) (hcd : ∀ k, Differentiable ℂ (c k))
    (hc : ∀ k z, c k z ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hconv : TendstoLocallyUniformly (fun k z => c k z * ftOn01 (g k) ((σ k : ℂ) * z))
      RH.ConnectLeeYang.xiLine atTop) :
    _root_.RiemannHypothesis := by
  refine RH.ConnectLeeYang.rh_iff_realRooted_approximants.mpr
    ⟨fun k z => c k z * ftOn01 (g k) ((σ k : ℂ) * z), fun k => ?_, fun k z hz => ?_, hconv⟩
  · exact (hcd k).mul ((differentiable_ftOn01 (hg k)).comp (differentiable_id.const_mul _))
  · have h0 := (mul_eq_zero.mp hz).resolve_left (hc k z)
    have him := RH.ConnesVSQuad.theorem_6_1_L2 (hq k) (lam k) (δ k) (hδ k) (g k) (hg k) (ξ k) (hcoef k)
      (H1 k) (H2 k) (H3 k) (hev k) _ h0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    exact (mul_eq_zero.mp him).resolve_left (hσ k)

/-- Mathlib's `RiemannHypothesis` follows from levels `x k > 1` at which the Weil matrix `qWeil (x k)` has a gap
`δ k > 0` above `lamStar (x k)` on the vectors orthogonal to `ξ k` (H2) and even unit trial vectors close to `ξ k` with
energy below `lamStar (x k) + ε` (H3), `ξ k` even and the Fourier coefficients of `g k` on `(0, 1]`, provided
`c k z · ĝ_k(σ_k z)` (`ĝ = ftOn01 g`, `σ k ≠ 0`, `c k` entire and zero-free) converges locally uniformly to `xiLine`.
On the Connes–van Suijlekom route: the Weil matrix's ground states as real-rooted approximants of `Ξ`, with a prefactor
allowed to vary with `z`. -/
theorem riemannHypothesis_of_weil_ground_states_cfun (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeil (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeil (x k)) N *ᵥ u < lamStar (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ) (hcd : ∀ k, Differentiable ℂ (c k))
    (hc : ∀ k z, c k z ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hconv : TendstoLocallyUniformly (fun k z => c k z * ftOn01 (g k) ((σ k : ℂ) * z))
      RH.ConnectLeeYang.xiLine atTop) :
    _root_.RiemannHypothesis := by
  refine RH.ConnectLeeYang.rh_iff_realRooted_approximants.mpr
    ⟨fun k z => c k z * ftOn01 (g k) ((σ k : ℂ) * z), fun k => ?_, fun k z hz => ?_, hconv⟩
  · exact (hcd k).mul ((differentiable_ftOn01 (hg k)).comp (differentiable_id.const_mul _))
  · have h0 := (mul_eq_zero.mp hz).resolve_left (hc k z)
    have hξ := RH.ConnesVSQuad.summable_sq_of_fourierCoeffOn (g k) (hg k) (ξ k) (hcoef k)
    have hU := RH.ConnesVSQuad.hU_of_ne_zero (ξ k) hξ (RH.ConnesVSQuad.ne_zero_of_H3 (ξ k) (H3 k))
    have him : ((σ k : ℂ) * z).im = 0 := by
      by_contra hne
      have hz2 : ∀ j : ℤ, (σ k : ℂ) * z ≠ 2 * Real.pi * j := fun j h => hne (by rw [h]; simp)
      rw [RH.ConnesVSQuad.ftOn01_eq_ftl2 (g k) (hg k) (ξ k) (hcoef k) _ hz2] at h0
      exact hne (RH.ConnesVSQuad.theorem_6_1_weil (hx k) (δ k) (hδ k) (ξ k) hξ (H2 k) (H3 k) (hev k) hU _ h0)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    exact (mul_eq_zero.mp him).resolve_left (hσ k)

/-- Mathlib's `RiemannHypothesis` follows from Hermitian Toeplitz matrices `T_k = toep (n k) (sym k)` and shifts `lam k`
with `T_k − lam k · 1` positive semidefinite and its kernel the line through `ξ k ≠ 0`, provided
`c k t · P_k(e^{iσ_k t})` (`P_k(z) = Σ_j ξ_k j z^j`, `σ k > 0`, `c k` entire and zero-free) converges locally uniformly to
`xiLine`. On the Connes–van Suijlekom route: Toeplitz ground states as real-rooted approximants of `Ξ`, with a prefactor
allowed to vary with `t`. -/
theorem rh_of_toeplitz_ground_states_cfun (n : ℕ → ℕ) (sym : ℕ → ℤ → ℂ) (lam : ℕ → ℂ)
    (hT : ∀ k, (toep (n k) (sym k) - lam k • (1 : Matrix (Fin (n k + 1)) (Fin (n k + 1)) ℂ)).PosSemidef)
    (ξ : ∀ k, Fin (n k + 1) → ℂ)
    (hξ : ∀ k, (toep (n k) (sym k) - lam k • (1 : Matrix (Fin (n k + 1)) (Fin (n k + 1)) ℂ)) *ᵥ ξ k = 0)
    (hξ0 : ∀ k, ξ k ≠ 0)
    (hker : ∀ k v, (toep (n k) (sym k) - lam k • (1 : Matrix (Fin (n k + 1)) (Fin (n k + 1)) ℂ)) *ᵥ v = 0 →
      ∃ a : ℂ, v = a • ξ k)
    (c : ℕ → ℂ → ℂ) (hcd : ∀ k, Differentiable ℂ (c k)) (hc : ∀ k t, c k t ≠ 0)
    (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k)
    (hconv : TendstoLocallyUniformly
      (fun k t => c k t * ∑ j : Fin (n k + 1), ξ k j * (Complex.exp (Complex.I * (σ k : ℂ) * t)) ^ (j : ℕ))
      RH.ConnectLeeYang.xiLine atTop) :
    _root_.RiemannHypothesis := by
  refine RH.ConnectLeeYang.rh_iff_realRooted_approximants.mpr
    ⟨fun k t => c k t * ∑ j : Fin (n k + 1), ξ k j * (Complex.exp (Complex.I * (σ k : ℂ) * t)) ^ (j : ℕ),
      fun k => (hcd k).mul (by fun_prop), fun k t ht => ?_, hconv⟩
  have h0 := (mul_eq_zero.mp ht).resolve_left (hc k t)
  have h1 := RH.ConnesVSQuad.ground_state_roots_on_circle (sym k) (lam k) (hT k) (ξ k) (hξ k) (hξ0 k) (hker k) _ h0
  rw [Complex.norm_exp, Real.exp_eq_one_iff] at h1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_zero, zero_sub, mul_zero, zero_add, neg_eq_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (hσ k).ne'

end RH.ConnesVSQuad.Wire

namespace RH.ConnesVSQuad.QiGround

open MeasureTheory Filter Topology Matrix RH.ConnesVS
open scoped ArithmeticFunction ComplexOrder

/-- The general-limit door for special-form kernels (H1, H2, H3, even ground states with coefficients of `g k` on
`(0, 1]`) with `c k s · ĝ_k(σ_k · (−i (s − ½)))` (`c k` holomorphic and zero-free on `Re s > ½`, `σ k ≠ 0`) converging
locally uniformly on `Re s > ½` to an analytic `L` with `L 2 ≠ 0` that vanishes at every zero of `ζ` there with `s ≠ 1`.
On the Connes–van Suijlekom route, for any special-form kernel, the `ℚ(i)` Weil matrix among them: a prefactor allowed to
vary with `s`. -/
theorem riemannHypothesis_of_specialQ_ground_states_limit_cfun (q : ℕ → ℤ → ℤ → ℝ) (a b : ℕ → ℤ → ℝ)
    (hq : ∀ k, SpecialQ (q k) (a k) (b k)) (lam δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1))) (ξ : ℕ → ℤ → ℝ)
    (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H1 : ∀ k (N : ℕ) (v : Idx N → ℝ), lam k * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lam k + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (q k) N *ᵥ u < lam k + ε)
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
    have him := RH.ConnesVSQuad.theorem_6_1_L2 (hq k) (lam k) (δ k) (hδ k) (g k) (hg k) (ξ k) (hcoef k)
      (H1 k) (H2 k) (H3 k) (hev k) _ h0
    have hre : (0 : ℝ) < s.re - 1 / 2 := by linarith [show (1 : ℝ) / 2 < s.re from hs]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_im] at him
    have : σ k * (s.re - 1 / 2) = 0 := by nlinarith [him]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hσ k h1
    · linarith

/-- Levels `x k > 1` at which the `ℚ(i)` Weil matrix `qWeilK (x k)` has a gap `δ k > 0` above `lamStarK (x k)` on the
vectors orthogonal to `ξ k` (H2) and even unit trial vectors close to `ξ k` with energy below `lamStarK (x k) + ε` (H3),
`ξ k` even and the coefficients of `g k` on `(0, 1]`, with `c k s · ĝ_k(σ_k · (−i (s − ½)))` (`c k` holomorphic and
zero-free on `Re s > ½`, `σ k ≠ 0`) converging locally uniformly on `Re s > ½` to an analytic `L` with `L 2 ≠ 0` that
vanishes at every zero of `ζ` there with `s ≠ 1`, give Mathlib's `RiemannHypothesis`. On the `ℚ(i)` route: the
ground-state door with a prefactor allowed to vary with `s`. -/
theorem riemannHypothesis_of_weilK_ground_states_limit_cfun (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStarK (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeilK (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeilK (x k)) N *ᵥ u < lamStarK (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ)
    (hcd : ∀ k, DifferentiableOn ℂ (c k) {s : ℂ | 1 / 2 < s.re})
    (hc : ∀ k s, 1 / 2 < s.re → c k s ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn
      (fun k s => c k s * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2)))) L atTop {s : ℂ | 1 / 2 < s.re}) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_specialQ_ground_states_limit_cfun (fun k => qWeilK (x k))
    (fun k n => deriv (psiWeilK (x k)) n) (fun k n => psiWeilK (x k) n) (fun k => specialQ_qWeilK (hx k))
    (fun k => lamStarK (x k)) δ hδ g hg ξ hcoef (fun k => H1_weilK (hx k)) H2 H3 hev c hcd hc σ hσ L hL hL2 hLζ hconv

end RH.ConnesVSQuad.QiGround

#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_limit_cfun
#print axioms RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope_cfun
#print axioms RH.ConnesVSQuad.Wire.riemannHypothesis_of_specialQ_ground_states_cfun
#print axioms RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states_cfun
#print axioms RH.ConnesVSQuad.Wire.rh_of_toeplitz_ground_states_cfun
#print axioms RH.ConnesVSQuad.QiGround.riemannHypothesis_of_specialQ_ground_states_limit_cfun
#print axioms RH.ConnesVSQuad.QiGround.riemannHypothesis_of_weilK_ground_states_limit_cfun
