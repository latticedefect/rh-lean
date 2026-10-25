import OAI.Bridge.WeilParity
import OAI.Thesis.RHProof.ThroatMeasure

/-!
# The archimedean place, joined: the Weil archimedean term is the Riemann–Siegel phase velocity (2026-10-24)

One Γ-factor sits under every archimedean object here: `Γ(¼ + it/2)`, the factor of `Γ_ℝ(½ + it)` in Mathlib's
`completedRiemannZeta` on the critical line.
* Its **modulus**: the thesis's throat measure `|Γ(¼ + it/2)|²` (`RHProof.ThroatMeasure.throatMeasure`, Lemma A, the
  CCM archimedean measure; `Bridge.Throat` proves its Fourier side `1/√cosh` positive-definite).
* Its **phase**: the Riemann–Siegel `θ(t) = arg Γ(¼ + it/2) − (t/2) log π` (`riemannSiegelTheta`), whose `nπ`
  landmarks are the Gram points.
* Its **log-derivative**: `Re ψ(¼ + ir/2)`, the archimedean weight of the Weil distribution (`WeilParity.archWeight`).

Proved here (standard axioms on top of the thesis's definitions):
* `gammaArg_polar`: `Γ(¼ + it/2) = √(throatMeasure t) · e^{i(θ(t) + (t/2) log π)}` (modulus and phase of one object).
* **`riemannSiegelTheta_hasDerivAt`**: `θ'(t) = ½ Re ψ(¼ + it/2) − ½ log π` (`phaseVelocity`), wherever the Γ-factor is
  off the branch cut of `arg`.
* `archWeight_eq`: the Weil archimedean weight is `2θ' + log π`.
* **`archTerm_eq_phase`**: the Weil archimedean term is `(1/π) ∫ Re ĝ(r) θ'(r) dr` plus `log π · ((1/2π)∫ Re ĝ − g(0))`.
  The second term is zero by Fourier inversion at `0` (`CosineInversion`, classical, named), so
  **`weil_eq_phase`**: `W(g) = poles − primes + (1/π) ∫ Re ĝ(r) θ'(r) dr`.

So the archimedean side of the Weil form, whose even-sector positivity is what `WeilParity` leaves open, is the phase
velocity of the throat's Γ-factor: the smooth zero density `θ'(t)/π` (`N(T) = θ(T)/π + 1 + S(T)`).
-/

namespace OAI

noncomputable section
open Complex MeasureTheory

namespace Bridge.ArchimedeanJoin
open Bridge.WeilParity RHProof.ThroatMeasure

lemma quarter_eq (t : ℝ) : (1 : ℂ) / 4 + I * (t : ℂ) / 2 = 1 / 4 + ((t / 2 : ℝ) : ℂ) * I := by
  push_cast
  ring

lemma quarter_ne (t : ℝ) : ∀ m : ℕ, (1 : ℂ) / 4 + I * (t : ℂ) / 2 ≠ -(m : ℂ) := by
  intro m h
  have h' := congrArg Complex.re h
  simp [Complex.add_re, Complex.mul_re] at h'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The Γ-factor never vanishes on the critical line. -/
theorem gammaArg_ne_zero (t : ℝ) : gammaArg t ≠ 0 := Complex.Gamma_ne_zero (quarter_ne t)

/-- **Modulus and phase of one Γ-factor:** `Γ(¼ + it/2) = √(throat measure) · e^{i(θ + (t/2) log π)}`. -/
theorem gammaArg_polar (t : ℝ) :
    gammaArg t = (Real.sqrt (throatMeasure t) : ℂ) *
      Complex.exp (((riemannSiegelTheta t + t / 2 * Real.log Real.pi : ℝ) : ℂ) * I) := by
  have hsq : Real.sqrt (throatMeasure t) = ‖gammaArg t‖ := by
    rw [throatMeasure_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have harg : riemannSiegelTheta t + t / 2 * Real.log Real.pi = Complex.arg (gammaArg t) := by
    rw [riemannSiegelTheta_real]
    ring
  rw [hsq, harg]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- The Γ-factor's derivative along the critical line. -/
theorem gammaArg_hasDerivAt (t : ℝ) :
    HasDerivAt gammaArg (deriv Complex.Gamma ((1 : ℂ) / 4 + I * (t : ℂ) / 2) * (I / 2)) t := by
  have ha : HasDerivAt (fun z : ℂ => (1 : ℂ) / 4 + I * z / 2) (I / 2) (t : ℂ) := by
    have h := (((hasDerivAt_id (t : ℂ)).const_mul I).div_const 2).const_add ((1 : ℂ) / 4)
    simpa using h
  have hg := (Complex.differentiableAt_Gamma _ (quarter_ne t)).hasDerivAt
  exact (hg.comp (t : ℂ) ha).comp_ofReal

/-- The Riemann–Siegel phase velocity `θ'(t) = ½ Re ψ(¼ + it/2) − ½ log π`. -/
def phaseVelocity (r : ℝ) : ℝ := archWeight r / 2 - Real.log Real.pi / 2

/-- **`θ'(t) = ½ Re ψ(¼ + it/2) − ½ log π`**, wherever `Γ(¼ + it/2)` is off the branch cut of `arg`. -/
theorem riemannSiegelTheta_hasDerivAt {t : ℝ} (hs : gammaArg t ∈ slitPlane) :
    HasDerivAt riemannSiegelTheta (phaseVelocity t) t := by
  have hlog := (gammaArg_hasDerivAt t).clog_real hs
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have hlin : HasDerivAt (fun t : ℝ => t / 2 * Real.log Real.pi) (Real.log Real.pi / 2) t := by
    have h := (hasDerivAt_id t).mul_const (Real.log Real.pi / 2)
    have he : (fun x : ℝ => id x * (Real.log Real.pi / 2)) = fun t => t / 2 * Real.log Real.pi := by
      funext x; simp only [id]; ring
    rw [he, one_mul] at h
    exact h
  have h := him.sub hlin
  have hfun : riemannSiegelTheta =
      fun t => (Complex.imCLM ∘ fun t => Complex.log (gammaArg t)) t - t / 2 * Real.log Real.pi := by
    funext t
    simp [riemannSiegelTheta, Complex.log_im]
  rw [hfun]
  convert h using 1
  have key : ∀ D G : ℂ, (D / G).re / 2 = (D * (I / 2) / G).im := by
    intro D G
    rw [show D * (I / 2) / G = (D / G) * I * ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im]
    ring
  unfold phaseVelocity archWeight digammaC
  rw [← quarter_eq, Complex.imCLM_apply, ← key]
  rfl

/-- The Weil archimedean weight is `2θ' + log π`. -/
theorem archWeight_eq (r : ℝ) : archWeight r = 2 * phaseVelocity r + Real.log Real.pi := by
  unfold phaseVelocity
  ring

/-- **The Weil archimedean term through the Riemann–Siegel phase.** -/
theorem archTerm_eq_phase (g : ℝ → ℝ) (hC : Integrable (cosTransform g))
    (hCθ : Integrable fun r => cosTransform g r * phaseVelocity r) :
    archTerm g = (1 / Real.pi) * (∫ r, cosTransform g r * phaseVelocity r) +
      Real.log Real.pi * ((1 / (2 * Real.pi)) * (∫ r, cosTransform g r) - g 0) := by
  unfold archTerm
  have hsplit : (fun r => cosTransform g r * archWeight r) =
      fun r => 2 * (cosTransform g r * phaseVelocity r) + Real.log Real.pi * cosTransform g r := by
    funext r
    rw [archWeight_eq]
    ring
  rw [hsplit, integral_add (hCθ.const_mul 2) (hC.const_mul _), integral_const_mul, integral_const_mul]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Fourier inversion at `0` for the cosine transform: `(1/2π) ∫ Re ĝ = g(0)` (classical; true for `g ∈ C_c^∞`, whose
even part has `g(0)`; named). -/
def CosineInversion (g : ℝ → ℝ) : Prop := (1 / (2 * Real.pi)) * (∫ r, cosTransform g r) = g 0

/-- **`W(g) = poles − primes + (1/π) ∫ Re ĝ(r) θ'(r) dr`**: the archimedean side of the Weil form is the
Riemann–Siegel phase velocity. -/
theorem weil_eq_phase (g : ℝ → ℝ) (hC : Integrable (cosTransform g))
    (hCθ : Integrable fun r => cosTransform g r * phaseVelocity r) (hinv : CosineInversion g) :
    weil g = poleTerm g - primeTerm g + (1 / Real.pi) * (∫ r, cosTransform g r * phaseVelocity r) := by
  unfold weil
  rw [archTerm_eq_phase g hC hCθ, hinv, sub_self, mul_zero, add_zero]

end Bridge.ArchimedeanJoin

end

end OAI

#print axioms OAI.Bridge.ArchimedeanJoin.gammaArg_polar
#print axioms OAI.Bridge.ArchimedeanJoin.riemannSiegelTheta_hasDerivAt
#print axioms OAI.Bridge.ArchimedeanJoin.archTerm_eq_phase
#print axioms OAI.Bridge.ArchimedeanJoin.weil_eq_phase
