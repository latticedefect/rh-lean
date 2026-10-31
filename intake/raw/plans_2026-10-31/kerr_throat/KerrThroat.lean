import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The archimedean place as one Γ-factor: throat modulus, Riemann–Siegel phase, Weil kernel (2026-10-31)

Tom (2026-07-01, thesis `sage/57_myers_perry_oblate_prolate_wick.sage`): the Kerr cell's angular operator is
oblate spheroidal; Connes's prolate operator (CCM 2024, on `L²(|Γ(¼ + is/2)|² ds)`, the throat measure) is its Wick
rotation `c² → −c²`. Here the archimedean factor under all of it, `Γ(¼ + iτ/2)`, is tied to the repository's own
`RH.Thesis.archKernel` (the frozen `Def_RH_Thesis_WeilForm`):
* `gammaFactor_polar`: `Γ(¼ + iτ/2) = √(throat τ) · e^{i(θ(τ) + (τ/2) log π)}` (modulus = throat, phase = θ);
* `rsTheta_hasDerivAt`: `θ'(τ) = archKernel τ / 2` (off the branch cut of `arg`), so the archimedean term of
  `weilForm` is `(2/π)∫₀^∞ ĝ² θ'`, the throat factor's phase velocity.
Ported from `intake/raw/openai_bridge/lean/OAI/Bridge/ArchimedeanJoin.lean` onto the frozen definitions; checked
through the Lean LSP (`lean_run_code`) at the pin: both `[propext, Classical.choice, Quot.sound]`. Not built (intake).
-/

open Complex

namespace RH.Thesis.Kerr

/-- The archimedean Γ-factor on the critical line, `Γ(¼ + iτ/2)`. -/
noncomputable def gammaFactor (t : ℝ) : ℂ := Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)

/-- The throat measure `|Γ(¼ + iτ/2)|²` (CCM 2024's archimedean measure). -/
noncomputable def throat (t : ℝ) : ℝ := Complex.normSq (gammaFactor t)

/-- The Riemann–Siegel phase `θ(t) = arg Γ(¼ + it/2) − (t/2) log π`. -/
noncomputable def rsTheta (t : ℝ) : ℝ := Complex.arg (gammaFactor t) - t / 2 * Real.log Real.pi

lemma quarter_ne (t : ℝ) : ∀ m : ℕ, (1 / 4 + (t : ℂ) / 2 * I : ℂ) ≠ -(m : ℂ) := by
  intro m h
  have h' := congrArg Complex.re h
  simp at h'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma gammaFactor_hasDerivAt (t : ℝ) :
    HasDerivAt gammaFactor (deriv Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) * (I / 2)) t := by
  have ha : HasDerivAt (fun z : ℂ => (1 : ℂ) / 4 + z / 2 * I) (1 / 2 * I) (t : ℂ) := by
    simpa using (((hasDerivAt_id (t : ℂ)).div_const 2).mul_const I).const_add ((1 : ℂ) / 4)
  have hg := (Complex.differentiableAt_Gamma _ (quarter_ne t)).hasDerivAt
  exact ((hg.comp (t : ℂ) ha).comp_ofReal).congr_deriv (by ring)

/-- **Modulus and phase of the throat's Γ-factor**: `Γ(¼ + it/2) = √(throat t) · e^{i(θ(t) + (t/2) log π)}`. -/
theorem gammaFactor_polar (t : ℝ) :
    gammaFactor t = (Real.sqrt (throat t) : ℂ) *
      Complex.exp (((rsTheta t + t / 2 * Real.log Real.pi : ℝ) : ℂ) * I) := by
  have hsq : Real.sqrt (throat t) = ‖gammaFactor t‖ := by
    rw [throat, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have harg : rsTheta t + t / 2 * Real.log Real.pi = Complex.arg (gammaFactor t) := by
    unfold rsTheta; ring
  rw [hsq, harg]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- **The Weil archimedean kernel is twice the Riemann–Siegel phase velocity**: `θ' = archKernel / 2`. -/
theorem rsTheta_hasDerivAt {t : ℝ} (hs : gammaFactor t ∈ slitPlane) :
    HasDerivAt rsTheta (archKernel t / 2) t := by
  have hlog := (gammaFactor_hasDerivAt t).clog_real hs
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have hlin : HasDerivAt (fun t : ℝ => t / 2 * Real.log Real.pi) (Real.log Real.pi / 2) t :=
    (((hasDerivAt_id t).div_const 2).mul_const (Real.log Real.pi)).congr_deriv (by ring)
  have h := him.sub hlin
  have hfun : rsTheta =
      (Complex.imCLM ∘ fun t => Complex.log (gammaFactor t)) - fun t => t / 2 * Real.log Real.pi := by
    funext t
    simp [rsTheta, Complex.log_im]
  have hval : (Complex.imCLM (deriv Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) * (I / 2) / gammaFactor t)
      - Real.log Real.pi / 2) = archKernel t / 2 := by
    have key : ∀ D G : ℂ, (D * (I / 2) / G).im = (D / G).re / 2 := by
      intro D G
      rw [show D * (I / 2) / G = (D / G) * I * ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
        Complex.I_im]
      ring
    rw [Complex.imCLM_apply, key]
    unfold archKernel gammaFactor
    rw [Complex.digamma_def]
    simp only [logDeriv_apply]
    ring
  rw [hfun, ← hval]
  exact h

end RH.Thesis.Kerr
