import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Calculus.LogDeriv
import RiemannHypothesis.WeilForm

/-!
# The archimedean weld: our kernel is the Γ-factor's log-derivative

`archKernel τ = 2·Re(logDeriv Γℝ(½ + iτ))` — the window form's archimedean
kernel is exactly (twice the real part of) the logarithmic derivative of
Mathlib's completed-zeta gamma factor `Gammaℝ s = π^(−s/2)·Γ(s/2)`,
evaluated on the critical line.

This is the first formal thread from our `weilForm` to Mathlib's ξ-machinery
(`completedRiemannZeta = Gammaℝ · ζ` up to poles): the arch term of the Weil
form is the Γ-factor's contribution to −ξ′/ξ on the line, as the classical
explicit formula demands.

## Physical reading (the disguise map)

The vacuum's archimedean payment is the ∞-place's log-derivative — the same
object at the archimedean place that `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`
(Mathlib) provides at the finite places (−ζ′/ζ = the comb's generating
series). One completed object ξ, one log-derivative, three terms: pole,
primes, Γ-factor — our `weilForm`'s three blocks.

Sweep provenance (2026-07-03): `Complex.Gammaℝ`, `Complex.digamma`,
`logDeriv_mul/comp` located by the max-depth Mathlib sweep; the composite
was confirmed absent upstream ("a short in-project derivation") — this is
that derivation.
-/

namespace RiemannHypothesis.ArchWeld

open Complex

/-- The Γℝ-factor is differentiable where `Re s > 0`. -/
lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have : (s / 2).re = (-(m : ℂ)).re := by rw [h]
    simp only [div_ofNat_re, neg_re, natCast_re] at this
    have : s.re / 2 > 0 := by positivity
    simp_all
    linarith
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop)
      (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hgamma : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s := by
    have := Complex.differentiableAt_Gamma (s / 2) h2
    exact this.comp s (by fun_prop)
  have : DifferentiableAt ℂ
      (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2)) s := hpow.mul hgamma
  exact this.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => (Gammaℝ_def z))

/-- **The log-derivative of the completed-zeta Γ-factor**:
`logDeriv Γℝ(s) = −(log π)/2 + ψ(s/2)/2` for `Re s > 0`. -/
theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(Real.log Real.pi) / 2 + digamma (s / 2) / 2 := by
  have h2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have : (s / 2).re = (-(m : ℂ)).re := by rw [h]
    simp only [div_ofNat_re, neg_re, natCast_re] at this
    have : s.re / 2 > 0 := by positivity
    simp_all
    linarith
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- logDeriv of the power factor: π^(−s/2) = exp((−s/2)·log π).
  have hpow_eq : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      = fun z : ℂ => cexp ((-z / 2) * Complex.log Real.pi) := by
    funext z
    rw [cpow_def_of_ne_zero hπ]
    ring_nf
  have hpow_logDeriv : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s
      = -(Complex.log Real.pi) / 2 := by
    rw [hpow_eq, logDeriv_apply]
    have hlin : HasDerivAt (fun z : ℂ => -z / 2 * Complex.log Real.pi)
        (-1 / 2 * Complex.log Real.pi) s := by
      simpa using (((hasDerivAt_id s).neg.div_const 2).mul_const (Complex.log Real.pi))
    rw [hlin.cexp.deriv]
    have hne : cexp (-s / 2 * Complex.log Real.pi) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  -- logDeriv of the Gamma factor via the chain rule.
  have hgamma_logDeriv : logDeriv (fun z : ℂ => Gamma (z / 2)) s
      = digamma (s / 2) / 2 := by
    have hcomp : (fun z : ℂ => Gamma (z / 2)) = Gamma ∘ (fun z : ℂ => z / 2) := rfl
    have hstep := logDeriv_comp (f := Gamma) (g := fun z : ℂ => z / 2) (x := s)
      (Complex.differentiableAt_Gamma _ h2) (by fun_prop)
    rw [hcomp, hstep, ← Complex.digamma_def]
    have hderiv : deriv (fun z : ℂ => z / 2) s = 1 / 2 := by
      simp
    rw [hderiv]
    ring
  -- Assemble via logDeriv_mul.
  have hGne : Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero h2
  have hPne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero hπ]
    exact Complex.exp_ne_zero _
  have hGdiff : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma _ h2).comp s (by fun_prop)
  have hPdiff : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hπ)
  have hfun : Gammaℝ = fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) :=
    funext Gammaℝ_def
  rw [hfun, logDeriv_mul s hPne hGne hPdiff hGdiff, hpow_logDeriv, hgamma_logDeriv]
  have hlog : Complex.log Real.pi = (Real.log Real.pi : ℂ) := by
    rw [Complex.ofReal_log Real.pi_pos.le]
  rw [hlog]

/-- **THE ARCH WELD**: the window form's archimedean kernel is twice the
real part of the Γ-factor's log-derivative on the critical line —
`archKernel τ = 2·Re(logDeriv Γℝ(½ + iτ))`. -/
theorem archKernel_eq_two_re_logDeriv_Gammaℝ (τ : ℝ) :
    archKernel τ = 2 * (logDeriv Gammaℝ (1 / 2 + τ * I)).re := by
  have hre : (0 : ℝ) < (1 / 2 + (τ : ℂ) * I).re := by
    simp [Complex.add_re, Complex.mul_re]
  rw [logDeriv_Gammaℝ hre]
  have harg : (1 / 2 + (τ : ℂ) * I) / 2 = 1 / 4 + (τ : ℂ) / 2 * I := by ring
  rw [harg]
  unfold archKernel
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
  ring_nf

end RiemannHypothesis.ArchWeld
