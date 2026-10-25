import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The σ-curvature identities (the multiplicative MLDE, layer 1)

Receipt 95's archimedean kernel factors through the pole leg:
`K_σ(u) = (e^{-σu} + e^{-(1-σ)u})/2 = e^{-u/2}·cosh((σ-½)u)`,
and satisfies the second-order law `∂²K/∂σ² = u²·K` at EVERY σ — the
one-variable avatar of the Fischer adjoint pair (r²· ⊣ Δ) that the
packing library's `R2AdjointFixed` proves on harmonic polynomials
(load-bearing for `Dim24.MainTheorem`). The comb weights obey the
discrete companion with `(log n)²` in place of `u²` — the curvature
strengthening of `BackwardChain.comb_weight_eq_iff`'s AM–GM minimum.

Together these are the closed-form generator layer of the curvature
decomposition `qmin''(½) = vᵀ(POLE'' + ARCH'' − 2·COMB'')v`
(design verdict 2026-07-03; instrument: script 155).
-/

namespace ClassicalRH.Confluence.SigmaCurvature

open Real

/-- The σ-family archimedean kernel of receipt 95:
    `K_σ(u) = (e^{-σu} + e^{-(1-σ)u})/2`. -/
noncomputable def sigmaKernel (u : ℝ) (σ : ℝ) : ℝ :=
    (Real.exp (-σ * u) + Real.exp (-(1 - σ) * u)) / 2

/-- Linear-derivative building block: `t ↦ -t * u` has derivative `-u`. -/
private theorem hasDerivAt_negMulConst (u s : ℝ) : HasDerivAt (fun t : ℝ => -t * u) (-u) s := by
  simpa using (hasDerivAt_neg' s).mul_const u

/-- Linear-derivative building block: `t ↦ -(1 - t) * u` has derivative `u`. -/
private theorem hasDerivAt_negOneSubMulConst (u s : ℝ) :
    HasDerivAt (fun t : ℝ => -(1 - t) * u) u s := by
  have hfun : (fun t : ℝ => -(1 - t) * u) = fun t : ℝ => (t - 1) * u := funext fun t => by ring
  rw [hfun]
  simpa using ((hasDerivAt_id' s).sub_const (1 : ℝ)).mul_const u

private theorem hasDerivAt_sigmaKernel (u s : ℝ) :
    HasDerivAt (sigmaKernel u)
      ((Real.exp (-s * u) * (-u) + Real.exp (-(1 - s) * u) * u) / 2) s := by
  have e1 := hasDerivAt_negMulConst u s
  have e2 := hasDerivAt_negOneSubMulConst u s
  have hsum := (e1.exp).add (e2.exp)
  exact hsum.div_const 2

/-- **The kernel's σ-curvature law**: `∂²K/∂σ² = u² · K` at every σ —
    the (r²· ⊣ Δ) raising/lowering pair in one variable. The reflection
    symmetry σ ↔ 1−σ gives `∂K/∂σ = 0` at σ = ½ as the special case. -/
theorem sigma_kernel_second_deriv (u : ℝ) (σ : ℝ) :
    deriv (deriv (sigmaKernel u)) σ = u ^ 2 * sigmaKernel u σ := by
  have hderiv_eq : deriv (sigmaKernel u) =
      fun s : ℝ => (Real.exp (-s * u) * (-u) + Real.exp (-(1 - s) * u) * u) / 2 :=
    funext fun s => (hasDerivAt_sigmaKernel u s).deriv
  rw [hderiv_eq]
  have e1 := hasDerivAt_negMulConst u σ
  have e2 := hasDerivAt_negOneSubMulConst u σ
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t * u) * (-u))
      (Real.exp (-σ * u) * (-u) * (-u)) σ :=
    e1.exp.mul_const (-u)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(1 - t) * u) * u)
      (Real.exp (-(1 - σ) * u) * u * u) σ :=
    e2.exp.mul_const u
  have hsum2 := (h1.add h2).div_const 2
  have heq : (Real.exp (-σ * u) * (-u) * (-u) + Real.exp (-(1 - σ) * u) * u * u) / 2
      = u ^ 2 * sigmaKernel u σ := by
    unfold sigmaKernel; ring
  rw [heq] at hsum2
  exact hsum2.deriv

/-- Linear-derivative building block: `t ↦ c * -t` has derivative `-c`. -/
private theorem hasDerivAt_logMulNeg (c s : ℝ) : HasDerivAt (fun t : ℝ => c * -t) (-c) s := by
  simpa using (hasDerivAt_neg' s).const_mul c

/-- Linear-derivative building block: `t ↦ c * (t - 1)` has derivative `c`. -/
private theorem hasDerivAt_logMulSubOne (c s : ℝ) :
    HasDerivAt (fun t : ℝ => c * (t - 1)) c s := by
  simpa using ((hasDerivAt_id' s).sub_const (1 : ℝ)).const_mul c

/-- **The comb weight's σ-curvature law**: the symmetrized tooth weight
    `n^{-σ} + n^{σ-1}` satisfies `d²/dσ² = (log n)² ·` itself — the
    discrete companion of `sigma_kernel_second_deriv`, and the
    second-derivative strengthening of the AM–GM knife. -/
theorem comb_weight_second_deriv (n : ℝ) (hn : 1 < n) (σ : ℝ) :
    deriv (deriv (fun s : ℝ => n ^ (-s) + n ^ (s - 1))) σ
      = (Real.log n) ^ 2 * (n ^ (-σ) + n ^ (σ - 1)) := by
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn
  have hfun : (fun s : ℝ => n ^ (-s) + n ^ (s - 1))
      = fun s : ℝ => Real.exp (Real.log n * -s) + Real.exp (Real.log n * (s - 1)) := by
    funext s
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0]
  rw [hfun]
  have hderiv_eq :
      deriv (fun s : ℝ => Real.exp (Real.log n * -s) + Real.exp (Real.log n * (s - 1)))
        = fun s : ℝ => Real.exp (Real.log n * -s) * (-Real.log n)
            + Real.exp (Real.log n * (s - 1)) * Real.log n := by
    funext s
    have e1 := hasDerivAt_logMulNeg (Real.log n) s
    have e2 := hasDerivAt_logMulSubOne (Real.log n) s
    exact (e1.exp.add e2.exp).deriv
  rw [hderiv_eq]
  have e1 := hasDerivAt_logMulNeg (Real.log n) σ
  have e2 := hasDerivAt_logMulSubOne (Real.log n) σ
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (Real.log n * -t) * (-Real.log n))
      (Real.exp (Real.log n * -σ) * (-Real.log n) * (-Real.log n)) σ :=
    e1.exp.mul_const (-Real.log n)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (Real.log n * (t - 1)) * Real.log n)
      (Real.exp (Real.log n * (σ - 1)) * Real.log n * Real.log n) σ :=
    e2.exp.mul_const (Real.log n)
  have heq : Real.exp (Real.log n * -σ) * (-Real.log n) * (-Real.log n)
        + Real.exp (Real.log n * (σ - 1)) * Real.log n * Real.log n
      = (Real.log n) ^ 2 * (n ^ (-σ) + n ^ (σ - 1)) := by
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0]
    ring
  have hsum2 := h1.add h2
  rw [heq] at hsum2
  exact hsum2.deriv

end ClassicalRH.Confluence.SigmaCurvature
