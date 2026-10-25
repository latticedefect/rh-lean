import RHClose.PolyaCasimir
import RiemannHypothesis.PolyaTransform
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# ThetaKernelTransform — Riemann's integral: the window transform of the theta kernel is Λ

**Statement.** For `1 < Re ρ`,

    mellinWindow K ρ = completedRiemannZeta ρ = π^{−ρ/2}·Γ(ρ/2)·ζ(ρ),

with `K(u) = 2e^{u/2}ψ(e^{2u})` the theta kernel of `RHClose/PolyaCasimir.lean` and
`mellinWindow g ρ = ∫ g(w)·e^{(ρ−½)w} dw` the tree's window transform. Substituting `t = e^{2u}`
turns the window transform of `K` into `mellin ψ (ρ/2)` and the Dirichlet-series engine
`hasSum_mellin_pi_mul` evaluates it. Consequently `ξ(ρ) = ½ρ(ρ−1)·mellinWindow K ρ` there: on the
transform side the Casimir symbol `ρ(ρ−1)/2 = −½(¼ − (ρ−½)²)` multiplies `K`'s transform, the
exact counterpart of the pointwise identity `2Φ = −½(−∂²+¼)K` (`two_polya_eq_casimir_theta`).

**Why.** RH is a statement about the zeros of the transform of the POSITIVE kernel `K`
(`thetaKernel_pos`), off the pole factor: with Mathlib's `completedRiemannZeta` as the analytic
continuation, `Ξ(t) = −½(t² + ¼)·Λ(½ + it)`. That is the shape a ferromagnet approximates
(blueprint `thm:casimir-transform`, the joint's coordinates).

**Stands on** (read whole): `RiemannHypothesis/PolyaTransform.lean` — its `mellinWindow_eq_mellin`
pattern (the `w ↦ e^{2w}` substitution through `integral_image_eq_integral_abs_deriv_smul`) and its
`mellin_polyaB_eq` pattern (`hasSum_mellin_pi_mul` + `zeta_eq_tsum_…`), both reproduced here with
`Φ` replaced by `K` and the `n²` weight dropped; the four private substitution facts are
redeclared (they are `private` there). `RiemannHypothesis/PolyaKernelSchwartz.lean` for `psi`.
Mathlib: `mellin_cpow_smul`, `mellin_const_smul`, `hasSum_mellin_pi_mul`,
`zeta_eq_tsum_one_div_nat_add_one_cpow`, `riemannZeta_def_of_ne_zero`, `Gammaℝ_ne_zero_of_re_pos`,
`completedRiemannZeta_eq`.

Tier: theorem-grade (pure trio, no sorry).
-/

namespace RHClose

open RiemannHypothesis RiemannHypothesis.PolyaKernel RiemannHypothesis.ExplicitFormulaWindows
open Complex MeasureTheory

/-! ## The substitution facts (private copies of PolyaTransform's) -/

private theorem tk_exp2_image : (fun w : ℝ => Real.exp (2 * w)) '' Set.univ = Set.Ioi (0 : ℝ) := by
  ext t
  simp only [Set.image_univ, Set.mem_range, Set.mem_Ioi]
  constructor
  · rintro ⟨w, rfl⟩; positivity
  · intro ht
    exact ⟨Real.log t / 2, by
      show Real.exp (2 * (Real.log t / 2)) = t
      rw [show (2 : ℝ) * (Real.log t / 2) = Real.log t from by ring, Real.exp_log ht]⟩

private theorem tk_exp2_injOn : Set.InjOn (fun w : ℝ => Real.exp (2 * w)) Set.univ := by
  intro w1 _ w2 _ h
  simp only at h
  have h2 : (2 : ℝ) * w1 = 2 * w2 := Real.exp_injective h
  linarith

private theorem tk_hderiv : ∀ w ∈ (Set.univ : Set ℝ),
    HasDerivWithinAt (fun w : ℝ => Real.exp (2 * w)) (Real.exp (2 * w) * 2) Set.univ w :=
  fun w _ => ((hasDerivAt_const_mul (2 : ℝ) (x := w)).exp).hasDerivWithinAt

private theorem tk_cpow_real_pos (x : ℝ) (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp (z * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

/-! ## `K` on the Mellin variable -/

/-- `K` read on the Mellin variable `t = e^{2w}`: `KLog t = K(log t / 2)`. -/
noncomputable def thetaKernelLog (t : ℝ) : ℂ := (thetaKernel (Real.log t / 2) : ℂ)

/-- `KLog t = 2·t^{1/4}·ψ(t)` for `t > 0`. -/
theorem thetaKernelLog_eq {t : ℝ} (ht : 0 < t) :
    thetaKernelLog t = (2 : ℂ) * (t : ℂ) ^ (1 / 4 : ℂ) * (psi t : ℂ) := by
  unfold thetaKernelLog thetaKernel
  have h1 : Real.exp (2 * (Real.log t / 2)) = t := by
    rw [show (2 : ℝ) * (Real.log t / 2) = Real.log t by ring, Real.exp_log ht]
  have h2 : ((Real.exp (Real.log t / 2 / 2) : ℝ) : ℂ) = (t : ℂ) ^ (1 / 4 : ℂ) := by
    rw [tk_cpow_real_pos t ht, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h1, Complex.ofReal_mul, Complex.ofReal_mul, h2]
  push_cast
  ring

/-- **The substitution identity**, unconditional: `mellinWindow K ρ = ½·mellin KLog ((ρ−½)/2)`. -/
theorem mellinWindow_thetaKernel_eq_mellin (ρ : ℂ) :
    mellinWindow thetaKernel ρ = (1 / 2 : ℂ) * mellin thetaKernelLog ((ρ - 1 / 2) / 2) := by
  set s : ℂ := (ρ - 1 / 2) / 2 with hsdef
  set g : ℝ → ℂ := fun t => (1 / 2 : ℂ) * (t : ℂ) ^ (s - 1) * thetaKernelLog t with hgdef
  have hkey := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ tk_hderiv tk_exp2_injOn g
  rw [tk_exp2_image] at hkey
  have hLHS : (∫ t : ℝ in Set.Ioi 0, g t) = (1 / 2 : ℂ) * mellin thetaKernelLog s := by
    unfold mellin
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext t
    rw [hgdef]
    simp only [smul_eq_mul]
    ring
  have hRHS : (∫ w : ℝ in Set.univ, |Real.exp (2 * w) * 2| • g (Real.exp (2 * w)))
      = mellinWindow thetaKernel ρ := by
    rw [MeasureTheory.setIntegral_univ]
    unfold mellinWindow
    congr 1
    funext w
    have hlog : Real.log (Real.exp (2 * w)) / 2 = w := by rw [Real.log_exp]; ring
    have hklog : thetaKernelLog (Real.exp (2 * w)) = (thetaKernel w : ℂ) := by
      unfold thetaKernelLog; rw [hlog]
    have hcpow : (Real.exp (2 * w) : ℂ) ^ (s - 1) = Complex.exp ((s - 1) * (2 * w : ℂ)) := by
      rw [tk_cpow_real_pos _ (Real.exp_pos _), Real.log_exp]
      congr 1
      push_cast
      ring
    have hexpcast : (Real.exp (2 * w) : ℂ) = Complex.exp (2 * (w:ℂ)) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hcombine : Complex.exp (2 * (w:ℂ)) * Complex.exp ((s - 1) * (2 * w : ℂ))
        = Complex.exp ((ρ - 1 / 2) * (w:ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hsdef]
      ring
    rw [hgdef]
    dsimp only
    rw [Complex.real_smul, abs_of_pos (by positivity : (0:ℝ) < Real.exp (2 * w) * 2),
      hklog, hcpow]
    calc ((Real.exp (2 * w) * 2 : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * Complex.exp ((s - 1) * (2 * w : ℂ)) * (thetaKernel w : ℂ))
        = (((Real.exp (2 * w) : ℝ) : ℂ) * 2 * (1 / 2 : ℂ)) *
            Complex.exp ((s - 1) * (2 * w : ℂ)) * (thetaKernel w : ℂ) := by push_cast; ring
      _ = (Real.exp (2 * w) : ℂ) * Complex.exp ((s - 1) * (2 * w : ℂ)) * (thetaKernel w : ℂ) := by
          ring
      _ = Complex.exp (2 * (w:ℂ)) * Complex.exp ((s - 1) * (2 * w : ℂ)) * (thetaKernel w : ℂ) := by
          rw [hexpcast]
      _ = Complex.exp ((ρ - 1 / 2) * (w:ℂ)) * (thetaKernel w : ℂ) := by rw [hcombine]
      _ = (thetaKernel w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w:ℂ)) := by ring
  rw [hLHS, hRHS] at hkey
  exact hkey.symm

/-- `mellin KLog ((ρ−½)/2) = 2·mellin ψ (ρ/2)`, unconditional (the `t^{1/4}` prefactor shifts the
Mellin variable by `¼`: `(ρ−½)/2 + ¼ = ρ/2`). -/
theorem mellin_thetaKernelLog (ρ : ℂ) :
    mellin thetaKernelLog ((ρ - 1 / 2) / 2) = 2 * mellin (fun t : ℝ => (psi t : ℂ)) (ρ / 2) := by
  have hcongr : mellin thetaKernelLog ((ρ - 1 / 2) / 2)
      = mellin (fun t : ℝ => (t : ℂ) ^ (1 / 4 : ℂ) • ((2 : ℂ) • (psi t : ℂ))) ((ρ - 1 / 2) / 2) := by
    unfold mellin
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [smul_eq_mul]
    rw [thetaKernelLog_eq ht]
    ring
  rw [hcongr, mellin_cpow_smul, mellin_const_smul, smul_eq_mul]
  congr 2
  ring

/-! ## The Dirichlet-series value -/

private theorem tk_summable_psi_term {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
  have hr : Real.exp (-(Real.pi * t)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_pos Real.pi_pos ht, sq_nonneg (n : ℝ), (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- **`mellin ψ (ρ/2) = Γ_ℝ(ρ)·ζ(ρ)`** for `1 < Re ρ` — Riemann's 1859 integral, through Mathlib's
`hasSum_mellin_pi_mul` with weights `a_n = 1`, `q_n = (n+1)²`. -/
theorem mellin_psi_eq (ρ : ℂ) (hρ : 1 < ρ.re) :
    mellin (fun t : ℝ => (psi t : ℂ)) (ρ / 2) = Gammaℝ ρ * riemannZeta ρ := by
  have hs : (0 : ℝ) < (ρ / 2).re := by
    have h : (ρ / 2).re = ρ.re / 2 := by simp
    rw [h]; linarith
  have hq : ∀ n : ℕ, (1 : ℂ) = 0 ∨ 0 < ((n : ℝ) + 1) ^ 2 := fun n => Or.inr (by positivity)
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => (1 : ℂ) * ((Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) : ℝ) : ℂ))
        ((psi t : ℝ) : ℂ) := by
    intro t ht
    have hreal : HasSum (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) (psi t) :=
      (tk_summable_psi_term ht).hasSum
    have hmap := hreal.mapL Complex.ofRealCLM
    simp only [Complex.ofRealCLM_apply] at hmap
    convert hmap using 2 with n
    ring
  have h_sum : Summable (fun n : ℕ => ‖(1 : ℂ)‖ / (((n : ℝ) + 1) ^ 2) ^ (ρ / 2).re) := by
    have heq : (ρ / 2).re = ρ.re / 2 := by simp
    rw [heq]
    have hexp : ∀ n : ℕ, ‖(1 : ℂ)‖ / (((n : ℝ) + 1) ^ 2) ^ (ρ.re / 2) = ((n : ℝ) + 1) ^ (-ρ.re) := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [norm_one, ← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_mul hpos.le,
        Real.rpow_neg hpos.le, one_div]
      congr 2
      push_cast
      ring
    simp_rw [hexp]
    have h := Real.summable_nat_rpow.mpr (by linarith : -ρ.re < -1)
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-ρ.re)) 1).mpr h
    convert h1 using 2 with n
    push_cast
    ring_nf
  have hmain := hasSum_mellin_pi_mul hq hs hF h_sum
  rw [← hmain.tsum_eq, zeta_eq_tsum_one_div_nat_add_one_cpow hρ, Gammaℝ_def, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb : ((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^ (ρ / 2) = (((n : ℝ) + 1 : ℝ) : ℂ) ^ ρ := by
    rw [tk_cpow_real_pos _ (by positivity : (0:ℝ) < ((n : ℝ) + 1) ^ 2), Real.log_pow,
      tk_cpow_real_pos _ hpos]
    congr 1
    push_cast
    ring
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← hb, show -(ρ) / 2 = -(ρ / 2) by ring]
  ring

/-- **Riemann's integral in the kernel**: `mellinWindow K ρ = Λ(ρ)` for `1 < Re ρ`. -/
theorem mellinWindow_thetaKernel_eq (ρ : ℂ) (hρ : 1 < ρ.re) :
    mellinWindow thetaKernel ρ = completedRiemannZeta ρ := by
  rw [mellinWindow_thetaKernel_eq_mellin, mellin_thetaKernelLog ρ, mellin_psi_eq ρ hρ]
  have hne : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hρ0 : ρ ≠ 0 := Complex.ne_zero_of_one_lt_re hρ
  rw [riemannZeta_def_of_ne_zero hρ0]
  field_simp

/-- **The transform-side Casimir**: `ξ(ρ) = ½ρ(ρ−1)·mellinWindow K ρ` for `1 < Re ρ`. -/
theorem xi_eq_casimir_symbol_mul_mellinWindow_thetaKernel (ρ : ℂ) (hρ : 1 < ρ.re) :
    Xi.xi ρ = ρ * (ρ - 1) / 2 * mellinWindow thetaKernel ρ := by
  rw [mellinWindow_thetaKernel_eq ρ hρ, completedRiemannZeta_eq]
  unfold Xi.xi
  have hρ0 : ρ ≠ 0 := Complex.ne_zero_of_one_lt_re hρ
  have hρ1 : (1 : ℂ) - ρ ≠ 0 := by
    intro h
    have : ρ.re = 1 := by
      have h' : ρ = 1 := by linear_combination -h
      rw [h']; simp
    linarith
  field_simp
  ring

end RHClose
