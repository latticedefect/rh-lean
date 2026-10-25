/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.DeBruijnStrip

/-!
# RHClose.DeBruijnGeneral — de Bruijn's Theorem 13 for every super-Gaussian kernel (skeleton, 2026-09-05)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**Source:** de Bruijn 1950 (`Refs/papers/debruijn1950.md`): his class (1.4) — `F` integrable, `F(t) = O(e^{−|t|^b})`, `b > 2` — and Theorem 13:
multiplying the kernel by `e^{½λ²t²}` shrinks the zero strip of the transform `Δ ↦ √(Δ² − λ²)`. `RHClose/DeBruijnStrip.lean` proved this
for the one kernel `e^{t₀u²}Φ(u)`; nothing in that proof used Φ beyond its decay (`waveAvg_Hcosh` is a trigonometric identity, the Trotter
limit is dominated convergence). This file states and proves it for every kernel in de Bruijn's class, so that Theorem 28 (products of
kernels) and Newman-type site measures can stand on it.

**Statements.** `transform K z = ∫_{u>0} K(u) cos(zu) du`; `SuperGaussian K` := continuous with `|K u| ≤ C e^{−|u|^b}` for some `C` and
`b > 2`. `heat c K u := e^{cu²} K u` (still integrable against any `cos(zu)`, since `b > 2`). `Kcosh K c lam N m` the cosh-Trotter approximants;
`waveAvg_Kcosh` (the step is `waveAvg (lam/N)`); `stripApprox_Kcosh`; `tendsto_Kcosh_diag`; **`deBruijn_thm13 : SuperGaussian K → StripApprox
Δ (transform (heat c K)) → 0 < lam ≤ Δ → StripApprox √(Δ² − lam²) (transform (heat (c + lam²/2) K))`**. Then `phi_superGaussian` and
`H_eq_transform_heat_Phi` recover `DeBruijnStrip.deBruijn_strip` as the special case.

**Stands on:** `RHClose/DeBruijnStrip.lean` (every proof pattern: `Hcosh_*`, `waveAvg_Hcosh`, `stripApprox_Hcosh`, `tendsto_Hcosh_diag`,
`deBruijn_strip`, and its private majorant helpers — copy and abstract Φ to `K`), `RHClose/StripApproxAlgebra.lean`, `RHClose/WaveDoor.lean`,
`RiemannHypothesis/PolyaKernelSchwartz.lean` (`polya_decay_two_sided`, `polya_smooth` — for `phi_superGaussian`), Mathlib
`Real.cosh_le_exp_half_sq`, `MeasureTheory.integrable_of_le_of_...`, `Real.exp`, `Real.rpow`.
Searched (2026-09-05): `super.Gaussian`, `exp.*rpow.*integrable`, `Fourier.*strip`, `real.rooted.*kernel` — none in Mathlib/SpherePacking/siblings
beyond our own files.
-/

namespace RHClose.DeBruijnGeneral

open Complex Filter Topology MeasureTheory
open RiemannHypothesis.PolyaKernel RHClose.DeBruijnNewman RHClose.WaveDoor RHClose.StripApproxAlgebra RHClose.DeBruijnStrip

noncomputable section

/-! ## §1 Kernels and their transforms -/

/-- de Bruijn's class (1.4): continuous, decaying faster than every Gaussian. -/
structure SuperGaussian (K : ℝ → ℝ) : Prop where
  cont : Continuous K
  bound : ∃ C b : ℝ, 2 < b ∧ ∀ u : ℝ, |K u| ≤ C * Real.exp (-(|u| ^ b))

/-- The cosine transform on the half-line: `transform K z = ∫_{u>0} K(u) cos(zu) du`. -/
def transform (K : ℝ → ℝ) (z : ℂ) : ℂ := ∫ u in Set.Ioi (0 : ℝ), ((K u : ℝ) : ℂ) * Complex.cos (z * u)

/-- The heat multiplier on the kernel: `e^{cu²} K(u)`. -/
def heat (c : ℝ) (K : ℝ → ℝ) : ℝ → ℝ := fun u => Real.exp (c * u ^ 2) * K u

/-- **`cos` is at most exponential in the imaginary part**, re-derived (the copies in
`DeBruijnStrip.lean`/`DeBruijnNewman.lean` are `private`, file-scoped). Same route: `cos w =
cosh(wI)`, `2 cosh x = e^x + e^{-x}`, `(wI).re = -Im w`. -/
private theorem norm_cos_le_local (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : Complex.cos w = Complex.cosh (w * Complex.I) := (Complex.cosh_mul_I w).symm
  have h2 := Complex.two_cosh (w * Complex.I)
  have heq : Complex.cosh (w * Complex.I)
      = (Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2 := by
    rw [eq_div_iff (two_ne_zero)]
    linear_combination h2
  rw [h1, heq]
  have htri : ‖(Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2‖
      ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-(w * Complex.I))‖) / 2 := by
    rw [norm_div, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    apply div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
  refine htri.trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre1 : (w * Complex.I).re = -w.im := Complex.mul_I_re w
  have hre2 : (-(w * Complex.I)).re = w.im := by
    rw [Complex.neg_re, hre1]; ring
  rw [hre1, hre2]
  have hb1 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hb2 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
  linarith

/-- **`sin` is at most exponential in the imaginary part**, re-derived. Same route via
`Complex.sinh_mul_I`. -/
private theorem norm_sin_le_local (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h1 : Complex.sin w * Complex.I = Complex.sinh (w * Complex.I) :=
    (Complex.sinh_mul_I w).symm
  have hnorm1 : ‖Complex.sin w‖ = ‖Complex.sinh (w * Complex.I)‖ := by
    rw [← h1, norm_mul, Complex.norm_I, mul_one]
  rw [hnorm1]
  have h2 := Complex.two_sinh (w * Complex.I)
  have heq : Complex.sinh (w * Complex.I)
      = (Complex.exp (w * Complex.I) - Complex.exp (-(w * Complex.I))) / 2 := by
    rw [eq_div_iff (two_ne_zero)]
    linear_combination h2
  rw [heq]
  have htri : ‖(Complex.exp (w * Complex.I) - Complex.exp (-(w * Complex.I))) / 2‖
      ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-(w * Complex.I))‖) / 2 := by
    rw [norm_div, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    apply div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
  refine htri.trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre1 : (w * Complex.I).re = -w.im := Complex.mul_I_re w
  have hre2 : (-(w * Complex.I)).re = w.im := by
    rw [Complex.neg_re, hre1]; ring
  rw [hre1, hre2]
  have hb1 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hb2 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
  linarith

/-- **Polynomial-vs-`rpow` dominance.** For `b > 2`, `u^(b-2) → ∞`, so `c u² + L u ≤ u^b`
eventually as `u → ∞` for any fixed `c, L` — the super-Gaussian analogue of
`DeBruijnNewman.poly_le_exp_two_mul`, with `u^b` replacing `π e^{2u}`. -/
private theorem poly_le_rpow_atTop_local (c L b : ℝ) (hb : 2 < b) :
    ∀ᶠ u : ℝ in Filter.atTop, c * u ^ 2 + L * u ≤ u ^ b := by
  have hbtendsto : Tendsto (fun u : ℝ => u ^ (b - 2)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  have hev := hbtendsto.eventually_ge_atTop (2 * (|c| + |L| + 1))
  filter_upwards [hev, Filter.eventually_ge_atTop (1:ℝ)] with u hu hu1
  have hu0 : (0:ℝ) < u := by linarith
  have hu2eq : u ^ (2:ℝ) = u ^ 2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hub : u ^ b = u ^ 2 * u ^ (b - 2) := by
    have e1 : u ^ b = u ^ ((2:ℝ) + (b - 2)) := by congr 1; ring
    rw [e1, Real.rpow_add hu0, hu2eq]
  have hu2nonneg : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  have key : u ^ 2 * (2 * (|c| + |L| + 1)) ≤ u ^ b := by
    rw [hub]; exact mul_le_mul_of_nonneg_left hu hu2nonneg
  have hu_le_usq : u ≤ u ^ 2 := by nlinarith [hu1]
  have hLu : L * u ≤ |L| * u ^ 2 := by
    have h1 : L * u ≤ |L| * u := mul_le_mul_of_nonneg_right (le_abs_self L) hu0.le
    have h2 : |L| * u ≤ |L| * u ^ 2 := mul_le_mul_of_nonneg_left hu_le_usq (abs_nonneg L)
    linarith
  have hcu : c * u ^ 2 ≤ |c| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) hu2nonneg
  have hsum_le : (|c| + |L|) * u ^ 2 ≤ u ^ 2 * (2 * (|c| + |L| + 1)) := by
    have hle : (|c| + |L| : ℝ) ≤ 2 * (|c| + |L| + 1) := by nlinarith [abs_nonneg c, abs_nonneg L]
    calc (|c| + |L|) * u ^ 2 = u ^ 2 * (|c| + |L|) := by ring
      _ ≤ u ^ 2 * (2 * (|c| + |L| + 1)) := mul_le_mul_of_nonneg_left hle hu2nonneg
  have habs_expand : |c| * u ^ 2 + |L| * u ^ 2 = (|c| + |L|) * u ^ 2 := by ring
  linarith [key, hLu, hcu, hsum_le, habs_expand]

/-- **The super-Gaussian majorant.** `e^{c u²}|K(u)|e^{a u}` is integrable on `Ioi 0` for every
`c, a`, because `|u|^b` (`b > 2`) eventually dominates `c u² + (a+1) u`
(`poly_le_rpow_atTop_local`), giving `O(e^{-u})` decay; `integrable_of_isBigO_exp_neg` closes
the compact part via continuity. -/
private theorem superGaussian_majorant_integrable {K : ℝ → ℝ} (hK : SuperGaussian K) (c a : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, b, hb, hC⟩ := hK.bound
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (-(|(0:ℝ)| ^ b)) := Real.exp_pos _
    nlinarith [h0, abs_nonneg (K 0), mul_neg_of_neg_of_pos hneg hpos]
  have hcont : Continuous (fun u : ℝ => Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)) := by
    have := hK.cont
    fun_prop
  have hbig : (fun u : ℝ => Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u))
      =O[Filter.atTop] fun u => Real.exp (-1 * u) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [poly_le_rpow_atTop_local c (a + 1) b hb, Filter.eventually_ge_atTop (0:ℝ)]
      with u hu hu0
    have h1 : |K u| ≤ C * Real.exp (-(|u| ^ b)) := hC u
    rw [abs_of_nonneg hu0] at h1
    have hcomb : Real.exp (-(u ^ b)) * Real.exp (a * u) ≤ Real.exp (-u - c * u ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hu]
    have hstep : Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u) ≤ C * Real.exp (-u) := by
      calc Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)
          ≤ Real.exp (c * u ^ 2) * (C * Real.exp (-(u ^ b))) * Real.exp (a * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (c * u ^ 2) * (C * (Real.exp (-(u ^ b)) * Real.exp (a * u))) := by ring
        _ ≤ Real.exp (c * u ^ 2) * (C * Real.exp (-u - c * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCnn) (Real.exp_pos _).le
        _ = C * Real.exp (-u) := by
            rw [mul_left_comm, ← Real.exp_add, show c * u ^ 2 + (-u - c * u ^ 2) = -u by ring]
    have hbound : Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u) ≤ C * Real.exp (-1 * u) := by
      rw [neg_one_mul]; exact hstep
    have hnn : (0:ℝ) ≤ Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (Real.exp_pos (-1 * u))]
    exact hbound
  exact integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn hbig

/-- **The `u`-weighted super-Gaussian majorant**, for parametric derivatives: `u · e^{c u²}
|K(u)| e^{a u}` is integrable on `Ioi 0`, with one extra unit of margin (`a + 2` in place of
`a + 1`) absorbing the linear factor `u ≤ e^{u}`. -/
private theorem superGaussian_majorant_deriv_integrable {K : ℝ → ℝ} (hK : SuperGaussian K)
    (c a : ℝ) :
    IntegrableOn (fun u : ℝ => u * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, b, hb, hC⟩ := hK.bound
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (-(|(0:ℝ)| ^ b)) := Real.exp_pos _
    nlinarith [h0, abs_nonneg (K 0), mul_neg_of_neg_of_pos hneg hpos]
  have hcont : Continuous
      (fun u : ℝ => u * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u))) := by
    have := hK.cont
    fun_prop
  have hbig : (fun u : ℝ => u * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)))
      =O[Filter.atTop] fun u => Real.exp (-1 * u) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [poly_le_rpow_atTop_local c (a + 2) b hb, Filter.eventually_ge_atTop (0:ℝ)]
      with u hu hu0
    have h1 : |K u| ≤ C * Real.exp (-(|u| ^ b)) := hC u
    rw [abs_of_nonneg hu0] at h1
    have hcomb : Real.exp (-(u ^ b)) * Real.exp (a * u) ≤ Real.exp (-2 * u - c * u ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hu]
    have hstep0 : Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u) ≤ C * Real.exp (-2 * u) := by
      calc Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)
          ≤ Real.exp (c * u ^ 2) * (C * Real.exp (-(u ^ b))) * Real.exp (a * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (c * u ^ 2) * (C * (Real.exp (-(u ^ b)) * Real.exp (a * u))) := by ring
        _ ≤ Real.exp (c * u ^ 2) * (C * Real.exp (-2 * u - c * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCnn) (Real.exp_pos _).le
        _ = C * Real.exp (-2 * u) := by
            rw [mul_left_comm, ← Real.exp_add,
              show c * u ^ 2 + (-2 * u - c * u ^ 2) = -2 * u by ring]
    have hub : u * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u))
        ≤ u * (C * Real.exp (-2 * u)) := mul_le_mul_of_nonneg_left hstep0 hu0
    have hu_exp : u ≤ Real.exp u := by nlinarith [Real.add_one_le_exp u]
    have hfin : u * (C * Real.exp (-2 * u)) ≤ C * Real.exp (-u) := by
      have hstep1 : u * Real.exp (-2 * u) ≤ Real.exp u * Real.exp (-2 * u) :=
        mul_le_mul_of_nonneg_right hu_exp (Real.exp_pos _).le
      have heq : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      rw [heq] at hstep1
      calc u * (C * Real.exp (-2 * u)) = C * (u * Real.exp (-2 * u)) := by ring
        _ ≤ C * Real.exp (-u) := mul_le_mul_of_nonneg_left hstep1 hCnn
    have hbound : u * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)) ≤ C * Real.exp (-1 * u) := by
      rw [neg_one_mul]
      exact hub.trans hfin
    have hnn : (0:ℝ) ≤ u * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (Real.exp_pos (-1 * u))]
    exact hbound
  exact integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn hbig

theorem heat_integrable {K : ℝ → ℝ} (hK : SuperGaussian K) (c : ℝ) (z : ℂ) :
    IntegrableOn (fun u : ℝ => ((heat c K u : ℝ) : ℂ) * Complex.cos (z * u)) (Set.Ioi (0 : ℝ)) := by
  unfold heat
  have hmaj := superGaussian_majorant_integrable hK c |z.im|
  have hcont : Continuous
      (fun u : ℝ => ((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ) * Complex.cos (z * u)) := by
    have := hK.cont
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => ((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ) * Complex.cos (z * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    hcont.aestronglyMeasurable.restrict
  apply hmaj.mono' hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ)‖ = Real.exp (c * u ^ 2) * |K u| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have him : (z * (u:ℂ)).im = z.im * u := by simp [Complex.mul_im]
  have h2 : ‖Complex.cos (z * (u:ℂ))‖ ≤ Real.exp (|z.im| * u) := by
    have hb := norm_cos_le_local (z * (u:ℂ))
    rw [him, abs_mul, abs_of_pos hu0] at hb
    exact hb
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The `z`-derivative of `transform (heat c K)` as an integral**, differentiating `cos(zu)`
under the integral sign (bringing down `-u sin(zu)`), mirroring `DeBruijnNewman.H_hasDerivAt`. -/
private theorem transform_heat_hasDerivAt_local {K : ℝ → ℝ} (hK : SuperGaussian K) (c : ℝ)
    (z₀ : ℂ) :
    Integrable
      (fun u : ℝ => ((heat c K u : ℝ) : ℂ) * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) ∧
    HasDerivAt (transform (heat c K))
      (∫ u in Set.Ioi (0 : ℝ),
        ((heat c K u : ℝ) : ℂ) * (-Complex.sin (z₀ * u)) * (u : ℂ)) z₀ := by
  unfold heat
  set A : ℝ := |z₀.im| + 1 with hAdef
  have hmaj := superGaussian_majorant_deriv_integrable hK c A
  have hFmeas : ∀ᶠ z : ℂ in nhds z₀,
      AEStronglyMeasurable
        (fun u : ℝ => ((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ) * Complex.cos (z * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with z
    have hcont : Continuous
        (fun u : ℝ => ((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ) * Complex.cos (z * u)) := by
      have := hK.cont
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hFint : IntegrableOn
      (fun u : ℝ => ((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ) * Complex.cos (z₀ * u))
      (Set.Ioi (0 : ℝ)) := by
    have h := heat_integrable hK c z₀
    unfold heat at h
    exact h
  have hF'meas : AEStronglyMeasurable
      (fun u : ℝ => ((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ) * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : Continuous
        (fun u : ℝ =>
          ((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ) * (-Complex.sin (z₀ * u)) * (u : ℂ)) := by
      have := hK.cont
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        ‖((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ) * (-Complex.sin (z * u)) * (u : ℂ)‖
          ≤ u * (Real.exp (c * u ^ 2) * |K u| * Real.exp (A * u)) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu z hz
    have hu0 : 0 < u := hu
    have hballdist : ‖z - z₀‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
    have hzim : |z.im| ≤ A := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        have hle := Complex.abs_im_le_norm (z - z₀)
        simpa [Complex.sub_im] using hle
      have h2 : |z.im - z₀.im| < 1 := lt_of_le_of_lt h1 hballdist
      calc |z.im| = |z₀.im + (z.im - z₀.im)| := by ring_nf
        _ ≤ |z₀.im| + |z.im - z₀.im| := abs_add_le _ _
        _ ≤ |z₀.im| + 1 := by linarith
        _ = A := hAdef.symm
    have hsin : ‖Complex.sin (z * (u : ℂ))‖ ≤ Real.exp (A * u) := by
      have hb := norm_sin_le_local (z * (u : ℂ))
      have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
      rw [him, abs_mul, abs_of_pos hu0] at hb
      exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzim hu0.le))
    rw [norm_mul, norm_mul, norm_neg]
    have h1 : ‖((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ)‖ = Real.exp (c * u ^ 2) * |K u| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    rw [h1, h2]
    calc Real.exp (c * u ^ 2) * |K u| * ‖Complex.sin (z * (u : ℂ))‖ * u
        ≤ Real.exp (c * u ^ 2) * |K u| * Real.exp (A * u) * u := by
          apply mul_le_mul_of_nonneg_right _ hu0.le
          exact mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = u * (Real.exp (c * u ^ 2) * |K u| * Real.exp (A * u)) := by ring
  have hdiff : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (fun w : ℂ => ((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ) * Complex.cos (w * u))
          (((Real.exp (c * u ^ 2) * K u : ℝ) : ℂ) * (-Complex.sin (z * u)) * (u : ℂ)) z := by
    filter_upwards with u z _
    have h1 : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (Complex.cos ∘ (fun w : ℂ => w * (u : ℂ)))
        (-Complex.sin (z * (u : ℂ)) * (u : ℂ)) z :=
      (Complex.hasDerivAt_cos (z * (u : ℂ))).comp z h1
    have h3 := h2.const_mul (((Real.exp (c * u ^ 2) * K u : ℝ)) : ℂ)
    convert h3 using 1
    ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) hFmeas hFint hF'meas hbound hmaj hdiff

theorem transform_heat_differentiable {K : ℝ → ℝ} (hK : SuperGaussian K) (c : ℝ) :
    Differentiable ℂ (transform (heat c K)) := fun z₀ =>
  (transform_heat_hasDerivAt_local hK c z₀).2.differentiableAt

/-! ## §2 The cosh-Trotter approximants -/

/-- `Kcosh K c lam N m z = ∫_{u>0} cosh(lam·u/N)^m e^{cu²} K(u) cos(zu) du`. -/
def Kcosh (K : ℝ → ℝ) (c lam : ℝ) (N m : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), (((Real.cosh (lam * u / N)) ^ m * heat c K u : ℝ) : ℂ) * Complex.cos (z * u)

theorem Kcosh_zero (K : ℝ → ℝ) (c lam : ℝ) (N : ℕ) : Kcosh K c lam N 0 = transform (heat c K) := by
  funext z; simp [Kcosh, transform, pow_zero, one_mul]

/-- **The `cosh`-weight is dominated by a Gaussian, exactly**: `cosh(lam·u/N)^m ≤ exp(m·lam²u²/(2N²))`
for every real `u` (`Real.cosh_le_exp_half_sq` raised to the `m`-th power; division-by-zero at
`N = 0` makes both sides equal `1`, so no case split is needed). Generic in `K`, re-derived (the
copy in `DeBruijnStrip.lean` is `private`, file-scoped). -/
private theorem coshWeight_le_local (lam : ℝ) (N m : ℕ) (u : ℝ) :
    Real.cosh (lam * u / N) ^ m ≤ Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) := by
  have hbase : Real.cosh (lam * u / N) ≤ Real.exp ((lam * u / N) ^ 2 / 2) :=
    Real.cosh_le_exp_half_sq _
  calc Real.cosh (lam * u / N) ^ m ≤ (Real.exp ((lam * u / N) ^ 2 / 2)) ^ m :=
        pow_le_pow_left₀ (Real.cosh_pos _).le hbase m
    _ = Real.exp ((m : ℝ) * ((lam * u / N) ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) := by
        congr 1; rw [div_pow]; ring

/-- **`Kcosh` is integrable**, mirroring `DeBruijnStrip.Hcosh_integrable`: the `cosh`-weight
folds into the exponent (`coshWeight_le_local`), reducing to `superGaussian_majorant_integrable`
at `T := c + m·lam²/(2N²)`. -/
private theorem Kcosh_integrable_local {K : ℝ → ℝ} (hK : SuperGaussian K) (c lam : ℝ) (N m : ℕ)
    (z : ℂ) :
    IntegrableOn (fun u : ℝ =>
      (((Real.cosh (lam * u / N)) ^ m * heat c K u : ℝ) : ℂ) * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := by
  unfold heat
  have hmaj := superGaussian_majorant_integrable hK
    (c + (m : ℝ) * lam ^ 2 / (2 * (N : ℝ) ^ 2)) |z.im|
  have hcont : Continuous (fun u : ℝ =>
      (((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)
        * Complex.cos (z * u)) := by
    have := hK.cont
    fun_prop
  apply hmaj.mono' hcont.aestronglyMeasurable.restrict
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖(((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)‖
      = (Real.cosh (lam * u / N)) ^ m * Real.exp (c * u ^ 2) * |K u| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le m), abs_of_pos (Real.exp_pos _)]
    ring
  have h2 : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (|z.im| * u) := by
    have hb := norm_cos_le_local (z * (u : ℂ))
    have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
    rwa [him, abs_mul, abs_of_pos hu0] at hb
  have h3 : (Real.cosh (lam * u / N)) ^ m ≤ Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) :=
    coshWeight_le_local lam N m u
  rw [h1]
  have hfin : (Real.cosh (lam * u / N)) ^ m * Real.exp (c * u ^ 2) * |K u| * ‖Complex.cos (z * (u : ℂ))‖
      ≤ Real.exp ((c + (m : ℝ) * lam ^ 2 / (2 * (N : ℝ) ^ 2)) * u ^ 2) * |K u| * Real.exp (|z.im| * u) := by
    have hcomb : Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) * Real.exp (c * u ^ 2)
        = Real.exp ((c + (m : ℝ) * lam ^ 2 / (2 * (N : ℝ) ^ 2)) * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    calc (Real.cosh (lam * u / N)) ^ m * Real.exp (c * u ^ 2) * |K u| * ‖Complex.cos (z * (u : ℂ))‖
        ≤ Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) * Real.exp (c * u ^ 2) * |K u|
            * Real.exp (|z.im| * u) := by
          gcongr
      _ = Real.exp ((c + (m : ℝ) * lam ^ 2 / (2 * (N : ℝ) ^ 2)) * u ^ 2) * |K u| * Real.exp (|z.im| * u) := by
          rw [hcomb]
  exact hfin

/-- **The `z`-derivative of `Kcosh K c lam N m` as an integral**, mirroring
`DeBruijnStrip.Hcosh_hasDerivAt_local` with `K` for `Phi` and `c` for `t₀`. -/
private theorem Kcosh_hasDerivAt_local {K : ℝ → ℝ} (hK : SuperGaussian K) (c lam : ℝ) (N m : ℕ)
    (z₀ : ℂ) :
    Integrable
      (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * heat c K u : ℝ) : ℂ)
        * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) ∧
    HasDerivAt (Kcosh K c lam N m)
      (∫ u in Set.Ioi (0 : ℝ),
        (((Real.cosh (lam * u / N)) ^ m * heat c K u : ℝ) : ℂ)
          * (-Complex.sin (z₀ * u)) * (u : ℂ)) z₀ := by
  unfold heat
  set T : ℝ := c + (m : ℝ) * lam ^ 2 / (2 * (N : ℝ) ^ 2) with hTdef
  set A : ℝ := |z₀.im| + 1 with hAdef
  have hmaj := superGaussian_majorant_deriv_integrable hK T A
  have hFmeas : ∀ᶠ z : ℂ in nhds z₀,
      AEStronglyMeasurable
        (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)
          * Complex.cos (z * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with z
    have hcont : Continuous
        (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)
          * Complex.cos (z * u)) := by
      have := hK.cont
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hFint : IntegrableOn
      (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)
        * Complex.cos (z₀ * u))
      (Set.Ioi (0 : ℝ)) := by
    have h := Kcosh_integrable_local hK c lam N m z₀
    unfold heat at h
    exact h
  have hF'meas : AEStronglyMeasurable
      (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)
        * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : Continuous
        (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)
          * (-Complex.sin (z₀ * u)) * (u : ℂ)) := by
      have := hK.cont
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        ‖(((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)
            * (-Complex.sin (z * u)) * (u : ℂ)‖
          ≤ u * (Real.exp (T * u ^ 2) * |K u| * Real.exp (A * u)) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu z hz
    have hu0 : 0 < u := hu
    have hballdist : ‖z - z₀‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
    have hzim : |z.im| ≤ A := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        have hle := Complex.abs_im_le_norm (z - z₀)
        simpa [Complex.sub_im] using hle
      have h2 : |z.im - z₀.im| < 1 := lt_of_le_of_lt h1 hballdist
      calc |z.im| = |z₀.im + (z.im - z₀.im)| := by ring_nf
        _ ≤ |z₀.im| + |z.im - z₀.im| := abs_add_le _ _
        _ ≤ |z₀.im| + 1 := by linarith
        _ = A := hAdef.symm
    have hsin : ‖Complex.sin (z * (u : ℂ))‖ ≤ Real.exp (A * u) := by
      have hb := norm_sin_le_local (z * (u : ℂ))
      have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
      rw [him, abs_mul, abs_of_pos hu0] at hb
      exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzim hu0.le))
    rw [norm_mul, norm_mul, norm_neg]
    have h1 : ‖(((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)‖
        = (Real.cosh (lam * u / N)) ^ m * Real.exp (c * u ^ 2) * |K u| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le m), abs_of_pos (Real.exp_pos _)]
      ring
    have h2 : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    rw [h1, h2]
    have hweight : (Real.cosh (lam * u / N)) ^ m * Real.exp (c * u ^ 2) ≤ Real.exp (T * u ^ 2) := by
      have hw := coshWeight_le_local lam N m u
      have hcomb : Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) * Real.exp (c * u ^ 2)
          = Real.exp (T * u ^ 2) := by
        rw [hTdef, ← Real.exp_add]; ring_nf
      calc (Real.cosh (lam * u / N)) ^ m * Real.exp (c * u ^ 2)
          ≤ Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) * Real.exp (c * u ^ 2) :=
            mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
        _ = Real.exp (T * u ^ 2) := hcomb
    calc (Real.cosh (lam * u / N)) ^ m * Real.exp (c * u ^ 2) * |K u| * ‖Complex.sin (z * (u : ℂ))‖ * u
        ≤ Real.exp (T * u ^ 2) * |K u| * Real.exp (A * u) * u := by
          gcongr
      _ = u * (Real.exp (T * u ^ 2) * |K u| * Real.exp (A * u)) := by ring
  have hdiff : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt
          (fun w : ℂ => (((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)
            * Complex.cos (w * u))
          ((((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u) : ℝ) : ℂ)
            * (-Complex.sin (z * u)) * (u : ℂ)) z := by
    filter_upwards with u z _
    have h1 : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (Complex.cos ∘ (fun w : ℂ => w * (u : ℂ)))
        (-Complex.sin (z * (u : ℂ)) * (u : ℂ)) z :=
      (Complex.hasDerivAt_cos (z * (u : ℂ))).comp z h1
    have h3 := h2.const_mul ((((Real.cosh (lam * u / N)) ^ m * (Real.exp (c * u ^ 2) * K u))) : ℂ)
    convert h3 using 1
    · funext y
      simp only [Function.comp_apply]
      push_cast
      ring
    · push_cast
      ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) hFmeas hFint hF'meas hbound hmaj hdiff

theorem Kcosh_differentiable {K : ℝ → ℝ} (hK : SuperGaussian K) (c lam : ℝ) (N m : ℕ) :
    Differentiable ℂ (Kcosh K c lam N m) := fun z₀ =>
  (Kcosh_hasDerivAt_local hK c lam N m z₀).2.differentiableAt

/-- The step is the wave door's operator (`cos((z+ia)u) + cos((z−ia)u) = 2cos(zu)cosh(au)`). -/
theorem waveAvg_Kcosh {K : ℝ → ℝ} (hK : SuperGaussian K) (c lam : ℝ) (N m : ℕ) :
    waveAvg (lam / N) (Kcosh K c lam N m) = fun z => 2 * Kcosh K c lam N (m + 1) z := by
  funext z
  show Kcosh K c lam N m (z + ((lam / N : ℝ) : ℂ) * I) + Kcosh K c lam N m (z - ((lam / N : ℝ) : ℂ) * I)
      = 2 * Kcosh K c lam N (m + 1) z
  unfold Kcosh
  rw [← MeasureTheory.integral_add (Kcosh_integrable_local hK c lam N m _)
    (Kcosh_integrable_local hK c lam N m _)]
  have hcongr : Set.EqOn
      (fun u : ℝ =>
        (((Real.cosh (lam * u / N)) ^ m * heat c K u : ℝ) : ℂ)
            * Complex.cos ((z + ((lam / N : ℝ) : ℂ) * I) * u)
          + (((Real.cosh (lam * u / N)) ^ m * heat c K u : ℝ) : ℂ)
            * Complex.cos ((z - ((lam / N : ℝ) : ℂ) * I) * u))
      (fun u : ℝ =>
        (2 : ℂ) * ((((Real.cosh (lam * u / N)) ^ (m + 1) * heat c K u : ℝ) : ℂ)
          * Complex.cos (z * u)))
      (Set.Ioi (0 : ℝ)) := by
    intro u _
    have hsum : Complex.cos ((z + ((lam / N : ℝ) : ℂ) * I) * u) + Complex.cos ((z - ((lam / N : ℝ) : ℂ) * I) * u)
        = 2 * Complex.cos (z * u) * Complex.cos (((lam / N : ℝ) : ℂ) * I * u) := by
      have hXY : (z + ((lam / N : ℝ) : ℂ) * I) * u = z * u + ((lam / N : ℝ) : ℂ) * I * u := by ring
      have hXY' : (z - ((lam / N : ℝ) : ℂ) * I) * u = z * u - ((lam / N : ℝ) : ℂ) * I * u := by ring
      rw [hXY, hXY', Complex.cos_add, Complex.cos_sub]
      ring
    have hcosh : Complex.cos (((lam / N : ℝ) : ℂ) * I * u) = ((Real.cosh (lam * u / N) : ℝ) : ℂ) := by
      have heq : ((lam / N : ℝ) : ℂ) * I * (u : ℂ) = ((lam / N * u : ℝ) : ℂ) * I := by push_cast; ring
      rw [heq, Complex.cos_mul_I, Complex.ofReal_cosh]
      congr 2
      field_simp
    show (((Real.cosh (lam * u / N)) ^ m * heat c K u : ℝ) : ℂ)
            * Complex.cos ((z + ((lam / N : ℝ) : ℂ) * I) * u)
          + (((Real.cosh (lam * u / N)) ^ m * heat c K u : ℝ) : ℂ)
            * Complex.cos ((z - ((lam / N : ℝ) : ℂ) * I) * u)
        = (2 : ℂ) * ((((Real.cosh (lam * u / N)) ^ (m + 1) * heat c K u : ℝ) : ℂ)
          * Complex.cos (z * u))
    rw [← mul_add, hsum, hcosh]
    push_cast
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul]

theorem stripApprox_Kcosh {K : ℝ → ℝ} (hK : SuperGaussian K) (c lam : ℝ) (hlam : 0 < lam) (N : ℕ) (hN : 0 < N)
    {Δ : ℝ} (h : StripApprox Δ (transform (heat c K))) (m : ℕ) (hm : (m : ℝ) * (lam / N) ^ 2 ≤ Δ ^ 2) :
    StripApprox (Real.sqrt (Δ ^ 2 - m * (lam / N) ^ 2)) (Kcosh K c lam N m) := by
  induction m with
  | zero =>
    have heq : Δ ^ 2 - ((0 : ℕ) : ℝ) * (lam / N) ^ 2 = Δ ^ 2 := by push_cast; ring
    rw [heq, Real.sqrt_sq_eq_abs, Kcosh_zero]
    exact stripApprox_mono (le_abs_self Δ) h
  | succ m ih =>
    have hmprev : (m : ℝ) * (lam / N) ^ 2 ≤ Δ ^ 2 := by
      have h1 : (0 : ℝ) ≤ (lam / N) ^ 2 := sq_nonneg _
      push_cast at hm
      nlinarith [hm]
    have hstep := ih hmprev
    have ha : (0 : ℝ) < lam / N := div_pos hlam (by exact_mod_cast hN)
    set Δm : ℝ := Real.sqrt (Δ ^ 2 - m * (lam / N) ^ 2) with hΔmdef
    have hΔmsq : Δm ^ 2 = Δ ^ 2 - m * (lam / N) ^ 2 := by
      rw [hΔmdef]; exact Real.sq_sqrt (by linarith [hmprev])
    have haΔm : lam / N ≤ Δm := by
      rw [hΔmdef]
      apply (Real.le_sqrt ha.le (by linarith [hmprev])).mpr
      push_cast at hm
      nlinarith [hm]
    have hwave := stripApprox_waveAvg ha haΔm (Kcosh_differentiable hK c lam N m) hstep
    rw [waveAvg_Kcosh hK c lam N m] at hwave
    have hconst := stripApprox_mul (stripApprox_const _ (Real.sqrt_nonneg _) (1 / 2)) hwave
    have heqfun : (fun z => ((1 / 2 : ℝ) : ℂ) * (2 * Kcosh K c lam N (m + 1) z))
        = Kcosh K c lam N (m + 1) := by
      funext z; push_cast; ring
    rw [heqfun] at hconst
    have hfinal : Real.sqrt (Δm ^ 2 - (lam / N) ^ 2)
        = Real.sqrt (Δ ^ 2 - ((m : ℝ) + 1) * (lam / N) ^ 2) := by
      rw [hΔmsq]; congr 1; ring
    rw [hfinal] at hconst
    have hcast : ((↑(m + 1) : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact hconst

/-- **The quadratic lower bound for `cosh`**: `1 + x²/2 ≤ cosh x` (the first two terms of the
`cosh` power series, the rest nonnegative — even powers of a real number). Generic, re-derived
(the copy in `DeBruijnStrip.lean` is `private`, file-scoped). -/
private theorem one_add_sq_div_two_le_cosh_local (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hsum := Real.hasSum_cosh x
  have hle := hsum.summable.sum_le_tsum (Finset.range 2)
    (fun i _ => div_nonneg ((even_two_mul i).pow_nonneg x) (by positivity))
  rw [hsum.tsum_eq] at hle
  have heq : (Finset.range 2).sum (fun i => x ^ (2 * i) / ((2 * i).factorial : ℝ)) = 1 + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [heq] at hle

/-- **The Trotter term is exactly dominated**: `cosh(lam·u/(N+1))^{(N+1)²}·e^{cu²}` lies in
`[0, e^{(c+lam²/2)u²}]`, so its distance to `e^{(c+lam²/2)u²}` is at most `e^{(c+lam²/2)u²}`
itself. Generic in `K`. -/
private theorem Kcosh_diag_diff_dominated_local (c lam : ℝ) (N : ℕ) (u : ℝ) :
    |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
        - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)|
      ≤ Real.exp ((c + lam ^ 2 / 2) * u ^ 2) := by
  have hw := coshWeight_le_local lam (N + 1) ((N + 1) ^ 2) u
  push_cast at hw
  have hsimplify : ((N : ℝ) + 1) ^ 2 * lam ^ 2 * u ^ 2 / (2 * ((N : ℝ) + 1) ^ 2) = lam ^ 2 * u ^ 2 / 2 := by
    have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hsimplify] at hw
  have hAle : Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
      ≤ Real.exp ((c + lam ^ 2 / 2) * u ^ 2) := by
    calc Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
        ≤ Real.exp (lam ^ 2 * u ^ 2 / 2) * Real.exp (c * u ^ 2) :=
          mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
      _ = Real.exp ((c + lam ^ 2 / 2) * u ^ 2) := by rw [← Real.exp_add]; ring_nf
  have hA0 : 0 ≤ Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- The diagonal difference integrand is integrable, dominated by `e^{(c+lam²/2)u²}|K(u)|e^{Ru}`. -/
private theorem Kcosh_diag_diff_integrable_local {K : ℝ → ℝ} (hK : SuperGaussian K) (c lam : ℝ)
    (N : ℕ) (R : ℝ) :
    IntegrableOn (fun u : ℝ =>
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)|
        * |K u| * Real.exp (R * u)) (Set.Ioi (0 : ℝ)) := by
  have hg := superGaussian_majorant_integrable hK (c + lam ^ 2 / 2) R
  have hmeas : AEStronglyMeasurable (fun u : ℝ =>
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)|
        * |K u| * Real.exp (R * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have := hK.cont
    fun_prop
  apply hg.mono' hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u _
  have hb := Kcosh_diag_diff_dominated_local c lam N u
  have hnn : (0 : ℝ) ≤
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)| * |K u| * Real.exp (R * u) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  gcongr

/-- **The pointwise Trotter limit**: `cosh(lam·u/(N+1))^{(N+1)²}·e^{cu²} → e^{(c+lam²/2)u²}`,
squeezed between `(1 + lam²u²/(2(N+1)²))^{(N+1)²}` and the exact constant upper bound
`e^{lam²u²/2}`. Generic. -/
private theorem tendsto_Kcosh_pointwise_local (c lam u : ℝ) :
    Tendsto (fun N : ℕ => Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2))
      atTop (𝓝 (Real.exp ((c + lam ^ 2 / 2) * u ^ 2))) := by
  set cc : ℝ := lam ^ 2 * u ^ 2 / 2 with hccdef
  have h1 : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hk_atTop : Tendsto (fun N : ℕ => (N + 1) ^ 2) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n => Nat.le_self_pow (by norm_num) (n + 1)) h1
  have hlower_tendsto : Tendsto (fun N : ℕ => (1 + cc / ((N + 1) ^ 2 : ℕ)) ^ (N + 1) ^ 2)
      atTop (𝓝 (Real.exp cc)) :=
    (Real.tendsto_one_add_div_pow_exp cc).comp hk_atTop
  have hlower_le : ∀ N : ℕ,
      (1 + cc / ((N + 1) ^ 2 : ℕ)) ^ (N + 1) ^ 2 ≤ Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 := by
    intro N
    have hbase_eq : (1 : ℝ) + cc / ((N + 1) ^ 2 : ℕ) = 1 + (lam * u / (N + 1)) ^ 2 / 2 := by
      rw [hccdef]
      have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hbase_eq]
    have hnn : (0 : ℝ) ≤ 1 + (lam * u / (N + 1)) ^ 2 / 2 := by positivity
    exact pow_le_pow_left₀ hnn (one_add_sq_div_two_le_cosh_local _) _
  have hupper_le : ∀ N : ℕ,
      Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 ≤ Real.exp cc := by
    intro N
    have hw := coshWeight_le_local lam (N + 1) ((N + 1) ^ 2) u
    push_cast at hw
    have hsimplify : ((N : ℝ) + 1) ^ 2 * lam ^ 2 * u ^ 2 / (2 * ((N : ℝ) + 1) ^ 2) = cc := by
      rw [hccdef]
      have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rwa [hsimplify] at hw
  have hsqueeze : Tendsto (fun N : ℕ => Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2)
      atTop (𝓝 (Real.exp cc)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds
      (Filter.Eventually.of_forall hlower_le) (Filter.Eventually.of_forall hupper_le)
  have hcomb : Real.exp cc * Real.exp (c * u ^ 2) = Real.exp ((c + lam ^ 2 / 2) * u ^ 2) := by
    rw [hccdef, ← Real.exp_add]; ring_nf
  have := hsqueeze.mul_const (Real.exp (c * u ^ 2))
  rwa [hcomb] at this

/-- **The diagonal difference integral tends to `0`.** Dominated convergence with the pointwise
limit `tendsto_Kcosh_pointwise_local` and the exact bound `Kcosh_diag_diff_dominated_local`. -/
private theorem tendsto_Kcosh_diag_diff_integral_zero_local {K : ℝ → ℝ} (hK : SuperGaussian K)
    (c lam R : ℝ) :
    Tendsto (fun N : ℕ => ∫ u in Set.Ioi (0 : ℝ),
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)|
        * |K u| * Real.exp (R * u)) atTop (𝓝 0) := by
  have hbound_int : IntegrableOn
      (fun u : ℝ => Real.exp ((c + lam ^ 2 / 2) * u ^ 2) * |K u| * Real.exp (R * u))
      (Set.Ioi (0 : ℝ)) := superGaussian_majorant_integrable hK (c + lam ^ 2 / 2) R
  have hmeas : ∀ᶠ N : ℕ in atTop, AEStronglyMeasurable (fun u : ℝ =>
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)|
        * |K u| * Real.exp (R * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with N
    have := hK.cont
    fun_prop
  have hle : ∀ᶠ N : ℕ in atTop, ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ‖|Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)| * |K u| * Real.exp (R * u)‖
        ≤ Real.exp ((c + lam ^ 2 / 2) * u ^ 2) * |K u| * Real.exp (R * u) := by
    filter_upwards with N
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u _
    have hb := Kcosh_diag_diff_dominated_local c lam N u
    have hnn : (0 : ℝ) ≤
        |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
            - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)| * |K u| * Real.exp (R * u) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    gcongr
  have hlim : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun N : ℕ => |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)| * |K u| * Real.exp (R * u)) atTop (𝓝 0) := by
    filter_upwards with u
    have h1 := tendsto_Kcosh_pointwise_local c lam u
    have h2 : Tendsto (fun N : ℕ => Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
        - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)) atTop (𝓝 0) := by
      have := h1.sub (tendsto_const_nhds (x := Real.exp ((c + lam ^ 2 / 2) * u ^ 2)))
      simpa using this
    have h3 : Tendsto (fun N : ℕ => |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
        - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)|) atTop (𝓝 0) := by
      have := h2.abs
      simpa using this
    have := h3.mul_const (|K u| * Real.exp (R * u))
    simpa [mul_assoc] using this
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => Real.exp ((c + lam ^ 2 / 2) * u ^ 2) * |K u| * Real.exp (R * u)) hmeas hle hbound_int hlim
  rwa [MeasureTheory.integral_zero] at hDCT

/-- **`Kcosh` diagonal minus `transform (heat (c+lam²/2) K)`** as a single integral. -/
private theorem Kcosh_diag_sub_integral_local {K : ℝ → ℝ} (hK : SuperGaussian K) (c lam : ℝ)
    (N : ℕ) (z : ℂ) :
    Kcosh K c lam (N + 1) ((N + 1) ^ 2) z - transform (heat (c + lam ^ 2 / 2) K) z
      = ∫ u in Set.Ioi (0 : ℝ),
      (((Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)) * K u : ℝ) : ℂ)
        * Complex.cos (z * u) := by
  unfold Kcosh transform
  rw [← MeasureTheory.integral_sub (Kcosh_integrable_local hK c lam (N + 1) ((N + 1) ^ 2) z)
    (heat_integrable hK (c + lam ^ 2 / 2) z)]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp only [heat]
  push_cast
  ring

/-- **The uniform distance bound**, `z`-independent, for `‖z‖ ≤ R`. -/
private theorem Kcosh_diag_dist_le_local {K : ℝ → ℝ} (hK : SuperGaussian K) {c lam : ℝ} {N : ℕ}
    {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖Kcosh K c lam (N + 1) ((N + 1) ^ 2) z - transform (heat (c + lam ^ 2 / 2) K) z‖
      ≤ ∫ u in Set.Ioi (0 : ℝ),
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)|
        * |K u| * Real.exp (R * u) := by
  rw [Kcosh_diag_sub_integral_local hK c lam N z]
  apply MeasureTheory.norm_integral_le_of_norm_le (Kcosh_diag_diff_integrable_local hK c lam N R)
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖((((Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
        - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)) * K u : ℝ)) : ℂ)‖
      = |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)| * |K u| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h2 : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (R * u) := by
    have hb := norm_cos_le_local (z * (u : ℂ))
    have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
    rw [him, abs_mul, abs_of_pos hu0] at hb
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    have hzim : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
    exact mul_le_mul_of_nonneg_right hzim hu0.le
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Uniform convergence on a closed ball.** -/
private theorem tendsto_Kcosh_uniformlyOn_closedBall_local {K : ℝ → ℝ} (hK : SuperGaussian K)
    (c lam R : ℝ) :
    TendstoUniformlyOn (fun N z => Kcosh K c lam (N + 1) ((N + 1) ^ 2) z)
      (transform (heat (c + lam ^ 2 / 2) K)) atTop (Metric.closedBall (0 : ℂ) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hD := tendsto_Kcosh_diag_diff_integral_zero_local hK c lam R
  have hev : ∀ᶠ N : ℕ in atTop, (∫ u in Set.Ioi (0 : ℝ),
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (c * u ^ 2)
          - Real.exp ((c + lam ^ 2 / 2) * u ^ 2)|
        * |K u| * Real.exp (R * u)) < ε :=
    hD.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hev] with N hN z hz
  have hzR : ‖z‖ ≤ R := by
    have hmem := Metric.mem_closedBall.mp hz
    rwa [dist_eq_norm, sub_zero] at hmem
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt (Kcosh_diag_dist_le_local hK hzR) hN

theorem tendsto_Kcosh_diag {K : ℝ → ℝ} (hK : SuperGaussian K) (c lam : ℝ) :
    TendstoLocallyUniformly (fun N : ℕ => Kcosh K c lam (N + 1) ((N + 1) ^ 2))
      (transform (heat (c + lam ^ 2 / 2) K)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK'
  obtain ⟨r, hr⟩ := hK'.isBounded.subset_closedBall (0 : ℂ)
  exact (tendsto_Kcosh_uniformlyOn_closedBall_local hK c lam (max r 0)).mono
    (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))

/-! ## §3 Theorem 13, in de Bruijn's generality -/

/-- **de Bruijn's Theorem 13.** For every super-Gaussian kernel: if the transform of `e^{cu²}K` is in the strip class `Δ`, then the
transform of `e^{(c + lam²/2)u²}K` is in the strip class `√(Δ² − lam²)`, for `0 < lam ≤ Δ`. -/
theorem deBruijn_thm13 {K : ℝ → ℝ} (hK : SuperGaussian K) {Δ : ℝ} (c lam : ℝ) (hlam : 0 < lam) (hΔ : lam ≤ Δ)
    (h : StripApprox Δ (transform (heat c K))) :
    StripApprox (Real.sqrt (Δ ^ 2 - lam ^ 2)) (transform (heat (c + lam ^ 2 / 2) K)) := by
  have hlam2 : lam ^ 2 ≤ Δ ^ 2 := by nlinarith [hlam, hΔ]
  have hg : ∀ N : ℕ, StripApprox (Real.sqrt (Δ ^ 2 - lam ^ 2)) (Kcosh K c lam (N + 1) ((N + 1) ^ 2)) := by
    intro N
    have hNpos : 0 < N + 1 := Nat.succ_pos N
    have heq : (((N + 1) ^ 2 : ℕ) : ℝ) * (lam / ((N + 1 : ℕ) : ℝ)) ^ 2 = lam ^ 2 := by
      have hne : (((N + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    have hm : (((N + 1) ^ 2 : ℕ) : ℝ) * (lam / ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ Δ ^ 2 := by rw [heq]; exact hlam2
    have hstep := stripApprox_Kcosh hK c lam hlam (N + 1) hNpos h ((N + 1) ^ 2) hm
    rwa [heq] at hstep
  exact stripApprox_of_tendstoLocallyUniformly hg (tendsto_Kcosh_diag hK c lam)

/-- The real-rooted endpoint: `lam = Δ` lands in `RealRootedApprox`. -/
theorem realRootedApprox_of_deBruijn_thm13 {K : ℝ → ℝ} (hK : SuperGaussian K) {Δ : ℝ} (c : ℝ) (hΔ : 0 < Δ)
    (h : StripApprox Δ (transform (heat c K))) :
    RHClose.LaguerrePolya.RealRootedApprox (transform (heat (c + Δ ^ 2 / 2) K)) := by
  have h1 := deBruijn_thm13 hK c Δ hΔ le_rfl h
  have h2 : Δ ^ 2 - Δ ^ 2 = 0 := sub_self _
  rw [h2, Real.sqrt_zero] at h1
  exact realRootedApprox_of_stripApprox_zero h1

/-! ## §4 Φ is in the class, and `H` is its heat transform -/

/-- **`x³` is dominated by `π e^{2x}` with room for a `9x/2` linear term, for every `x ≥ 0`**:
`(1 + x/2)^4 ≤ e^{2x}` (`Real.add_one_le_exp` raised to the 4th power) expands to a quartic
polynomial in which `π > 3` (`Real.pi_gt_three`) absorbs `9x/2 + x³` with room to spare. -/
private theorem cubic_le_pi_exp_two_mul {x : ℝ} (hx : 0 ≤ x) :
    9 * x / 2 + x ^ 3 ≤ Real.pi * Real.exp (2 * x) := by
  have hbase : x / 2 + 1 ≤ Real.exp (x / 2) := by
    have h := Real.add_one_le_exp (x / 2); linarith
  have hbasenn : (0:ℝ) ≤ x / 2 + 1 := by linarith
  have hpow : (x / 2 + 1) ^ 4 ≤ Real.exp (x / 2) ^ 4 :=
    pow_le_pow_left₀ hbasenn hbase 4
  have hexp4 : Real.exp (x / 2) ^ 4 = Real.exp (2 * x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp4] at hpow
  set Q : ℝ := 1 + 2 * x + (3 / 2) * x ^ 2 + (1 / 2) * x ^ 3 + (1 / 16) * x ^ 4 with hQdef
  have hexpand : (x / 2 + 1) ^ 4 = Q := by rw [hQdef]; ring
  rw [hexpand] at hpow
  have hpi3 : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hQnonneg : (0:ℝ) ≤ Q := by
    rw [hQdef]; nlinarith [sq_nonneg x, pow_nonneg hx 3, pow_nonneg hx 4, hx]
  have hstep1 : (3:ℝ) * Q ≤ Real.pi * Q := mul_le_mul_of_nonneg_right hpi3.le hQnonneg
  have hstep2 : Real.pi * Q ≤ Real.pi * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left hpow Real.pi_pos.le
  have hstep3 : 9 * x / 2 + x ^ 3 ≤ 3 * Q := by
    rw [hQdef]; nlinarith [sq_nonneg x, pow_nonneg hx 3, pow_nonneg hx 4, hx]
  linarith [hstep1, hstep2, hstep3]

theorem phi_superGaussian : SuperGaussian Phi := by
  refine ⟨polya_smooth.continuous, ?_⟩
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (9 * |(0:ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0:ℝ)|)) := by
      positivity
    nlinarith [h0, abs_nonneg (Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  refine ⟨C, 3, by norm_num, fun u => ?_⟩
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hx : (0:ℝ) ≤ |u| := abs_nonneg u
  have hkey := cubic_le_pi_exp_two_mul hx
  have hle : Real.exp (9 * |u| / 2) * Real.exp (-Real.pi * Real.exp (2 * |u|)) ≤ Real.exp (-(|u| ^ 3)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hkey]
  calc |Phi u| ≤ C * (Real.exp (9 * |u| / 2) * Real.exp (-Real.pi * Real.exp (2 * |u|))) := hC u
    _ ≤ C * Real.exp (-(|u| ^ 3)) := mul_le_mul_of_nonneg_left hle hCnn

theorem H_eq_transform_heat_Phi (t : ℝ) : H t = transform (heat t Phi) := by
  funext z
  simp only [H, transform, heat]

end

end RHClose.DeBruijnGeneral
