/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.DeBruijnBudget
import RHClose.NewmanMonotone
import RHClose.RealRootedClosed

/-!
# RHClose.DeBruijnStrip — de Bruijn's Theorem 13 on the strip class: the heat flow shrinks the zero strip; `DeBruijnLargeTime` with no citation (skeleton, 2026-09-05)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**Source:** de Bruijn 1950 Theorem 13 (`Refs/papers/debruijn1950.md` §3): multiplying the kernel by `e^{½λ²u²}` shrinks the zero strip
`Δ ↦ √(Δ² − λ²)`, proved by `N²` factors `cosh(λu/N)` (each a strong universal factor shrinking `Δ²` by `λ²/N²`) and the limit
`cosh(λu/N)^{N²} → e^{½λ²u²}` (`cosh y ≤ e^{y²/2}`). **The mechanism in the tree's coordinates:** multiplying the kernel by `cosh(au)` is
`waveAvg a` on the transform — `cos((z+ia)u) + cos((z−ia)u) = 2 cos(zu) cosh(au)` — so each step is one application of the wave door's
operator, whose strip shrink on the class is `DeBruijnBudget.real_poly_waveAvg_strip`. No derivatives, no Hadamard.

**Normalisation (checked 2026-09-05).** `PolyaKernel.Phi` is Pólya's `e^{2u}` kernel, i.e. Ki–Kim–Lee's `Φ`, so `DeBruijnNewman.H t` is
KKL's `Ξ_λ` with `λ = t`, NOT Rodgers–Tao's `H_t` (their `Φ` uses `e^{4u}`; `Λ_RT = 4·Λ_ours`). de Bruijn's threshold in OUR `t` is
**`⅛`** (KKL: "`Ξ_λ` has only real zeros when `λ ≥ 1/8`"); the typed `DeBruijnLargeTime` (`½`) is true but not sharp. This file proves
the sharp statement and derives `DeBruijnLargeTime` from it.

**What lands:** `deBruijn_strip : StripApprox Δ (H t₀) → 0 < λ ≤ Δ → StripApprox √(Δ² − λ²) (H (t₀ + λ²/2))`;
`stripApprox_half_H_zero` (from `XiStripApprox.stripApprox_half_Xi_line` and `H 0 = ¼·Xi_line`); `realRootedApprox_H_eighth`;
`eighth_mem_realRootedTimes`; `lambda_le_eighth : Λ ≤ ⅛`; `deBruijnLargeTime_holds : DeBruijnLargeTime` — **no citation**; and the door
`rh_of_lambda_nonpos'' : NewmanMonotone → Λ ≤ 0 → RH`, one classical citation left (Newman 1976 on `RealRootedTimes`; on the
approximation class it is `NewmanMonotone.newmanMonotone_approx`, proved).

**Stands on:** `RHClose/DeBruijnNewman.lean` (`H`, `integrable_majorant`, `H_differentiable`, `H_zero_eq_XiLine`, `H_real_on_real`,
`RealRootedTimes`, `Lambda`, `DeBruijnLargeTime`, `NewmanMonotone`), `RHClose/RealRootedClosed.lean` (`rh_of_lambda_nonpos'`, `H_ne_zero`),
`RHClose/NewmanMonotone.lean` (`newmanMonotone_approx`, `mem_realRootedTimes_of_approx`, `realRootedApprox_of_tendstoLocallyUniformly`,
its Trotter/dominated-convergence pattern `tendsto_Hstep_diag`), `RHClose/WaveDoor.lean` (`waveAvg`, `StripApprox`),
`RHClose/DeBruijnBudget.lean` (`real_poly_waveAvg_strip`), `RHClose/StripApproxAlgebra.lean` (`stripApprox_mul`, `stripApprox_const`,
`stripApprox_of_tendstoLocallyUniformly`, `realRootedApprox_of_stripApprox_zero`), `RHClose/XiStripApprox.lean`
(`stripApprox_half_Xi_line`), `RiemannHypothesis/RealZeros.lean` (`xiZero_im_ne_zero`), Mathlib `Real.cosh_le_exp_half_sq`
(`Analysis/SpecialFunctions/Trigonometric/Series.lean`), `Complex.cos_add`, `Complex.cosh`/`Complex.cos_mul_I`, `Polynomial.taylor`.
-/

namespace RHClose.DeBruijnStrip

open Complex Filter Topology MeasureTheory Polynomial
open RiemannHypothesis.PolyaKernel RiemannHypothesis.LeeYangBridge RHClose.DeBruijnNewman RHClose.WaveDoor
open RHClose.StripApproxAlgebra RHClose.XiStripApprox RHClose.LaguerrePolya RHClose.NewmanMonotone RHClose.RealRootedClosed
open RHClose.DeBruijnBudget

noncomputable section

/-! ## §1 The `cosh`-Trotter approximants -/

/-- `Hcosh t₀ lam N m z = ∫_{u>0} cosh(lam·u/N)^m e^{t₀u²} Φ(u) cos(zu) du`. -/
def Hcosh (t₀ lam : ℝ) (N m : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ),
    ((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) * Complex.cos (z * u)

theorem Hcosh_zero (t₀ lam : ℝ) (N : ℕ) : Hcosh t₀ lam N 0 = H t₀ := by
  funext z
  simp [Hcosh, H, pow_zero, one_mul]

/-- **`cos` is at most exponential in the imaginary part**, re-derived (the copy in
`DeBruijnNewman.lean`/`NewmanMonotone.lean` is `private`, file-scoped). Same route: `cos w =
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

/-- **`sin` is at most exponential in the imaginary part**, re-derived (the copy in
`DeBruijnNewman.lean`/`NewmanMonotone.lean` is `private`). Same route via `Complex.sinh_mul_I`. -/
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

/-- **The shifted majorant, re-derived** (the copies in `DeBruijnNewman.lean`/`NewmanMonotone.lean`
are `private`): `e^{t u²}|Φ(u)|e^{a u}` is integrable on `Ioi 0` for every `t, a`, via AM-GM
(`a u ≤ u² + a²/4`) reducing to the public `integrable_majorant (t+1)`. -/
private theorem integrable_shift_majorant_local (t a : ℝ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
      (Set.Ioi (0 : ℝ)) := by
  have hg : MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.exp (a ^ 2 / 4) * (Real.exp ((t + 1) * u ^ 2) * |Phi u|))
      (Set.Ioi (0 : ℝ)) := (integrable_majorant (t + 1)).const_mul (Real.exp (a ^ 2 / 4))
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have := polya_smooth.continuous
    fun_prop
  apply hg.mono' hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hkey : a * u ≤ u ^ 2 + a ^ 2 / 4 := by nlinarith [sq_nonneg (u - a / 2)]
  have hstep : Real.exp (a * u) ≤ Real.exp (a ^ 2 / 4) * Real.exp (u ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_comb : Real.exp (t * u ^ 2) * Real.exp (u ^ 2) = Real.exp ((t + 1) * u ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hnn : (0:ℝ) ≤ Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)
      ≤ Real.exp (t * u ^ 2) * |Phi u| * (Real.exp (a ^ 2 / 4) * Real.exp (u ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = Real.exp (a ^ 2 / 4) * (Real.exp (t * u ^ 2) * Real.exp (u ^ 2) * |Phi u|) := by ring
    _ = Real.exp (a ^ 2 / 4) * (Real.exp ((t + 1) * u ^ 2) * |Phi u|) := by rw [hexp_comb]

/-- **Polynomial-vs-double-exponential dominance, re-derived** (the copies in
`DeBruijnNewman.lean`/`NewmanMonotone.lean` are `private`). -/
private theorem poly_le_exp_two_mul_local (t L : ℝ) :
    ∀ᶠ u : ℝ in Filter.atTop, t * u ^ 2 + L * u ≤ Real.pi * Real.exp (2 * u) := by
  have h2 : (fun x : ℝ => x ^ 2) =o[Filter.atTop] fun x => Real.exp (2 * x) :=
    isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0:ℝ) < 2)
  have hεpos : (0:ℝ) < Real.pi / (2 * (|t| + 2)) := by positivity
  have hev := Asymptotics.isLittleO_iff.mp h2 hεpos
  filter_upwards [hev, Filter.eventually_ge_atTop (max 3 |L|)] with u hu huL
  have hu3 : (3:ℝ) ≤ u := le_trans (le_max_left _ _) huL
  have huL' : |L| ≤ u := le_trans (le_max_right _ _) huL
  have hu2' : u ^ 2 ≤ (Real.pi / (2 * (|t| + 2))) * Real.exp (2 * u) := by
    have habs : ‖(u:ℝ) ^ 2‖ ≤ (Real.pi / (2 * (|t| + 2))) * ‖Real.exp (2 * u)‖ := hu
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u),
      abs_of_pos (Real.exp_pos (2 * u))] at habs
  have hpos : (0:ℝ) < 2 * (|t| + 2) := by positivity
  have key : (2 * (|t| + 2)) * u ^ 2 ≤ Real.pi * Real.exp (2 * u) := by
    have hmul := mul_le_mul_of_nonneg_left hu2' hpos.le
    have hRHS : (2 * (|t| + 2)) * ((Real.pi / (2 * (|t| + 2))) * Real.exp (2 * u))
        = Real.pi * Real.exp (2 * u) := by
      field_simp
    rwa [hRHS] at hmul
  have hLu : L * u ≤ u ^ 2 := by nlinarith [le_abs_self L, huL', sq_nonneg u]
  have htu : t * u ^ 2 ≤ |t| * u ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg u)
  nlinarith [key, hLu, htu, sq_nonneg u, abs_nonneg t]

/-- **The `u`-weighted majorant, re-derived** (the copies in
`DeBruijnNewman.lean`/`NewmanMonotone.lean` are `private`): `u · e^{t u²}|Φ(u)|e^{a u}` is
integrable on `Ioi 0`. -/
private theorem integrable_majorant_deriv_local (t a : ℝ) :
    IntegrableOn (fun u : ℝ => u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (9 * |(0:ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0:ℝ)|)) := by
      positivity
    nlinarith [h0, abs_nonneg (Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  have hcont : Continuous
      (fun u : ℝ => u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))) := by
    have := polya_smooth.continuous
    fun_prop
  have hbig : (fun u : ℝ => u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)))
      =O[Filter.atTop] fun u => Real.exp (-1 * u) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [poly_le_exp_two_mul_local t (13 / 2 + a), Filter.eventually_ge_atTop (0:ℝ)]
      with u hu hu0
    have h1 : |Phi u| ≤ C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
      have h1' := hC u
      rwa [abs_of_nonneg hu0] at h1'
    have hcomb : Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)) * Real.exp (a * u)
        ≤ Real.exp (-2 * u - t * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hu]
    have hstep0 : Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) ≤ C * Real.exp (-2 * u) := by
      calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)
          ≤ Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))))
              * Real.exp (a * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))
                  * Real.exp (a * u))) := by ring
        _ ≤ Real.exp (t * u ^ 2) * (C * Real.exp (-2 * u - t * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCnn) (Real.exp_pos _).le
        _ = C * Real.exp (-2 * u) := by
            rw [mul_left_comm, ← Real.exp_add,
              show t * u ^ 2 + (-2 * u - t * u ^ 2) = -2 * u by ring]
    have hub : u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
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
    have hbound : u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) ≤ C * Real.exp (-1 * u) := by
      rw [neg_one_mul]
      exact hub.trans hfin
    have hnn : (0:ℝ) ≤ u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (Real.exp_pos (-1 * u))]
    exact hbound
  exact integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn hbig

/-- **The `cosh`-weight is dominated by a Gaussian, exactly**: `cosh(lam·u/N)^m ≤ exp(m·lam²u²/(2N²))`
for every real `u` (`Real.cosh_le_exp_half_sq` raised to the `m`-th power; division-by-zero at
`N = 0` makes both sides equal `1`, so no case split is needed). -/
private theorem Hcosh_weight_le (lam : ℝ) (N m : ℕ) (u : ℝ) :
    Real.cosh (lam * u / N) ^ m ≤ Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) := by
  have hbase : Real.cosh (lam * u / N) ≤ Real.exp ((lam * u / N) ^ 2 / 2) :=
    Real.cosh_le_exp_half_sq _
  calc Real.cosh (lam * u / N) ^ m ≤ (Real.exp ((lam * u / N) ^ 2 / 2)) ^ m :=
        pow_le_pow_left₀ (Real.cosh_pos _).le hbase m
    _ = Real.exp ((m : ℝ) * ((lam * u / N) ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) := by
        congr 1; rw [div_pow]; ring

theorem Hcosh_integrable (t₀ lam : ℝ) (N m : ℕ) (z : ℂ) :
    IntegrableOn (fun u : ℝ =>
      (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := by
  have hmaj := integrable_shift_majorant_local
    (t₀ + (m : ℝ) * lam ^ 2 / (2 * (N : ℝ) ^ 2)) |z.im|
  have hcont : Continuous (fun u : ℝ =>
      (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)) := by
    have := polya_smooth.continuous
    fun_prop
  apply hmaj.mono' hcont.aestronglyMeasurable.restrict
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖(((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)‖
      = (Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * |Phi u| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le m), abs_of_pos (Real.exp_pos _)]
  have h2 : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (|z.im| * u) := by
    have hb := norm_cos_le_local (z * (u : ℂ))
    have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
    rwa [him, abs_mul, abs_of_pos hu0] at hb
  have h3 : (Real.cosh (lam * u / N)) ^ m ≤ Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) :=
    Hcosh_weight_le lam N m u
  rw [h1]
  have hfin : (Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * |Phi u| * ‖Complex.cos (z * (u : ℂ))‖
      ≤ Real.exp ((t₀ + (m : ℝ) * lam ^ 2 / (2 * (N : ℝ) ^ 2)) * u ^ 2) * |Phi u| * Real.exp (|z.im| * u) := by
    have hcomb : Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) * Real.exp (t₀ * u ^ 2)
        = Real.exp ((t₀ + (m : ℝ) * lam ^ 2 / (2 * (N : ℝ) ^ 2)) * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    calc (Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * |Phi u| * ‖Complex.cos (z * (u : ℂ))‖
        ≤ Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) * Real.exp (t₀ * u ^ 2) * |Phi u|
            * Real.exp (|z.im| * u) := by
          gcongr
      _ = Real.exp ((t₀ + (m : ℝ) * lam ^ 2 / (2 * (N : ℝ) ^ 2)) * u ^ 2) * |Phi u| * Real.exp (|z.im| * u) := by
          rw [hcomb]
  exact hfin

/-- **The `z`-derivative of `Hcosh t₀ lam N m` as an integral**, mirroring
`NewmanMonotone.Hstep_hasDerivAt_local` with the `cosh`-weight in place of the polynomial weight
(`T := t₀ + m·lam²/(2N²)` plays the role of `t` there). -/
private theorem Hcosh_hasDerivAt_local (t₀ lam : ℝ) (N m : ℕ) (z₀ : ℂ) :
    Integrable
      (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) ∧
    HasDerivAt (Hcosh t₀ lam N m)
      (∫ u in Set.Ioi (0 : ℝ),
        (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * (-Complex.sin (z₀ * u)) * (u : ℂ)) z₀ := by
  set T : ℝ := t₀ + (m : ℝ) * lam ^ 2 / (2 * (N : ℝ) ^ 2) with hTdef
  set A : ℝ := |z₀.im| + 1 with hAdef
  have hmaj := integrable_majorant_deriv_local T A
  have hFmeas : ∀ᶠ z : ℂ in nhds z₀,
      AEStronglyMeasurable
        (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * Complex.cos (z * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with z
    have hcont : Continuous
        (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * Complex.cos (z * u)) := by
      have := polya_smooth.continuous
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hFint : IntegrableOn
      (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * Complex.cos (z₀ * u))
      (Set.Ioi (0 : ℝ)) := Hcosh_integrable t₀ lam N m z₀
  have hF'meas : AEStronglyMeasurable
      (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : Continuous
        (fun u : ℝ => (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * (-Complex.sin (z₀ * u)) * (u : ℂ)) := by
      have := polya_smooth.continuous
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        ‖(((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * (-Complex.sin (z * u)) * (u : ℂ)‖
          ≤ u * (Real.exp (T * u ^ 2) * |Phi u| * Real.exp (A * u)) := by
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
    have h1 : ‖(((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)‖
        = (Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * |Phi u| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le m), abs_of_pos (Real.exp_pos _)]
    have h2 : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    rw [h1, h2]
    have hweight : (Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) ≤ Real.exp (T * u ^ 2) := by
      have hw := Hcosh_weight_le lam N m u
      have hcomb : Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) * Real.exp (t₀ * u ^ 2)
          = Real.exp (T * u ^ 2) := by
        rw [hTdef, ← Real.exp_add]; ring_nf
      calc (Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2)
          ≤ Real.exp ((m : ℝ) * lam ^ 2 * u ^ 2 / (2 * (N : ℝ) ^ 2)) * Real.exp (t₀ * u ^ 2) :=
            mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
        _ = Real.exp (T * u ^ 2) := hcomb
    calc (Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * |Phi u| * ‖Complex.sin (z * (u : ℂ))‖ * u
        ≤ Real.exp (T * u ^ 2) * |Phi u| * Real.exp (A * u) * u := by
          gcongr
      _ = u * (Real.exp (T * u ^ 2) * |Phi u| * Real.exp (A * u)) := by ring
  have hdiff : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt
          (fun w : ℂ => (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * Complex.cos (w * u))
          ((((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * (-Complex.sin (z * u)) * (u : ℂ)) z := by
    filter_upwards with u z _
    have h1 : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (Complex.cos ∘ (fun w : ℂ => w * (u : ℂ)))
        (-Complex.sin (z * (u : ℂ)) * (u : ℂ)) z :=
      (Complex.hasDerivAt_cos (z * (u : ℂ))).comp z h1
    have h3 := h2.const_mul ((((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u)) : ℂ)
    convert h3 using 1
    · funext y
      simp only [Function.comp_apply]
      push_cast
      ring
    · push_cast
      ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) hFmeas hFint hF'meas hbound hmaj hdiff

theorem Hcosh_differentiable (t₀ lam : ℝ) (N m : ℕ) : Differentiable ℂ (Hcosh t₀ lam N m) := by
  exact fun z₀ => (Hcosh_hasDerivAt_local t₀ lam N m z₀).2.differentiableAt

/-- **The step is the wave door's operator**: `cos((z+ia)u) + cos((z−ia)u) = 2 cos(zu) cosh(au)`, so
`waveAvg (lam/N) (Hcosh m) = 2·Hcosh (m+1)`. -/
theorem waveAvg_Hcosh (t₀ lam : ℝ) (N m : ℕ) :
    waveAvg (lam / N) (Hcosh t₀ lam N m) = fun z => 2 * Hcosh t₀ lam N (m + 1) z := by
  funext z
  show Hcosh t₀ lam N m (z + ((lam / N : ℝ) : ℂ) * I) + Hcosh t₀ lam N m (z - ((lam / N : ℝ) : ℂ) * I)
      = 2 * Hcosh t₀ lam N (m + 1) z
  unfold Hcosh
  rw [← MeasureTheory.integral_add (Hcosh_integrable t₀ lam N m _) (Hcosh_integrable t₀ lam N m _)]
  have hcongr : Set.EqOn
      (fun u : ℝ =>
        (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * Complex.cos ((z + ((lam / N : ℝ) : ℂ) * I) * u)
          + (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * Complex.cos ((z - ((lam / N : ℝ) : ℂ) * I) * u))
      (fun u : ℝ =>
        (2 : ℂ) * ((((Real.cosh (lam * u / N)) ^ (m + 1) * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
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
    show (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * Complex.cos ((z + ((lam / N : ℝ) : ℂ) * I) * u)
          + (((Real.cosh (lam * u / N)) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * Complex.cos ((z - ((lam / N : ℝ) : ℂ) * I) * u)
        = (2 : ℂ) * ((((Real.cosh (lam * u / N)) ^ (m + 1) * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * Complex.cos (z * u))
    rw [← mul_add, hsum, hcosh]
    push_cast
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul]

/-! ## §2 Theorem 5 on the class, and the iteration -/

/-- A fixed complex translation preserves locally uniform convergence (copied as a private helper
from `WaveDoor.tendstoLocallyUniformly_translate`/`DeBruijnBudget.tendstoLocallyUniformly_translate`,
private there). -/
private theorem tendstoLocallyUniformly_translate_local {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly g f atTop) (c : ℂ) :
    TendstoLocallyUniformly (fun k z => g k (z + c)) (fun z => f (z + c)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have hKc : IsCompact ((fun z : ℂ => z + c) '' K) := hK.image (by fun_prop)
  have hUnif := tendstoLocallyUniformly_iff_forall_isCompact.mp hconv _ hKc
  rw [Metric.tendstoUniformlyOn_iff] at hUnif ⊢
  intro ε hε
  filter_upwards [hUnif ε hε] with k hk z hzK
  exact hk (z + c) (Set.mem_image_of_mem _ hzK)

/-- **A conjugation-invariant complex polynomial is the image of a real one** (the same
coefficient-real-part extraction as `XiStripApprox.exists_real_zeroPoly`, generalised off that
specific polynomial). -/
private theorem exists_real_of_conj_inv {R : ℂ[X]} (hR : R.map (starRingEnd ℂ) = R) :
    ∃ S : ℝ[X], S.map (algebraMap ℝ ℂ) = R := by
  classical
  set S : ℝ[X] := ∑ k ∈ Finset.range (R.natDegree + 1), Polynomial.C (R.coeff k).re * Polynomial.X ^ k
    with hSdef
  refine ⟨S, ?_⟩
  apply Polynomial.ext
  intro j
  have hScoeff : S.coeff j = (R.coeff j).re := by
    rw [hSdef, Polynomial.finset_sum_coeff]
    by_cases hj : j ∈ Finset.range (R.natDegree + 1)
    · rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro k _ hkj
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
      · intro hnj
        exact absurd hj hnj
    · have hjdeg : R.natDegree < j := by
        simp only [Finset.mem_range, not_lt] at hj
        omega
      have hzero : R.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hjdeg
      rw [hzero]
      simp only [Complex.zero_re]
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : k ≠ j := by
        intro hkj'
        rw [hkj'] at hk
        exact hj hk
      have hjk : j ≠ k := Ne.symm hkj
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk]
  rw [Polynomial.coeff_map, hScoeff, Complex.coe_algebraMap]
  have hconjcoeff : (starRingEnd ℂ) (R.coeff j) = R.coeff j := by
    have h := congrArg (fun p : ℂ[X] => p.coeff j) hR
    simp only [Polynomial.coeff_map] at h
    exact h
  exact Complex.conj_eq_iff_re.mp hconjcoeff

/-- **de Bruijn's Theorem 5 on the class:** `StripApprox Δ f`, `0 < a ≤ Δ` ⟹ `StripApprox √(Δ² − a²) (waveAvg a f)`. The approximants
are `p_k(z + ia) + p_k(z − ia) = 2 Σ_j (−1)^j a^{2j} p_k^{(2j)}(z)/(2j)!`, real polynomials (Taylor), with roots in the shrunk strip by
`real_poly_waveAvg_strip`. -/
theorem stripApprox_waveAvg {Δ a : ℝ} (ha : 0 < a) (haΔ : a ≤ Δ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : StripApprox Δ f) : StripApprox (Real.sqrt (Δ ^ 2 - a ^ 2)) (waveAvg a f) := by
  obtain ⟨p, hroots, hconv⟩ := h
  have hpk_ne : ∀ k, p k ≠ 0 := by
    intro k hpk0
    have hzero : aeval (((Δ + 1 : ℝ) : ℂ) * I) (p k) = 0 := by rw [hpk0]; simp
    have hbound := hroots k _ hzero
    have him : (((Δ + 1 : ℝ) : ℂ) * I).im = Δ + 1 := by simp [Complex.mul_im]
    rw [him, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Δ + 1)] at hbound
    linarith
  set Q : ℕ → ℂ[X] := fun k => (p k).map (algebraMap ℝ ℂ) with hQdef
  have haevalQ : ∀ k w, aeval w (p k) = (Q k).eval w := fun k w => by
    rw [hQdef]; dsimp only; rw [Polynomial.aeval_def, Polynomial.eval_map]
  have hQconjmap : ∀ k, (Q k).map (starRingEnd ℂ) = Q k := by
    intro k
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp [Complex.conj_ofReal]
    rw [hQdef]; dsimp only
    rw [Polynomial.map_map, hcomp]
  set R : ℕ → ℂ[X] := fun k => (Q k).comp (X + C ((a : ℂ) * I)) + (Q k).comp (X - C ((a : ℂ) * I))
    with hRdef
  have hmapplusI : (X + C ((a : ℂ) * I)).map (starRingEnd ℂ) = X - C ((a : ℂ) * I) := by
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    have hconj : (starRingEnd ℂ) ((a : ℂ) * I) = -((a : ℂ) * I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, Polynomial.C_neg, sub_eq_add_neg]
  have hmapminusI : (X - C ((a : ℂ) * I)).map (starRingEnd ℂ) = X + C ((a : ℂ) * I) := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hconj : (starRingEnd ℂ) ((a : ℂ) * I) = -((a : ℂ) * I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, Polynomial.C_neg, sub_neg_eq_add]
  have hRconj : ∀ k, (R k).map (starRingEnd ℂ) = R k := by
    intro k
    rw [hRdef]; dsimp only
    rw [Polynomial.map_add, Polynomial.map_comp, Polynomial.map_comp, hQconjmap, hmapplusI, hmapminusI]
    ring
  choose q hq using fun k => exists_real_of_conj_inv (hRconj k)
  have hqeval : ∀ k z, aeval z (q k) = aeval (z + (a : ℂ) * I) (p k) + aeval (z - (a : ℂ) * I) (p k) := by
    intro k z
    have h1 : aeval z (q k) = (R k).eval z := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq k]
    rw [h1, hRdef]
    dsimp only
    rw [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_comp]
    have hXaI : (X + C ((a : ℂ) * I)).eval z = z + (a : ℂ) * I := by simp
    have hXmaI : (X - C ((a : ℂ) * I)).eval z = z - (a : ℂ) * I := by simp
    rw [hXaI, hXmaI, ← haevalQ k (z + (a : ℂ) * I), ← haevalQ k (z - (a : ℂ) * I)]
  refine ⟨q, ?_, ?_⟩
  · intro k z hz
    rw [hqeval k z] at hz
    exact real_poly_waveAvg_strip (p k) (hpk_ne k) Δ a ha haΔ (hroots k) z hz
  · have hconv1 : TendstoLocallyUniformly (fun k z => aeval (z + (a : ℂ) * I) (p k))
        (fun z => f (z + (a : ℂ) * I)) atTop :=
      tendstoLocallyUniformly_translate_local hconv ((a : ℂ) * I)
    have hconv2 : TendstoLocallyUniformly (fun k z => aeval (z - (a : ℂ) * I) (p k))
        (fun z => f (z - (a : ℂ) * I)) atTop := by
      have := tendstoLocallyUniformly_translate_local hconv (-(a : ℂ) * I)
      simpa [sub_eq_add_neg] using this
    have hsum : TendstoLocallyUniformly
        (fun k z => aeval (z + (a : ℂ) * I) (p k) + aeval (z - (a : ℂ) * I) (p k))
        (fun z => f (z + (a : ℂ) * I) + f (z - (a : ℂ) * I)) atTop :=
      hconv1.add hconv2
    have heq : (fun k z => aeval (z + (a : ℂ) * I) (p k) + aeval (z - (a : ℂ) * I) (p k))
        = fun k z => aeval z (q k) := by
      funext k z; exact (hqeval k z).symm
    rw [heq] at hsum
    show TendstoLocallyUniformly (fun k z => aeval z (q k)) (waveAvg a f) atTop
    unfold waveAvg
    exact hsum

/-- Each approximant stays in the (shrinking) class: after `m` steps of size `lam/N`, strip `√(Δ² − m(lam/N)²)`. -/
theorem stripApprox_Hcosh (t₀ lam : ℝ) (hlam : 0 < lam) (N : ℕ) (hN : 0 < N) {Δ : ℝ}
    (h : StripApprox Δ (H t₀)) (m : ℕ) (hm : (m : ℝ) * (lam / N) ^ 2 ≤ Δ ^ 2) :
    StripApprox (Real.sqrt (Δ ^ 2 - m * (lam / N) ^ 2)) (Hcosh t₀ lam N m) := by
  induction m with
  | zero =>
    have heq : Δ ^ 2 - ((0 : ℕ) : ℝ) * (lam / N) ^ 2 = Δ ^ 2 := by push_cast; ring
    rw [heq, Real.sqrt_sq_eq_abs, Hcosh_zero]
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
    have hwave := stripApprox_waveAvg ha haΔm (Hcosh_differentiable t₀ lam N m) hstep
    rw [waveAvg_Hcosh t₀ lam N m] at hwave
    have hconst := stripApprox_mul (stripApprox_const _ (Real.sqrt_nonneg _) (1 / 2)) hwave
    have heqfun : (fun z => ((1 / 2 : ℝ) : ℂ) * (2 * Hcosh t₀ lam N (m + 1) z))
        = Hcosh t₀ lam N (m + 1) := by
      funext z; push_cast; ring
    rw [heqfun] at hconst
    have hfinal : Real.sqrt (Δm ^ 2 - (lam / N) ^ 2)
        = Real.sqrt (Δ ^ 2 - ((m : ℝ) + 1) * (lam / N) ^ 2) := by
      rw [hΔmsq]; congr 1; ring
    rw [hfinal] at hconst
    have hcast : ((↑(m + 1) : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact hconst

/-! ## §3 The limit -/

/-- **The quadratic lower bound for `cosh`**: `1 + x²/2 ≤ cosh x` (the first two terms of the
`cosh` power series, the rest nonnegative — even powers of a real number). -/
private theorem one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hsum := Real.hasSum_cosh x
  have hle := hsum.summable.sum_le_tsum (Finset.range 2)
    (fun i _ => div_nonneg ((even_two_mul i).pow_nonneg x) (by positivity))
  rw [hsum.tsum_eq] at hle
  have heq : (Finset.range 2).sum (fun i => x ^ (2 * i) / ((2 * i).factorial : ℝ)) = 1 + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [heq] at hle

/-- **The Trotter term is exactly dominated**: `cosh(lam·u/(N+1))^{(N+1)²}·e^{t₀u²}` lies in
`[0, e^{(t₀+lam²/2)u²}]`, so its distance to `e^{(t₀+lam²/2)u²}` is at most `e^{(t₀+lam²/2)u²}`
itself (`Real.cosh_le_exp_half_sq` raised to the `(N+1)²`-th power gives the exact bound,
`((N+1)²·((lam·u/(N+1))²/2) = lam²u²/2` independently of `N`). -/
private theorem Hcosh_diag_diff_dominated (t₀ lam : ℝ) (N : ℕ) (u : ℝ) :
    |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
        - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)|
      ≤ Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2) := by
  have hw := Hcosh_weight_le lam (N + 1) ((N + 1) ^ 2) u
  push_cast at hw
  have hsimplify : ((N : ℝ) + 1) ^ 2 * lam ^ 2 * u ^ 2 / (2 * ((N : ℝ) + 1) ^ 2) = lam ^ 2 * u ^ 2 / 2 := by
    have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hsimplify] at hw
  have hAle : Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
      ≤ Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2) := by
    calc Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
        ≤ Real.exp (lam ^ 2 * u ^ 2 / 2) * Real.exp (t₀ * u ^ 2) :=
          mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
      _ = Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2) := by rw [← Real.exp_add]; ring_nf
  have hA0 : 0 ≤ Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- The diagonal difference integrand is integrable, dominated by `e^{(t₀+lam²/2)u²}|Φ(u)|e^{Ru}`. -/
private theorem Hcosh_diag_diff_integrable (t₀ lam : ℝ) (N : ℕ) (R : ℝ) :
    IntegrableOn (fun u : ℝ =>
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)|
        * |Phi u| * Real.exp (R * u)) (Set.Ioi (0 : ℝ)) := by
  have hg := integrable_shift_majorant_local (t₀ + lam ^ 2 / 2) R
  have hmeas : AEStronglyMeasurable (fun u : ℝ =>
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)|
        * |Phi u| * Real.exp (R * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have := polya_smooth.continuous
    fun_prop
  apply hg.mono' hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u _
  have hb := Hcosh_diag_diff_dominated t₀ lam N u
  have hnn : (0 : ℝ) ≤
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)| * |Phi u| * Real.exp (R * u) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  gcongr

/-- **The pointwise Trotter limit**: `cosh(lam·u/(N+1))^{(N+1)²}·e^{t₀u²} → e^{(t₀+lam²/2)u²}`,
squeezed between `(1 + lam²u²/(2(N+1)²))^{(N+1)²}` (which tends to `e^{lam²u²/2}` by
`Real.tendsto_one_add_div_pow_exp` composed with `(N+1)² → ∞`) and the exact constant upper bound
`e^{lam²u²/2}` from `Real.cosh_le_exp_half_sq`. -/
private theorem tendsto_Hcosh_pointwise (t₀ lam u : ℝ) :
    Tendsto (fun N : ℕ => Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2))
      atTop (𝓝 (Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2))) := by
  set c : ℝ := lam ^ 2 * u ^ 2 / 2 with hcdef
  have h1 : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hk_atTop : Tendsto (fun N : ℕ => (N + 1) ^ 2) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n => Nat.le_self_pow (by norm_num) (n + 1)) h1
  have hlower_tendsto : Tendsto (fun N : ℕ => (1 + c / ((N + 1) ^ 2 : ℕ)) ^ (N + 1) ^ 2)
      atTop (𝓝 (Real.exp c)) :=
    (Real.tendsto_one_add_div_pow_exp c).comp hk_atTop
  have hlower_le : ∀ N : ℕ,
      (1 + c / ((N + 1) ^ 2 : ℕ)) ^ (N + 1) ^ 2 ≤ Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 := by
    intro N
    have hbase_eq : (1 : ℝ) + c / ((N + 1) ^ 2 : ℕ) = 1 + (lam * u / (N + 1)) ^ 2 / 2 := by
      rw [hcdef]
      have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hbase_eq]
    have hnn : (0 : ℝ) ≤ 1 + (lam * u / (N + 1)) ^ 2 / 2 := by positivity
    exact pow_le_pow_left₀ hnn (one_add_sq_div_two_le_cosh _) _
  have hupper_le : ∀ N : ℕ,
      Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 ≤ Real.exp c := by
    intro N
    have hw := Hcosh_weight_le lam (N + 1) ((N + 1) ^ 2) u
    push_cast at hw
    have hsimplify : ((N : ℝ) + 1) ^ 2 * lam ^ 2 * u ^ 2 / (2 * ((N : ℝ) + 1) ^ 2) = c := by
      rw [hcdef]
      have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rwa [hsimplify] at hw
  have hsqueeze : Tendsto (fun N : ℕ => Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2)
      atTop (𝓝 (Real.exp c)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds
      (Filter.Eventually.of_forall hlower_le) (Filter.Eventually.of_forall hupper_le)
  have hcomb : Real.exp c * Real.exp (t₀ * u ^ 2) = Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2) := by
    rw [hcdef, ← Real.exp_add]; ring_nf
  have := hsqueeze.mul_const (Real.exp (t₀ * u ^ 2))
  rwa [hcomb] at this

/-- **The diagonal difference integral tends to `0`.** Dominated convergence with the pointwise
limit `tendsto_Hcosh_pointwise` and the exact bound `Hcosh_diag_diff_dominated`. -/
private theorem tendsto_Hcosh_diag_diff_integral_zero (t₀ lam R : ℝ) :
    Tendsto (fun N : ℕ => ∫ u in Set.Ioi (0 : ℝ),
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)|
        * |Phi u| * Real.exp (R * u)) atTop (𝓝 0) := by
  have hbound_int : IntegrableOn
      (fun u : ℝ => Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2) * |Phi u| * Real.exp (R * u))
      (Set.Ioi (0 : ℝ)) := integrable_shift_majorant_local (t₀ + lam ^ 2 / 2) R
  have hmeas : ∀ᶠ N : ℕ in atTop, AEStronglyMeasurable (fun u : ℝ =>
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)|
        * |Phi u| * Real.exp (R * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with N
    have := polya_smooth.continuous
    fun_prop
  have hle : ∀ᶠ N : ℕ in atTop, ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ‖|Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)| * |Phi u| * Real.exp (R * u)‖
        ≤ Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2) * |Phi u| * Real.exp (R * u) := by
    filter_upwards with N
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u _
    have hb := Hcosh_diag_diff_dominated t₀ lam N u
    have hnn : (0 : ℝ) ≤
        |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
            - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)| * |Phi u| * Real.exp (R * u) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    gcongr
  have hlim : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun N : ℕ => |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)| * |Phi u| * Real.exp (R * u)) atTop (𝓝 0) := by
    filter_upwards with u
    have h1 := tendsto_Hcosh_pointwise t₀ lam u
    have h2 : Tendsto (fun N : ℕ => Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
        - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)) atTop (𝓝 0) := by
      have := h1.sub (tendsto_const_nhds (x := Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)))
      simpa using this
    have h3 : Tendsto (fun N : ℕ => |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
        - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)|) atTop (𝓝 0) := by
      have := h2.abs
      simpa using this
    have := h3.mul_const (|Phi u| * Real.exp (R * u))
    simpa [mul_assoc] using this
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2) * |Phi u| * Real.exp (R * u)) hmeas hle hbound_int hlim
  rwa [MeasureTheory.integral_zero] at hDCT

/-- **`Hcosh` diagonal minus `H`** as a single integral. -/
private theorem Hcosh_diag_sub_integral (t₀ lam : ℝ) (N : ℕ) (z : ℂ) :
    Hcosh t₀ lam (N + 1) ((N + 1) ^ 2) z - H (t₀ + lam ^ 2 / 2) z = ∫ u in Set.Ioi (0 : ℝ),
      (((Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)) * Phi u : ℝ) : ℂ)
        * Complex.cos (z * u) := by
  unfold Hcosh H
  rw [← MeasureTheory.integral_sub (Hcosh_integrable t₀ lam (N + 1) ((N + 1) ^ 2) z)
    (integrable_integrand (t₀ + lam ^ 2 / 2) z)]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u _
  push_cast
  ring

/-- **The uniform distance bound**, `z`-independent, for `‖z‖ ≤ R`. -/
private theorem Hcosh_diag_dist_le {t₀ lam : ℝ} {N : ℕ} {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖Hcosh t₀ lam (N + 1) ((N + 1) ^ 2) z - H (t₀ + lam ^ 2 / 2) z‖ ≤ ∫ u in Set.Ioi (0 : ℝ),
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)|
        * |Phi u| * Real.exp (R * u) := by
  rw [Hcosh_diag_sub_integral]
  apply MeasureTheory.norm_integral_le_of_norm_le (Hcosh_diag_diff_integrable t₀ lam N R)
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖((((Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
        - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)) * Phi u : ℝ)) : ℂ)‖
      = |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)| * |Phi u| := by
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
private theorem tendsto_Hcosh_uniformlyOn_closedBall (t₀ lam R : ℝ) :
    TendstoUniformlyOn (fun N z => Hcosh t₀ lam (N + 1) ((N + 1) ^ 2) z) (H (t₀ + lam ^ 2 / 2)) atTop
      (Metric.closedBall (0 : ℂ) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hD := tendsto_Hcosh_diag_diff_integral_zero t₀ lam R
  have hev : ∀ᶠ N : ℕ in atTop, (∫ u in Set.Ioi (0 : ℝ),
      |Real.cosh (lam * u / (N + 1)) ^ (N + 1) ^ 2 * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + lam ^ 2 / 2) * u ^ 2)|
        * |Phi u| * Real.exp (R * u)) < ε :=
    hD.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hev] with N hN z hz
  have hzR : ‖z‖ ≤ R := by
    have hmem := Metric.mem_closedBall.mp hz
    rwa [dist_eq_norm, sub_zero] at hmem
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt (Hcosh_diag_dist_le hzR) hN

/-- **The Trotter limit:** `cosh(lam·u/(N+1))^{(N+1)²} → e^{lam²u²/2}` pointwise, dominated by `e^{lam²u²/2}`
(`Real.cosh_le_exp_half_sq`), so the diagonal approximants converge to `H (t₀ + lam²/2)` locally uniformly. -/
theorem tendsto_Hcosh_diag (t₀ lam : ℝ) :
    TendstoLocallyUniformly (fun N : ℕ => Hcosh t₀ lam (N + 1) ((N + 1) ^ 2)) (H (t₀ + lam ^ 2 / 2)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (tendsto_Hcosh_uniformlyOn_closedBall t₀ lam (max r 0)).mono
    (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))

/-- **de Bruijn's Theorem 13 on the class.** -/
theorem deBruijn_strip {Δ : ℝ} (t₀ lam : ℝ) (hlam : 0 < lam) (hΔ : lam ≤ Δ) (h : StripApprox Δ (H t₀)) :
    StripApprox (Real.sqrt (Δ ^ 2 - lam ^ 2)) (H (t₀ + lam ^ 2 / 2)) := by
  have hlam2 : lam ^ 2 ≤ Δ ^ 2 := by nlinarith [hlam, hΔ]
  have hg : ∀ N : ℕ, StripApprox (Real.sqrt (Δ ^ 2 - lam ^ 2)) (Hcosh t₀ lam (N + 1) ((N + 1) ^ 2)) := by
    intro N
    have hNpos : 0 < N + 1 := Nat.succ_pos N
    have heq : (((N + 1) ^ 2 : ℕ) : ℝ) * (lam / ((N + 1 : ℕ) : ℝ)) ^ 2 = lam ^ 2 := by
      have hne : (((N + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    have hm : (((N + 1) ^ 2 : ℕ) : ℝ) * (lam / ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ Δ ^ 2 := by rw [heq]; exact hlam2
    have hstep := stripApprox_Hcosh t₀ lam hlam (N + 1) hNpos h ((N + 1) ^ 2) hm
    rwa [heq] at hstep
  exact stripApprox_of_tendstoLocallyUniformly hg (tendsto_Hcosh_diag t₀ lam)

/-! ## §4 de Bruijn's theorem for ζ, sharp, with no citation -/

/-- `H 0 = c·Xi_line` with `c` REAL and nonzero (`H_zero_eq_XiLine` gives `c : ℂ`; both sides are real on the real axis and `Xi_line 0 = ξ(½) ≠ 0`). -/
theorem H_zero_eq_real_mul_XiLine : ∃ c : ℝ, c ≠ 0 ∧ ∀ z : ℂ, H 0 z = (c : ℂ) * Xi_line z := by
  obtain ⟨c, hc0, hc⟩ := H_zero_eq_XiLine RiemannHypothesis.PolyaKernel.polyaTransform_holds
  have hXi0 : Xi_line (0 : ℂ) = RiemannHypothesis.Xi.xi (1 / 2 : ℂ) := by
    unfold Xi_line
    norm_num
  have hxihalf_im : (RiemannHypothesis.Xi.xi (1 / 2 : ℂ)).im = 0 := by
    have hconjhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [map_div₀, map_one, map_ofNat]
    have h := RiemannHypothesis.Xi.xi_conj (1 / 2 : ℂ)
    rw [hconjhalf] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hxihalf_ne : RiemannHypothesis.Xi.xi (1 / 2 : ℂ) ≠ 0 := by
    intro hzero
    have him := RiemannHypothesis.xiZero_im_ne_zero hzero
    exact him (by norm_num)
  have hX0_im : (Xi_line (0 : ℂ)).im = 0 := by rw [hXi0]; exact hxihalf_im
  have hX0_ne : Xi_line (0 : ℂ) ≠ 0 := by rw [hXi0]; exact hxihalf_ne
  have hX0_re_ne : (Xi_line (0 : ℂ)).re ≠ 0 := by
    intro hre
    exact hX0_ne (Complex.ext hre hX0_im)
  have hH0 : (H 0 (0 : ℂ)).im = 0 := by
    have h0 := H_real_on_real 0 0
    simpa using h0
  have hc_at0 : H 0 (0 : ℂ) = c * Xi_line (0 : ℂ) := hc 0
  have him_eq : (0 : ℝ) = c.im * (Xi_line (0 : ℂ)).re := by
    have h1 := congrArg Complex.im hc_at0
    rw [hH0, Complex.mul_im, hX0_im, mul_zero, zero_add] at h1
    exact h1
  have hc_im : c.im = 0 := (mul_eq_zero.mp him_eq.symm).resolve_right hX0_re_ne
  have hc_eq : ((c.re : ℝ) : ℂ) = c := Complex.ext (by simp) (by simp [hc_im])
  have hc_re_ne : c.re ≠ 0 := by
    intro hre
    exact hc0 (by rw [← hc_eq, hre]; simp)
  exact ⟨c.re, hc_re_ne, fun z => by rw [hc z, hc_eq]⟩

theorem stripApprox_half_H_zero : StripApprox (1 / 2) (H 0) := by
  obtain ⟨c, _, hc⟩ := H_zero_eq_real_mul_XiLine
  have h := stripApprox_mul (stripApprox_const (1 / 2) (by norm_num) c) stripApprox_half_Xi_line
  have heq : H 0 = fun z => (c : ℂ) * Xi_line z := funext hc
  rw [heq]
  exact h

/-- **de Bruijn 1950 for ζ, in the tree's normalisation:** `H (1/8)` is a limit of real-rooted polynomials. -/
theorem realRootedApprox_H_eighth : RealRootedApprox (H (1 / 8)) := by
  have h := deBruijn_strip (Δ := 1 / 2) 0 (1 / 2) (by norm_num) le_rfl stripApprox_half_H_zero
  have h1 : (1 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 = 0 := by norm_num
  have h2 : (0 : ℝ) + (1 / 2 : ℝ) ^ 2 / 2 = 1 / 8 := by norm_num
  rw [h1, Real.sqrt_zero, h2] at h
  exact realRootedApprox_of_stripApprox_zero h

theorem eighth_mem_realRootedTimes : (1 / 8 : ℝ) ∈ RealRootedTimes := by
  exact mem_realRootedTimes_of_approx realRootedApprox_H_eighth

/-- `Λ ≤ ⅛` (our normalisation; `= ½` in Rodgers–Tao's). -/
theorem lambda_le_eighth : Lambda ≤ 1 / 8 := by
  have hmem : (1 : ℝ) / 8 ∈ RealRootedTimes := eighth_mem_realRootedTimes
  unfold Lambda
  by_cases hbdd : BddBelow RealRootedTimes
  · exact csInf_le hbdd hmem
  · rw [Real.sInf_of_not_bddBelow hbdd]
    norm_num

/-- Real-rooted for every `t ≥ ⅛` (Newman on the class + Hurwitz). -/
theorem deBruijnLargeTime_sharp : ∀ t : ℝ, 1 / 8 ≤ t → t ∈ RealRootedTimes := by
  intro t ht
  exact mem_realRootedTimes_of_approx (newmanMonotone_approx ht realRootedApprox_H_eighth)

/-- **`DeBruijnLargeTime` holds — no citation.** -/
theorem deBruijnLargeTime_holds : DeBruijnLargeTime := by
  intro t ht
  exact deBruijnLargeTime_sharp t (by linarith)

/-- **The door with one classical citation left:** `NewmanMonotone → Λ ≤ 0 → RH`. -/
theorem rh_of_lambda_nonpos'' (hN : NewmanMonotone) (h : Lambda ≤ 0) : RiemannHypothesis.RiemannHypothesis :=
  rh_of_lambda_nonpos' hN deBruijnLargeTime_holds h

end

end RHClose.DeBruijnStrip
