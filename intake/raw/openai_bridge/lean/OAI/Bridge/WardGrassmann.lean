import OAI.Bridge.CMTower
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The Ward-renormalized Grassmann product, and RH from its convergence (2026-10-22)

The Grassmann (fermionic) product over the primes is the partial Euler product of `1/ζ`,
`∏_{p<n} (1 − p^{−s}) = Σ_{d squarefree, p | d ⇒ p < n} μ(d) d^{−s}` (Pauli exclusion: each prime at most once; the
fermion sign is `μ`). On `Re s ≤ 1` it diverges, because of the photon: `ζ`'s pole gives the prime sum
`Σ_{p<n} p^{−s}` the growing term `∫ t^{−s}/log t`. The Ward counterterm subtracts exactly that term:

  `K_L(s) = ∫₀^L (e^{(1−s)u} − e^{−u})/u du = ∫₁^{e^L} (t^{−s} − t^{−2})/log t dt`,

and the Ward product is `R_n(s) = ∏_{p<n}(1 − p^{−s}) · e^{K_{log n}(s)}`.

* `wardCounter_differentiable` (**proved**): `K_L` is entire in `s` for every `L ≥ 0`. So every `R_n` is entire.
* `frullani` (**proved**, the closed form): for `Re s > 1`, `∫₀^∞ (e^{(1−s)u} − e^{−u})/u du = −log(s − 1)`. Proved by
  differentiating under the integral (`−1/(s−1)`) and matching at `s = 2`.
* `tendsto_wardCounter`, `tendsto_wardProduct` (**proved**): on `Re s > 1`,
  `e^{K_{log n}(s)} → e^{−log(s−1)} = 1/(s − 1)` and `R_n(s) → 1/((s − 1) ζ(s))`. The photon pole of `ζ` becomes the
  explicit factor `1/(s−1)`: the regularized `(s − 1)ζ(s)` (`Z`, entire, `Z(1) = 1`) is what the Ward product inverts.
* `WardConvergence` (**the named open input**): the Ward products converge locally uniformly on `Re s > ½`.
* `zeta_ne_zero_of_wardConvergence`, `riemannHypothesis_of_wardConvergence` (**proved**): the limit `F` is analytic on
  `Re s > ½` (uniform limit of entire functions), `F·Z = 1` on `Re s > 1`, hence on `Re s > ½` (identity theorem), so `ζ`
  has no zeros there. Mathlib's `RiemannHypothesis` follows (`CMTower.riemannHypothesis_of_zeta_ne_zero`).

Status of the input. It is RH-equivalent: RH gives it by the classical explicit formula (not formalized here).
Numerics (`side-session-notes/.../grassmann_ward/`) use the counterterm `exp(li(P^{1−s}))`. Differentiating in `s` shows
`e^{K_{log P}(s)} = exp(li(P^{1−s})) · e^{E₁(log P)}/(s − 1)` exactly (`E₁(log P) → 0`), so the two products differ by the
fixed factor `≈ 1/(s − 1)`. With that counterterm the Gaussian-window mean of `|∏_{p≤P}(1 − p^{−s}) e^{li(P^{1−s})}|²`
converges to `∫|1/ζ(σ + iy)|² e^{−y²}` at `σ = 0.75, 0.6, 0.55` and decreases toward it at `σ = ½`, up to `P = 10⁷`,
while the unrenormalized product reaches `10¹⁶⁸`.
-/

namespace OAI

noncomputable section
open Complex MeasureTheory Filter Topology Set
open scoped Interval

namespace Bridge.WardGrassmann

/-! ## The counterterm -/

/-- The Ward integrand `(e^{(1−s)u} − e^{−u})/u`. -/
def wardIntegrand (s : ℂ) (u : ℝ) : ℂ := (cexp ((1 - s) * u) - cexp (-(u : ℂ))) / u

/-- **The Ward counterterm** `K_L(s) = ∫₀^L (e^{(1−s)u} − e^{−u})/u du`. -/
def wardCounter (L : ℝ) (s : ℂ) : ℂ := ∫ u in (0 : ℝ)..L, wardIntegrand s u

theorem norm_exp_sub_one_le' (z : ℂ) : ‖cexp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  simpa using h

theorem wardIntegrand_eq (s : ℂ) {u : ℝ} (hu : u ≠ 0) :
    wardIntegrand s u = cexp (-(u : ℂ)) * ((cexp ((2 - s) * u) - 1) / u) := by
  unfold wardIntegrand
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  rw [mul_div_assoc', mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  ring

/-- `‖(e^{(1−s)u} − e^{−u})/u‖ ≤ ‖2 − s‖ e^{(‖2 − s‖ − 1)u}` for `u > 0`. -/
theorem norm_wardIntegrand_le (s : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖wardIntegrand s u‖ ≤ ‖2 - s‖ * Real.exp ((‖2 - s‖ - 1) * u) := by
  rw [wardIntegrand_eq s hu.ne', norm_mul, norm_div, Complex.norm_exp]
  have h1 : (-(u : ℂ)).re = -u := by simp
  rw [h1]
  have h2 := norm_exp_sub_one_le' ((2 - s) * u)
  have hnu : ‖((2 - s) * u : ℂ)‖ = ‖2 - s‖ * u := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
  rw [hnu] at h2
  have hun : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg hu.le]
  rw [hun]
  calc Real.exp (-u) * (‖cexp ((2 - s) * u) - 1‖ / u)
      ≤ Real.exp (-u) * (‖2 - s‖ * u * Real.exp (‖2 - s‖ * u) / u) := by
        gcongr
    _ = ‖2 - s‖ * Real.exp ((‖2 - s‖ - 1) * u) := by
        rw [show (‖2 - s‖ - 1) * u = -u + ‖2 - s‖ * u by ring, Real.exp_add]
        field_simp

theorem wardIntegrand_measurable (s : ℂ) : Measurable (wardIntegrand s) := by
  unfold wardIntegrand
  fun_prop

/-- The derivative in `s`, for `u ≠ 0`. -/
theorem hasDerivAt_wardIntegrand {u : ℝ} (hu : u ≠ 0) (s : ℂ) :
    HasDerivAt (fun s => wardIntegrand s u) (-cexp ((1 - s) * u)) s := by
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have h1 : HasDerivAt (fun z : ℂ => (1 - z) * (u : ℂ)) (-(u : ℂ)) s := by
    simpa using ((hasDerivAt_id s).const_sub 1).mul_const (u : ℂ)
  have h2 := ((h1.cexp).sub_const (cexp (-(u : ℂ)))).div_const (u : ℂ)
  have e : cexp ((1 - s) * u) * -(u : ℂ) / u = -cexp ((1 - s) * u) := by field_simp
  rw [e] at h2
  exact h2

/-- **The counterterm is entire** for `L ≥ 0`. -/
theorem wardCounter_differentiable {L : ℝ} (hL : 0 ≤ L) : Differentiable ℂ (wardCounter L) := by
  intro s₀
  have hΙ : Ι (0 : ℝ) L = Ioc 0 L := uIoc_of_le hL
  set B : ℝ := Real.exp ((‖s₀‖ + 2) * L)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := L) (F := fun s u => wardIntegrand s u)
    (F' := fun s u => -cexp ((1 - s) * u)) (x₀ := s₀) (bound := fun _ => B)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (wardIntegrand_measurable s).aestronglyMeasurable)
    ?_ (by fun_prop : Measurable fun u : ℝ => -cexp ((1 - s₀) * u)).aestronglyMeasurable ?_
    intervalIntegrable_const ?_
  · exact key.2.differentiableAt
  · -- integrable at `s₀`: bounded on `(0, L]`
    rw [intervalIntegrable_iff, hΙ]
    refine Measure.integrableOn_of_bounded (M := ‖2 - s₀‖ * Real.exp (|‖2 - s₀‖ - 1| * L))
      (by simp) (wardIntegrand_measurable s₀).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun u hu => (norm_wardIntegrand_le s₀ hu.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    calc (‖2 - s₀‖ - 1) * u ≤ |‖2 - s₀‖ - 1| * u :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hu.1.le
      _ ≤ |‖2 - s₀‖ - 1| * L := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
  · refine Eventually.of_forall fun u hu s hs => ?_
    rw [hΙ] at hu
    rw [norm_neg, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((1 - s) * (u : ℂ)).re = (1 - s.re) * u := by simp
    rw [hre]
    have hs' : ‖s‖ < ‖s₀‖ + 1 := by
      have := norm_sub_norm_le s s₀
      rw [Metric.mem_ball, dist_eq_norm] at hs
      linarith
    have hsre : -‖s‖ ≤ s.re := by
      have := Complex.abs_re_le_norm s
      linarith [neg_abs_le s.re]
    calc (1 - s.re) * u ≤ (1 + ‖s‖) * u := by
          exact mul_le_mul_of_nonneg_right (by linarith) hu.1.le
      _ ≤ (‖s₀‖ + 2) * L := by
          apply mul_le_mul (by linarith) hu.2 hu.1.le (by positivity)
  · refine Eventually.of_forall fun u hu s _ => ?_
    rw [hΙ] at hu
    exact hasDerivAt_wardIntegrand hu.1.ne' s

/-! ## The closed form (Frullani) -/

/-- The half-plane `Re s > 1`. -/
abbrev D1 : Set ℂ := {s : ℂ | 1 < s.re}

theorem isOpen_D1 : IsOpen D1 := isOpen_lt continuous_const Complex.continuous_re

/-- The Ward integrand is integrable on `(0, ∞)` for `Re s > 1`. -/
theorem integrableOn_wardIntegrand {s : ℂ} (hs : 1 < s.re) : IntegrableOn (wardIntegrand s) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := ‖2 - s‖ * Real.exp |‖2 - s‖ - 1|)
      (by simp) (wardIntegrand_measurable s).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun u hu => (norm_wardIntegrand_le s hu.1).trans ?_
    gcongr
    calc (‖2 - s‖ - 1) * u ≤ |‖2 - s‖ - 1| * u := mul_le_mul_of_nonneg_right (le_abs_self _) hu.1.le
      _ ≤ |‖2 - s‖ - 1| := by
          have := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg (‖2 - s‖ - 1))
          simpa using this
  · have hb : 0 < s.re - 1 := by linarith
    have hg : IntegrableOn (fun u : ℝ => Real.exp (-(s.re - 1) * u) + Real.exp (-1 * u)) (Ioi 1) :=
      (exp_neg_integrableOn_Ioi 1 hb).add (exp_neg_integrableOn_Ioi 1 one_pos)
    refine hg.mono' (wardIntegrand_measurable s).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun u (hu : 1 < u) => ?_
    have hu0 : 0 < u := by linarith
    unfold wardIntegrand
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    calc ‖cexp ((1 - s) * u) - cexp (-(u : ℂ))‖ / u
        ≤ ‖cexp ((1 - s) * u) - cexp (-(u : ℂ))‖ := div_le_self (norm_nonneg _) hu.le
      _ ≤ ‖cexp ((1 - s) * u)‖ + ‖cexp (-(u : ℂ))‖ := norm_sub_le _ _
      _ = Real.exp (-(s.re - 1) * u) + Real.exp (-1 * u) := by
          rw [Complex.norm_exp, Complex.norm_exp]
          congr 1 <;> [congr 1; congr 1] <;> simp

/-- `I(s) = ∫₀^∞ (e^{(1−s)u} − e^{−u})/u du`. -/
def wardLimit (s : ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), wardIntegrand s u

/-- `I'(s) = −1/(s − 1)` on `Re s > 1`. -/
theorem hasDerivAt_wardLimit {s₀ : ℂ} (hs₀ : 1 < s₀.re) :
    HasDerivAt wardLimit (-(s₀ - 1)⁻¹) s₀ := by
  set δ : ℝ := (s₀.re - 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun s u => wardIntegrand s u)
    (F' := fun s u => -cexp ((1 - s) * u)) (x₀ := s₀) (bound := fun u => Real.exp (-δ * u))
    (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun s => (wardIntegrand_measurable s).aestronglyMeasurable)
    (integrableOn_wardIntegrand hs₀)
    (by fun_prop : Measurable fun u : ℝ => -cexp ((1 - s₀) * u)).aestronglyMeasurable ?_
    (exp_neg_integrableOn_Ioi 0 hδ) ?_
  · have hI : ∫ u in Ioi (0 : ℝ), -cexp ((1 - s₀) * u) = -(s₀ - 1)⁻¹ := by
      rw [integral_neg, integral_exp_mul_complex_Ioi (a := 1 - s₀) (by simp; linarith) 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [neg_div, neg_neg, one_div, show (1 - s₀) = -(s₀ - 1) by ring, inv_neg]
    have := key.2
    rw [hI] at this
    exact this
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun u (hu : 0 < u) s hs => ?_
    rw [norm_neg, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((1 - s) * (u : ℂ)).re = (1 - s.re) * u := by simp
    rw [hre]
    have hsre : s₀.re - δ < s.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have := Complex.abs_re_le_norm (s - s₀)
      simp only [Complex.sub_re] at this
      linarith [neg_abs_le (s.re - s₀.re)]
    have : 1 - s.re ≤ -δ := by simp only [δ] at hsre ⊢; linarith
    exact mul_le_mul_of_nonneg_right this hu.le
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun u (hu : 0 < u) s _ => hasDerivAt_wardIntegrand hu.ne' s

theorem wardLimit_two : wardLimit 2 = 0 := by
  unfold wardLimit wardIntegrand
  have : ∀ u : ℝ, (cexp ((1 - 2) * u) - cexp (-(u : ℂ))) / u = 0 := fun u => by
    rw [show ((1 : ℂ) - 2) * u = -(u : ℂ) by ring, sub_self, zero_div]
  simp [this]

/-- **Frullani: the closed form of the counterterm's limit**, `∫₀^∞ (e^{(1−s)u} − e^{−u})/u du = −log(s − 1)`. -/
theorem frullani {s : ℂ} (hs : 1 < s.re) : wardLimit s = -Complex.log (s - 1) := by
  have hslit : ∀ z : ℂ, 1 < z.re → z - 1 ∈ slitPlane := fun z hz =>
    mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  set J : ℂ → ℂ := fun z => wardLimit z + Complex.log (z - 1)
  have hJd : ∀ z ∈ D1, HasDerivAt J 0 z := fun z hz => by
    have h1 := hasDerivAt_wardLimit hz
    have h2 := ((Complex.hasDerivAt_log (hslit z hz)).comp z ((hasDerivAt_id z).sub_const 1))
    have := h1.add h2
    rw [show -(z - 1)⁻¹ + (z - 1)⁻¹ * 1 = (0 : ℂ) by ring] at this
    exact this
  have hconst := isOpen_D1.is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
    (fun z hz => (hJd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hJd z hz).deriv) (show s ∈ D1 from hs) (show (2 : ℂ) ∈ D1 by simp)
  have h2 : J 2 = 0 := by
    simp only [J, wardLimit_two]
    norm_num
  rw [h2] at hconst
  simp only [J] at hconst
  linear_combination hconst

/-- **The counterterm converges to `−log(s − 1)`** along `L = log n`. -/
theorem tendsto_wardCounter {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => wardCounter (Real.log n) s) atTop (𝓝 (-Complex.log (s - 1))) := by
  rw [← frullani hs]
  exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_wardIntegrand hs)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-! ## The Ward product -/

/-- The Grassmann (fermionic) product over the primes `p < n`: the partial Euler product of `1/ζ`. -/
def eulerPartial (n : ℕ) (s : ℂ) : ℂ := ∏ p ∈ n.primesBelow, (1 - (p : ℂ) ^ (-s))

/-- **The Ward product** `R_n(s) = ∏_{p<n}(1 − p^{−s}) · e^{K_{log n}(s)}`. -/
def wardProduct (n : ℕ) (s : ℂ) : ℂ := eulerPartial n s * cexp (wardCounter (Real.log n) s)

theorem eulerPartial_differentiable (n : ℕ) : Differentiable ℂ (eulerPartial n) := by
  intro s
  unfold eulerPartial
  refine DifferentiableAt.fun_finsetProd (f := fun (p : ℕ) (z : ℂ) => 1 - (p : ℂ) ^ (-z)) fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primesBelow hp).ne_zero
  exact (differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow (Or.inl hp0))

theorem wardProduct_differentiable (n : ℕ) : Differentiable ℂ (wardProduct n) :=
  (eulerPartial_differentiable n).mul
    (wardCounter_differentiable (Real.log_natCast_nonneg n)).cexp

theorem tendsto_eulerPartial {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n => eulerPartial n s) atTop (𝓝 (riemannZeta s)⁻¹) := by
  have h := (riemannZeta_eulerProduct hs).inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
  convert h using 2 with n
  unfold eulerPartial
  rw [Finset.prod_inv_distrib, inv_inv]

/-- **On `Re s > 1` the Ward product converges to `1/((s − 1) ζ(s))`.** -/
theorem tendsto_wardProduct {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n => wardProduct n s) atTop (𝓝 ((riemannZeta s)⁻¹ * (s - 1)⁻¹)) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h := (tendsto_eulerPartial hs).mul ((Complex.continuous_exp.tendsto _).comp (tendsto_wardCounter hs))
  rw [Complex.exp_neg, Complex.exp_log hs1] at h
  exact h

/-! ## The regularized `(s − 1) ζ(s)` -/

/-- `Z(s) = (s − 1) ζ(s)`, with `Z(1) = 1`: the photon pole removed. -/
def Z : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem Z_of_ne {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s := by
  unfold Z; rw [Function.update_of_ne hs]

theorem Z_differentiable : Differentiable ℂ Z := by
  rw [← differentiableOn_univ, ← differentiableOn_compl_singleton_and_continuousAt_iff
    (c := 1) Filter.univ_mem]
  constructor
  · intro s hs
    have hs1 : s ≠ 1 := hs.2
    have hd : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) s :=
      ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs1))
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    exact Z_of_ne hz
  · unfold Z
    rw [continuousAt_update_same]
    exact riemannZeta_residue_one

/-! ## RH from the convergence of the Ward products -/

/-- The half-plane `Re s > ½`. -/
abbrev Uh : Set ℂ := {s : ℂ | 1 / 2 < s.re}

/-- **The named open input:** the Ward-renormalized Grassmann products converge locally uniformly on `Re s > ½`. -/
def WardConvergence : Prop :=
  ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn (fun n s => wardProduct n s) F atTop Uh

/-- **`ζ` has no zeros on `Re s > ½` if the Ward products converge there.** -/
theorem zeta_ne_zero_of_wardConvergence (h : WardConvergence) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  obtain ⟨F, hF⟩ := h
  have hU : IsOpen Uh := isOpen_lt continuous_const Complex.continuous_re
  have hFd : DifferentiableOn ℂ F Uh :=
    hF.differentiableOn (Eventually.of_forall fun n => (wardProduct_differentiable n).differentiableOn) hU
  set G : ℂ → ℂ := fun z => F z * Z z
  have hGd : DifferentiableOn ℂ G Uh := hFd.mul Z_differentiable.differentiableOn
  -- `G = 1` on `Re s > 1`
  have hG1 : ∀ z ∈ D1, G z = 1 := fun z hz => by
    have hzU : z ∈ Uh := by show (1 : ℝ) / 2 < z.re; have : 1 < z.re := hz; linarith
    have hz1 : z ≠ 1 := fun h => by
      have : 1 < z.re := hz; rw [h] at this; simp at this
    have hlim := tendsto_nhds_unique (hF.tendsto_at hzU) (tendsto_wardProduct hz)
    have hζ := riemannZeta_ne_zero_of_one_lt_re hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    simp only [G, hlim, Z_of_ne hz1]
    field_simp
  -- identity theorem
  have hEq := (hGd.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (1 : ℂ))) (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    (z₀ := 2) (by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num)
    (Filter.eventually_of_mem (isOpen_D1.mem_nhds (by show (1 : ℝ) < (2 : ℂ).re; norm_num)) hG1)
  by_cases h1 : s = 1
  · rw [h1]; exact riemannZeta_one_ne_zero
  · intro hz
    have := hEq hs
    simp only [G, Z_of_ne h1, hz, mul_zero] at this
    exact zero_ne_one this

/-- **RH from the Ward-renormalized Grassmann products.** -/
theorem riemannHypothesis_of_wardConvergence (h : WardConvergence) : RiemannHypothesis :=
  CMTower.riemannHypothesis_of_zeta_ne_zero fun _ hs => zeta_ne_zero_of_wardConvergence h hs

end Bridge.WardGrassmann

end

end OAI

#print axioms OAI.Bridge.WardGrassmann.wardCounter_differentiable
#print axioms OAI.Bridge.WardGrassmann.frullani
#print axioms OAI.Bridge.WardGrassmann.tendsto_wardProduct
#print axioms OAI.Bridge.WardGrassmann.riemannHypothesis_of_wardConvergence
