import SpherePacking.CohnElkies.PoissonSummationGeneral
import SpherePacking.ForMathlib.RadialSchwartz.OneSided
import SpherePacking.ForMathlib.GaussianFourierCommon
import SpherePacking.ForMathlib.IteratedDeriv
import SpherePacking.ForMathlib.ExpBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# `QuaternaryTheta` — the quaternary theta functional equation's engine

Twin of `YMClay/Rank4Theta.lean` (self-containment rule, Tom 2026-07-02);
concordant independent compilations.

The C9+C7 gap analysis: the package's theta S-transform
(`thetaSeries_transform_S`, rank 24) is proved WITHOUT unimodularity from
the fully generic Poisson summation — the rank hardcoding is cosmetic.
`GenericPoissonTrial` verified the engine instantiates at ranks 4 and 2 as
pure term applications. This module states the theta series and its
S-transformation law AT RANK 4 — the framework's quaternary/Brandt world
(level 167, the 15 ideal-class norm forms) — and rank 2 (the Rank2Shell
world: A₂, ℤ²). The exponents are INTEGERS here (d/2 = 2 and 1), so no
half-integer branch subtleties enter. The Fricke/level dressing
(τ ↦ −1/(Nτ), the character) remains the separate open work item; this is
the base transformation those will be built on.

The fill is a PORT of the package's rank-24 proof
(`SpherePacking/Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/ThetaTransform.lean`
— Gaussian theta kernel wrapped as a SchwartzMap via the RadialSchwartz
bridge, `poissonSummation_lattice` at `v = 0`, Mathlib's Gaussian Fourier
transform) with `24 ↦ 4` and exponent `12 ↦ 2`. Statements fixed by the
ledger; fillers may adjust ONLY name resolution/coercions, reported
verbatim; if the port genuinely blocks, keep the sorry and name the
blocking step.
-/

namespace ClassicalRH.Confluence.QuaternaryTheta

noncomputable section

open SchwartzMap Complex
open scoped RealInnerProductSpace FourierTransform

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-- The theta term at rank 4: `exp(πi‖z‖²τ)`. -/
def thetaTerm4 (L : Submodule ℤ ℝ⁴) (τ : ℂ) (z : L) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * ((‖(z : ℝ⁴)‖ ^ 2 : ℝ) : ℂ) * τ)

/-- The rank-4 theta series `Θ_L(τ) = Σ_{z∈L} e^{πi‖z‖²τ}`. -/
def thetaSeries4 (L : Submodule ℤ ℝ⁴) (τ : ℂ) : ℂ :=
  ∑' z : L, thetaTerm4 L τ z

/-- Summability of the rank-4 theta term on the upper half-plane. -/
theorem summable_thetaTerm4 (L : Submodule ℤ ℝ⁴) [DiscreteTopology L]
    [IsZLattice ℝ L] {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun z : L => thetaTerm4 L τ z := by
  -- Port of `summable_thetaTerm` (ThetaAnalytic.lean:90), 24 ↦ 4. The proof composes
  -- three generic (Mathlib/package `ForMathlib`) imports: `ZLattice.summable_norm_rpow`
  -- (Mathlib), `rexp_neg_quadratic_isLittleO_rpow_atTop` (Mathlib Gaussian asymptotics),
  -- and `Metric.finite_isBounded_inter_isClosed` (Mathlib) for the finite-shell fact
  -- (the package's own `finite_subtype_norm_lt` is public but monomorphized to `ℝ²⁴`
  -- via a `local notation`, so it cannot be imported at rank 4 and is reproved inline
  -- from the same generic Mathlib lemma it itself uses).
  let r : ℝ := -Module.finrank ℤ L - 2
  have hr : r < -Module.finrank ℤ L := by linarith
  have hSummable : Summable fun z : L => (‖z‖ : ℝ) ^ r :=
    ZLattice.summable_norm_rpow (L := L) r hr
  have hdecay :
      (fun x : ℝ => Real.exp (-Real.pi * τ.im * x ^ 2)) =o[Filter.atTop] fun x : ℝ => x ^ r := by
    have ha : (-Real.pi * τ.im) < 0 := by nlinarith [Real.pi_pos, hτ]
    simpa [Real.exp_eq_exp, mul_assoc, add_zero] using
      (rexp_neg_quadratic_isLittleO_rpow_atTop (a := (-Real.pi * τ.im)) ha (b := (0 : ℝ)) r)
  have hBigO :
      (fun x : ℝ => Real.exp (-Real.pi * τ.im * x ^ 2)) =O[Filter.atTop] fun x : ℝ => x ^ r :=
    hdecay.isBigO
  rcases hBigO.exists_pos with ⟨C, hCpos, hC⟩
  rcases (Filter.eventually_atTop.1 hC.bound) with ⟨R, hR⟩
  have hFinite : {z : L | ‖(z : ℝ⁴)‖ < R}.Finite := by
    have hFinAmb : (Metric.closedBall (0 : ℝ⁴) R ∩ (L : Set ℝ⁴)).Finite := by
      change (Metric.closedBall (0 : ℝ⁴) R ∩ (L.toAddSubgroup : Set ℝ⁴)).Finite
      haveI : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
      exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
        Metric.isBounded_closedBall inferInstance
    let e : L ↪ ℝ⁴ := ⟨fun z : L => (z : ℝ⁴), Subtype.val_injective⟩
    have heq :
        e ⁻¹' (Metric.closedBall (0 : ℝ⁴) R ∩ (L : Set ℝ⁴)) =
          {z : L | ‖(z : ℝ⁴)‖ ≤ R} := by
      ext z
      constructor
      · intro hz
        have hz' : (e z : ℝ⁴) ∈ Metric.closedBall (0 : ℝ⁴) R := hz.1
        simpa [e, mem_closedBall_zero_iff] using hz'
      · intro hz
        refine ⟨?_, ?_⟩
        · simpa [e, mem_closedBall_zero_iff] using hz
        · simp [e]
    have hFinLe : {z : L | ‖(z : ℝ⁴)‖ ≤ R}.Finite := by
      simpa [heq] using (Set.Finite.preimage_embedding (f := e) hFinAmb)
    exact hFinLe.subset (fun z hz => le_of_lt (by simpa using hz))
  have hnorm_term :
      ∀ w : L, ‖thetaTerm4 L τ w‖ = Real.exp (-Real.pi * (‖(w : ℝ⁴)‖ ^ 2) * τ.im) := by
    intro w
    have hre : ((Real.pi : ℂ) * Complex.I * ((‖(w : ℝ⁴)‖ ^ 2 : ℝ) : ℂ) * τ).re
        = -Real.pi * (‖(w : ℝ⁴)‖ ^ 2) * τ.im := by
      have hcomm :
          (Real.pi : ℂ) * Complex.I * ((‖(w : ℝ⁴)‖ ^ 2 : ℝ) : ℂ) * τ =
            ((Real.pi * ‖(w : ℝ⁴)‖ ^ 2 : ℝ) : ℂ) * (Complex.I * τ) := by
        calc
          (Real.pi : ℂ) * Complex.I * ((‖(w : ℝ⁴)‖ ^ 2 : ℝ) : ℂ) * τ
              = ((Real.pi : ℂ) * ((‖(w : ℝ⁴)‖ ^ 2 : ℝ) : ℂ)) * (Complex.I * τ) := by ac_rfl
          _ = ((Real.pi * ‖(w : ℝ⁴)‖ ^ 2 : ℝ) : ℂ) * (Complex.I * τ) := by simp [mul_assoc]
      rw [hcomm]
      set a : ℂ := ((Real.pi * ‖(w : ℝ⁴)‖ ^ 2 : ℝ) : ℂ)
      have ha_re : a.re = Real.pi * ‖(w : ℝ⁴)‖ ^ 2 := by dsimp [a, Complex.ofReal]
      have ha_im : a.im = 0 := by dsimp [a, Complex.ofReal]
      simp [Complex.mul_re, ha_re, ha_im, mul_assoc, mul_left_comm, mul_comm]
    unfold thetaTerm4
    rw [Complex.norm_exp, hre]
  have hBound :
      ∀ᶠ z : L in Filter.cofinite,
        ‖thetaTerm4 L τ z‖ ≤ C * (‖z‖ : ℝ) ^ r := by
    refine Filter.eventually_cofinite.2 ?_
    refine (hFinite.subset ?_)
    intro z hzBad
    by_contra hzSmall
    have hzLarge : R ≤ ‖(z : ℝ⁴)‖ := le_of_not_gt hzSmall
    have hRz_norm :
        ‖Real.exp (-Real.pi * τ.im * ‖(z : ℝ⁴)‖ ^ 2)‖ ≤
          C * ‖(‖(z : ℝ⁴)‖ : ℝ) ^ r‖ :=
      hR _ hzLarge
    have hRz : Real.exp (-Real.pi * τ.im * ‖(z : ℝ⁴)‖ ^ 2) ≤ C * (‖(z : ℝ⁴)‖ : ℝ) ^ r := by
      have hpow_nonneg : 0 ≤ (‖(z : ℝ⁴)‖ : ℝ) ^ r := by positivity
      have hexp_pos : 0 < Real.exp (-Real.pi * τ.im * ‖(z : ℝ⁴)‖ ^ 2) := by positivity
      have hexp_nonneg : 0 ≤ Real.exp (-Real.pi * τ.im * ‖(z : ℝ⁴)‖ ^ 2) := le_of_lt hexp_pos
      simpa [Real.norm_eq_abs, abs_of_nonneg hexp_nonneg, abs_of_nonneg hpow_nonneg] using hRz_norm
    have hfinal : ‖thetaTerm4 L τ z‖ ≤ C * (‖z‖ : ℝ) ^ r := by
      rw [hnorm_term z]
      have hswap : (-Real.pi * (‖(z : ℝ⁴)‖ ^ 2) * τ.im) = (-Real.pi * τ.im * ‖(z : ℝ⁴)‖ ^ 2) := by
        ring
      rw [hswap]
      simpa using hRz
    exact hzBad hfinal
  refine Summable.of_norm_bounded_eventually (hSummable.mul_left C) ?_
  filter_upwards [hBound] with z hz
  simpa [norm_mul, Real.norm_eq_abs, abs_of_pos hCpos, mul_assoc] using hz

/-! ## S-transform infrastructure (private port glue)

The rank-24 `ThetaTransform.lean` builds its Gaussian kernel and Fourier
computation through helper `def`/`lemma`s that are **not** marked `public`
in the package's module system, so they are inaccessible outside that file
(confirmed: `#check thetaKernel` from an importer fails with
`unknown identifier`) — this holds regardless of rank, since the module
system's visibility is per-declaration, not per-dimension. The genuinely
generic/public pieces they compose ARE imported and applied directly below:
`RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg`
(rank-generic Schwartz-map bridge, `ForMathlib.RadialSchwartz.OneSided`),
`SpherePacking.ForMathlib.iteratedDeriv_cexp_mul_const` (closed form for
iterated derivatives of `x ↦ exp(x*c)`, `ForMathlib.IteratedDeriv`),
`SpherePacking.ForMathlib.exists_bound_pow_mul_exp_neg_mul` (the
`x^k*exp(-b*x)` uniform bound, `ForMathlib.ExpBounds`), and — replacing the
rank-24 file's ~90-line private `hfourier` algebra entirely —
`SpherePacking.ForMathlib.fourier_gaussian_pi_mul_I_mul_even` (the
even-dimension-`2k` Gaussian Fourier transform already stated in exactly
the `exp(πi‖x‖²z)` form needed, `ForMathlib.GaussianFourierCommon`), so at
rank `4 = 2·2` the whole Fourier computation is one direct application at
`k := 2`. Only the profile `ContDiff`/decay glue (short calculus,
dimension-independent, composing the two public lemmas above) is
reproved inline, since the package's own version of that glue is private. -/

/-- The rank-4 theta profile `r ↦ exp(r·c)` with `c = πiτ`, matching the
argument order of `SpherePacking.ForMathlib.iteratedDeriv_cexp_mul_const`. -/
def thetaProfile4 (τ : ℂ) : ℝ → ℂ :=
  fun r : ℝ => Complex.exp ((r : ℂ) * ((Real.pi : ℂ) * Complex.I * τ))

lemma thetaProfile4_contDiff (τ : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (thetaProfile4 τ) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => (r : ℂ) * ((Real.pi : ℂ) * Complex.I * τ)) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  simpa [thetaProfile4] using hlin.cexp

lemma thetaProfile4_decay (τ : ℂ) (hτ : 0 < τ.im) :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (thetaProfile4 τ) x‖ ≤ C := by
  intro k n
  set c : ℂ := (Real.pi : ℂ) * Complex.I * τ with hc_def
  have hc_re : c.re = -Real.pi * τ.im := by
    rw [hc_def]; simp [Complex.mul_re, Complex.mul_im]
  have ha : 0 < -c.re := by nlinarith [hc_re, Real.pi_pos, hτ]
  rcases SpherePacking.ForMathlib.exists_bound_pow_mul_exp_neg_mul k ha with ⟨C0, hC0⟩
  refine ⟨(‖c‖ ^ n) * C0, ?_⟩
  intro x hx
  have hxnorm : ‖x‖ = x := by simp [Real.norm_eq_abs, abs_of_nonneg hx]
  have hiter :
      ‖iteratedFDeriv ℝ n (thetaProfile4 τ) x‖ = ‖iteratedDeriv n (thetaProfile4 τ) x‖ :=
    norm_iteratedFDeriv_eq_norm_iteratedDeriv
  have hexp : ‖thetaProfile4 τ x‖ = Real.exp (c.re * x) := by
    show ‖Complex.exp ((x : ℂ) * c)‖ = Real.exp (c.re * x)
    rw [Complex.norm_exp]
    congr 1
    have : ((x : ℂ) * c).re = x * c.re := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [this]; ring
  have hidx : iteratedDeriv n (thetaProfile4 τ) x = c ^ n * thetaProfile4 τ x := by
    have h := SpherePacking.ForMathlib.iteratedDeriv_cexp_mul_const c n
    exact congrFun h x
  have hder_le : ‖iteratedDeriv n (thetaProfile4 τ) x‖ ≤ (‖c‖ ^ n) * Real.exp (-(-c.re) * x) := by
    rw [hidx, norm_mul, norm_pow, hexp]
    have hswap : (c.re * x) = (-(-c.re) * x) := by ring
    rw [hswap]
  have hxpow : 0 ≤ x ^ k := by positivity
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (thetaProfile4 τ) x‖
        = x ^ k * ‖iteratedDeriv n (thetaProfile4 τ) x‖ := by rw [hxnorm, hiter]
    _ ≤ x ^ k * ((‖c‖ ^ n) * Real.exp (-(-c.re) * x)) := mul_le_mul_of_nonneg_left hder_le hxpow
    _ = (‖c‖ ^ n) * (x ^ k * Real.exp (-(-c.re) * x)) := by ring
    _ ≤ (‖c‖ ^ n) * C0 := by
        gcongr
        exact hC0 x hx

/-- The rank-4 theta kernel `x ↦ exp(πiτ‖x‖²)`, packaged as a `SchwartzMap`
via the generic (rank-independent) `RadialSchwartz.Bridge` construction. -/
def thetaKernel4 (τ : ℂ) (hτ : 0 < τ.im) : 𝓢(ℝ⁴, ℂ) :=
  RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg (F := ℝ⁴)
    (thetaProfile4 τ) (thetaProfile4_contDiff τ) (thetaProfile4_decay τ hτ)

@[simp] lemma thetaKernel4_apply (τ : ℂ) (hτ : 0 < τ.im) (x : ℝ⁴) :
    thetaKernel4 τ hτ x =
      Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  simp [thetaKernel4, thetaProfile4,
    RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg_apply,
    mul_assoc, mul_comm]

lemma neg_one_div_im_pos4 {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := by
    intro hτ0
    have hτ' := hτ
    simp [hτ0] at hτ'
  have him : (-1 / τ).im = τ.im / Complex.normSq τ := by
    simp [div_eq_mul_inv, Complex.inv_im, Complex.neg_im]
  simp_all

/-- **The rank-4 theta S-transformation** (the quaternary functional
equation's engine, no unimodularity assumed):
`Θ_L(−1/τ) = (1/covol L)·(τ/i)²·Θ_{L*}(τ)`. Port of the package's rank-24
`thetaSeries_transform_S` with `d/2 = 2`. -/
theorem thetaSeries4_transform_S (L : Submodule ℤ ℝ⁴) [DiscreteTopology L]
    [IsZLattice ℝ L] {τ : ℂ} (hτ : 0 < τ.im) :
    thetaSeries4 L (-1 / τ) =
      (1 / ZLattice.covolume L MeasureTheory.volume) * (τ / Complex.I) ^ (2 : ℕ) *
        thetaSeries4 (dualLattice (d := 4) L) τ := by
  have hτ₁ : 0 < (-1 / τ).im := neg_one_div_im_pos4 (τ := τ) hτ
  let f : 𝓢(ℝ⁴, ℂ) := thetaKernel4 (-1 / τ) hτ₁
  have hps :=
    (SchwartzMap.poissonSummation_lattice (d := 4) (L := L) (f := f) (v := (0 : ℝ⁴)))
  have hlhs :
      (∑' ℓ : L, f (ℓ : ℝ⁴)) = thetaSeries4 L (-1 / τ) := by
    simp [thetaSeries4, thetaTerm4, f, thetaKernel4_apply, mul_assoc, mul_left_comm, mul_comm]
  have hτne : τ ≠ 0 := fun h => by simp [h] at hτ
  have hz0 : (-1 / τ) ≠ 0 := fun h => by
    have := hτ₁; rw [h] at this; simp at this
  have hIz : Complex.I / (-1 / τ) = τ / Complex.I := by
    field_simp
    linear_combination -Complex.I_sq
  have hnegz : -1 / (-1 / τ) = τ := by
    field_simp
  have hfourier :
      ∀ m : dualLattice (d := 4) L,
        (𝓕 (fun x : ℝ⁴ => f x) (m : ℝ⁴)) =
          ((τ / Complex.I) ^ (2 : ℕ)) * thetaTerm4 (dualLattice (d := 4) L) τ m := by
    intro m
    have hg :=
      SpherePacking.ForMathlib.fourier_gaussian_pi_mul_I_mul_even (k := 2) (z := -1 / τ) hτ₁
        (w := (m : ℝ⁴))
    have hfeq :
        (fun x : ℝ⁴ => f x) =
          fun x : ℝ⁴ => Complex.exp ((Real.pi : ℂ) * Complex.I * (‖x‖ ^ 2 : ℝ) * (-1 / τ)) := by
      funext x
      show f x = _
      rw [show f x = thetaKernel4 (-1 / τ) hτ₁ x from rfl, thetaKernel4_apply]
      congr 1
      ring
    calc
      (𝓕 (fun x : ℝ⁴ => f x) (m : ℝ⁴))
          = 𝓕 (fun x : ℝ⁴ => Complex.exp ((Real.pi : ℂ) * Complex.I * (‖x‖ ^ 2 : ℝ) * (-1 / τ)))
              (m : ℝ⁴) := by rw [hfeq]
      _ = (((Complex.I : ℂ) / (-1 / τ)) ^ 2) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (‖(m : ℝ⁴)‖ ^ 2 : ℝ) * (-1 / (-1 / τ))) := hg
      _ = ((τ / Complex.I) ^ (2 : ℕ)) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (‖(m : ℝ⁴)‖ ^ 2 : ℝ) * τ) := by
              rw [hIz, hnegz]
      _ = ((τ / Complex.I) ^ (2 : ℕ)) * thetaTerm4 (dualLattice (d := 4) L) τ m := by
              simp [thetaTerm4, mul_assoc, mul_comm]
  have hrhs :
      (1 / ZLattice.covolume L MeasureTheory.volume) *
          ∑' m : dualLattice (d := 4) L,
            (𝓕 (fun x : ℝ⁴ => f x) (m : ℝ⁴)) *
              Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : ℝ⁴), (m : ℝ⁴)⟫_[ℝ]) =
        (1 / ZLattice.covolume L MeasureTheory.volume) * (τ / Complex.I) ^ (2 : ℕ) *
          thetaSeries4 (dualLattice (d := 4) L) τ := by
    simp [thetaSeries4, thetaTerm4, hfourier, mul_assoc, mul_left_comm, mul_comm, tsum_mul_left]
  have hps' :
      thetaSeries4 L (-1 / τ) =
        (1 / ZLattice.covolume L MeasureTheory.volume) *
          ∑' m : dualLattice (d := 4) L,
            (𝓕 (fun x : ℝ⁴ => f x) (m : ℝ⁴)) *
              Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : ℝ⁴), (m : ℝ⁴)⟫_[ℝ]) := by
    have hps0 :
        (∑' ℓ : L, f (ℓ : ℝ⁴)) =
          (1 / ZLattice.covolume L MeasureTheory.volume) *
            ∑' m : dualLattice (d := 4) L,
              (𝓕 (fun x : ℝ⁴ => f x) (m : ℝ⁴)) *
                Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : ℝ⁴), (m : ℝ⁴)⟫_[ℝ]) := by
      simpa [zero_add] using hps
    simpa using hlhs.symm.trans hps0
  exact hps'.trans hrhs

end

end ClassicalRH.Confluence.QuaternaryTheta
