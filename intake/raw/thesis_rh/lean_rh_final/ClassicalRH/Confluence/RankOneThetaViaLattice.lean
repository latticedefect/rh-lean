import SpherePacking.CohnElkies.PoissonSummationGeneral
import SpherePacking.ForMathlib.RadialSchwartz.OneSided
import SpherePacking.ForMathlib.IteratedDeriv
import SpherePacking.ForMathlib.ExpBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# `RankOneThetaViaLattice` — the zeta theta identity IS the sphere-packing engine, literally

`ZetaThetaSelfDuality.lean` proved `theta_transform_imaginary_axis` from Mathlib's OWN
1D-specific Gaussian lemma (`Real.tsum_exp_neg_mul_int_sq`) — same mathematical content as the
E8/Leech magic-function constructions, but via a SEPARATE Lean proof route (that lemma bottoms
out in a 1D decay-based Poisson summation, not the general lattice/Schwartz-map machinery
`SpherePacking.CohnElkies.PoissonSummationGeneral.poissonSummation_lattice` uses at d=8/24).

Tom's correction, this session: showing the SAME mechanism exists twice is weaker than showing
WHERE it comes from in the sphere-packing formalization. This file closes that gap: it proves
`theta_transform_imaginary_axis` a SECOND time, this time literally by instantiating
`poissonSummation_lattice` (the exact general-d engine `ClassicalRH.Confluence.QuaternaryTheta`
uses at d=4, and the package uses at d=8/24) at `d = 1`, `L = ℤ`. Not "the same idea, proved
twice" -- the E8/Leech engine, evaluated at rank 1.

Two adaptations from `QuaternaryTheta`'s d=4 port, both because d=1 is ODD (the S-transform
exponent `τ^{d/2}` is a genuine half-integer power there, `τ^{1/2}`, unlike the integer powers
at d=4/8/24):
1. Uses Mathlib's fully general `fourier_gaussian_innerProductSpace` (valid at ANY finite-
   dimensional real inner product space, `Mathlib.Analysis.SpecialFunctions.Gaussian.
   FourierTransform`) rather than the package's `fourier_gaussian_pi_mul_I_mul_even`, which is
   restricted to EVEN dimension `2k` (used at d=4 via k=2) and so cannot be applied at d=1.
2. Restricted to the imaginary axis (`τ = i*t`, `t : ℝ`, `t > 0`) throughout, exactly matching
   `sage/197_theta_selfduality_zeta_vs_lattice.sage`'s Part 1 and `ZetaThetaSelfDuality.lean`'s
   scope -- this keeps every power real-positive-to-a-real-exponent (`(π/b)^(1/2:ℂ)` with `b`
   real positive, converted to `Real.sqrt` via `Complex.ofReal_cpow`), so no complex branch-cut
   choice is needed. The general-τ statement (matching `QuaternaryTheta`'s full S-transform at
   d=4) remains open, same open item `QuaternaryTheta`'s own docstring already names.
-/

namespace ClassicalRH.Confluence.RankOneThetaViaLattice

noncomputable section

open SchwartzMap Complex
open scoped RealInnerProductSpace FourierTransform

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-- The theta term at rank 1: `exp(πi‖z‖²τ)`. Verbatim port of `QuaternaryTheta.thetaTerm4`
(d=4 ↦ d=1); the definition itself carries no dimension-specific content. -/
def thetaTerm1 (L : Submodule ℤ ℝ¹) (τ : ℂ) (z : L) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * ((‖(z : ℝ¹)‖ ^ 2 : ℝ) : ℂ) * τ)

/-- The rank-1 theta series `Θ_L(τ) = Σ_{z∈L} e^{πi‖z‖²τ}`. -/
def thetaSeries1 (L : Submodule ℤ ℝ¹) (τ : ℂ) : ℂ :=
  ∑' z : L, thetaTerm1 L τ z

/-- Summability of the rank-1 theta term on the upper half-plane. Verbatim port of
`QuaternaryTheta.summable_thetaTerm4` (d=4 ↦ d=1) -- the proof uses only `Module.finrank ℤ L`
generically, `ZLattice.summable_norm_rpow` (Mathlib), Gaussian asymptotics, and a finite-shell
argument, none of which is dimension-specific. -/
theorem summable_thetaTerm1 (L : Submodule ℤ ℝ¹) [DiscreteTopology L]
    [IsZLattice ℝ L] {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun z : L => thetaTerm1 L τ z := by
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
  have hFinite : {z : L | ‖(z : ℝ¹)‖ < R}.Finite := by
    have hFinAmb : (Metric.closedBall (0 : ℝ¹) R ∩ (L : Set ℝ¹)).Finite := by
      change (Metric.closedBall (0 : ℝ¹) R ∩ (L.toAddSubgroup : Set ℝ¹)).Finite
      haveI : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
      exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
        Metric.isBounded_closedBall inferInstance
    let e : L ↪ ℝ¹ := ⟨fun z : L => (z : ℝ¹), Subtype.val_injective⟩
    have heq :
        e ⁻¹' (Metric.closedBall (0 : ℝ¹) R ∩ (L : Set ℝ¹)) =
          {z : L | ‖(z : ℝ¹)‖ ≤ R} := by
      ext z
      constructor
      · intro hz
        have hz' : (e z : ℝ¹) ∈ Metric.closedBall (0 : ℝ¹) R := hz.1
        simpa [e, mem_closedBall_zero_iff] using hz'
      · intro hz
        refine ⟨?_, ?_⟩
        · simpa [e, mem_closedBall_zero_iff] using hz
        · simp [e]
    have hFinLe : {z : L | ‖(z : ℝ¹)‖ ≤ R}.Finite := by
      simpa [heq] using (Set.Finite.preimage_embedding (f := e) hFinAmb)
    exact hFinLe.subset (fun z hz => le_of_lt (by simpa using hz))
  have hnorm_term :
      ∀ w : L, ‖thetaTerm1 L τ w‖ = Real.exp (-Real.pi * (‖(w : ℝ¹)‖ ^ 2) * τ.im) := by
    intro w
    have hre : ((Real.pi : ℂ) * Complex.I * ((‖(w : ℝ¹)‖ ^ 2 : ℝ) : ℂ) * τ).re
        = -Real.pi * (‖(w : ℝ¹)‖ ^ 2) * τ.im := by
      have hcomm :
          (Real.pi : ℂ) * Complex.I * ((‖(w : ℝ¹)‖ ^ 2 : ℝ) : ℂ) * τ =
            ((Real.pi * ‖(w : ℝ¹)‖ ^ 2 : ℝ) : ℂ) * (Complex.I * τ) := by
        calc
          (Real.pi : ℂ) * Complex.I * ((‖(w : ℝ¹)‖ ^ 2 : ℝ) : ℂ) * τ
              = ((Real.pi : ℂ) * ((‖(w : ℝ¹)‖ ^ 2 : ℝ) : ℂ)) * (Complex.I * τ) := by ac_rfl
          _ = ((Real.pi * ‖(w : ℝ¹)‖ ^ 2 : ℝ) : ℂ) * (Complex.I * τ) := by simp [mul_assoc]
      rw [hcomm]
      set a : ℂ := ((Real.pi * ‖(w : ℝ¹)‖ ^ 2 : ℝ) : ℂ)
      have ha_re : a.re = Real.pi * ‖(w : ℝ¹)‖ ^ 2 := by dsimp [a, Complex.ofReal]
      have ha_im : a.im = 0 := by dsimp [a, Complex.ofReal]
      simp [Complex.mul_re, ha_re, ha_im, mul_assoc, mul_left_comm, mul_comm]
    unfold thetaTerm1
    rw [Complex.norm_exp, hre]
  have hBound :
      ∀ᶠ z : L in Filter.cofinite,
        ‖thetaTerm1 L τ z‖ ≤ C * (‖z‖ : ℝ) ^ r := by
    refine Filter.eventually_cofinite.2 ?_
    refine (hFinite.subset ?_)
    intro z hzBad
    by_contra hzSmall
    have hzLarge : R ≤ ‖(z : ℝ¹)‖ := le_of_not_gt hzSmall
    have hRz_norm :
        ‖Real.exp (-Real.pi * τ.im * ‖(z : ℝ¹)‖ ^ 2)‖ ≤
          C * ‖(‖(z : ℝ¹)‖ : ℝ) ^ r‖ :=
      hR _ hzLarge
    have hRz : Real.exp (-Real.pi * τ.im * ‖(z : ℝ¹)‖ ^ 2) ≤ C * (‖(z : ℝ¹)‖ : ℝ) ^ r := by
      have hpow_nonneg : 0 ≤ (‖(z : ℝ¹)‖ : ℝ) ^ r := by positivity
      have hexp_pos : 0 < Real.exp (-Real.pi * τ.im * ‖(z : ℝ¹)‖ ^ 2) := by positivity
      have hexp_nonneg : 0 ≤ Real.exp (-Real.pi * τ.im * ‖(z : ℝ¹)‖ ^ 2) := le_of_lt hexp_pos
      simpa [Real.norm_eq_abs, abs_of_nonneg hexp_nonneg, abs_of_nonneg hpow_nonneg] using hRz_norm
    have hfinal : ‖thetaTerm1 L τ z‖ ≤ C * (‖z‖ : ℝ) ^ r := by
      rw [hnorm_term z]
      have hswap : (-Real.pi * (‖(z : ℝ¹)‖ ^ 2) * τ.im) = (-Real.pi * τ.im * ‖(z : ℝ¹)‖ ^ 2) := by
        ring
      rw [hswap]
      simpa using hRz
    exact hzBad hfinal
  refine Summable.of_norm_bounded_eventually (hSummable.mul_left C) ?_
  filter_upwards [hBound] with z hz
  simpa [norm_mul, Real.norm_eq_abs, abs_of_pos hCpos, mul_assoc] using hz

/-- The rank-1 theta profile `r ↦ exp(r·c)` with `c = πiτ`. Verbatim port of
`QuaternaryTheta.thetaProfile4` (this definition and its two lemmas below carry NO
dimension-specific content -- they are about a 1-variable profile `ℝ → ℂ`). -/
def thetaProfile1 (τ : ℂ) : ℝ → ℂ :=
  fun r : ℝ => Complex.exp ((r : ℂ) * ((Real.pi : ℂ) * Complex.I * τ))

lemma thetaProfile1_contDiff (τ : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (thetaProfile1 τ) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => (r : ℂ) * ((Real.pi : ℂ) * Complex.I * τ)) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  simpa [thetaProfile1] using hlin.cexp

lemma thetaProfile1_decay (τ : ℂ) (hτ : 0 < τ.im) :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (thetaProfile1 τ) x‖ ≤ C := by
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
      ‖iteratedFDeriv ℝ n (thetaProfile1 τ) x‖ = ‖iteratedDeriv n (thetaProfile1 τ) x‖ :=
    norm_iteratedFDeriv_eq_norm_iteratedDeriv
  have hexp : ‖thetaProfile1 τ x‖ = Real.exp (c.re * x) := by
    show ‖Complex.exp ((x : ℂ) * c)‖ = Real.exp (c.re * x)
    rw [Complex.norm_exp]
    congr 1
    have : ((x : ℂ) * c).re = x * c.re := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [this]; ring
  have hidx : iteratedDeriv n (thetaProfile1 τ) x = c ^ n * thetaProfile1 τ x := by
    have h := SpherePacking.ForMathlib.iteratedDeriv_cexp_mul_const c n
    exact congrFun h x
  have hder_le : ‖iteratedDeriv n (thetaProfile1 τ) x‖ ≤ (‖c‖ ^ n) * Real.exp (-(-c.re) * x) := by
    rw [hidx, norm_mul, norm_pow, hexp]
    have hswap : (c.re * x) = (-(-c.re) * x) := by ring
    rw [hswap]
  have hxpow : 0 ≤ x ^ k := by positivity
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (thetaProfile1 τ) x‖
        = x ^ k * ‖iteratedDeriv n (thetaProfile1 τ) x‖ := by rw [hxnorm, hiter]
    _ ≤ x ^ k * ((‖c‖ ^ n) * Real.exp (-(-c.re) * x)) := mul_le_mul_of_nonneg_left hder_le hxpow
    _ = (‖c‖ ^ n) * (x ^ k * Real.exp (-(-c.re) * x)) := by ring
    _ ≤ (‖c‖ ^ n) * C0 := by
        gcongr
        exact hC0 x hx

/-- The rank-1 theta kernel `x ↦ exp(πiτ‖x‖²)`, packaged as a `SchwartzMap` via the SAME
generic (rank-independent) `RadialSchwartz.Bridge` construction `QuaternaryTheta` uses at d=4. -/
def thetaKernel1 (τ : ℂ) (hτ : 0 < τ.im) : 𝓢(ℝ¹, ℂ) :=
  RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg (F := ℝ¹)
    (thetaProfile1 τ) (thetaProfile1_contDiff τ) (thetaProfile1_decay τ hτ)

@[simp] lemma thetaKernel1_apply (τ : ℂ) (hτ : 0 < τ.im) (x : ℝ¹) :
    thetaKernel1 τ hτ x =
      Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  simp [thetaKernel1, thetaProfile1,
    RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg_apply,
    mul_assoc, mul_comm]

/-- **THE MAIN RESULT: the rank-1 theta S-transformation, on the imaginary axis, proved
LITERALLY via `poissonSummation_lattice` -- the exact general engine `QuaternaryTheta` uses
at d=4 (and the package uses at d=8/24), evaluated at rank 1.** Not a second, independently-
formalized proof of the same content (that was `ZetaThetaSelfDuality.theta_transform_
imaginary_axis`, via Mathlib's separate 1D Gaussian lemma) -- this derivation runs through the
identical sphere-packing machinery. Restricted to `τ = i·t` (equivalently, stated with the real
parameter `t > 0` directly) to keep the `(π/b)^{1/2}` power real-positive-to-a-real-exponent
(no complex branch choice needed) -- the general-`τ` statement remains open, the same item
`QuaternaryTheta`'s own docstring already names. -/
theorem thetaSeries1_transform_S_imaginary_axis (L : Submodule ℤ ℝ¹) [DiscreteTopology L]
    [IsZLattice ℝ L] {t : ℝ} (ht : 0 < t) :
    thetaSeries1 L (Complex.I * (t : ℂ)⁻¹) =
      (1 / ZLattice.covolume L MeasureTheory.volume) * (Real.sqrt t : ℂ) *
        thetaSeries1 (dualLattice (d := 1) L) (Complex.I * t) := by
  have htinv : (0 : ℝ) < t⁻¹ := inv_pos.mpr ht
  have hτ₁ : 0 < (Complex.I * (t : ℂ)⁻¹).im := by
    rw [← Complex.ofReal_inv]
    simp [Complex.mul_im]
    exact ht
  let f : 𝓢(ℝ¹, ℂ) := thetaKernel1 (Complex.I * (t : ℂ)⁻¹) hτ₁
  have hps := (SchwartzMap.poissonSummation_lattice (d := 1) (L := L) (f := f) (v := (0 : ℝ¹)))
  have hlhs : (∑' ℓ : L, f (ℓ : ℝ¹)) = thetaSeries1 L (Complex.I * (t : ℂ)⁻¹) := by
    simp [thetaSeries1, thetaTerm1, f, thetaKernel1_apply, mul_assoc, mul_left_comm, mul_comm]
  have hb_eq : ∀ x : ℝ¹, ((Real.pi : ℂ) * Complex.I * (Complex.I * (t : ℂ)⁻¹) *
      ((‖x‖ ^ 2 : ℝ) : ℂ)) = -(((Real.pi * t⁻¹ : ℝ) : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have : (Real.pi : ℂ) * Complex.I * (Complex.I * (t : ℂ)⁻¹) =
        -((Real.pi * t⁻¹ : ℝ) : ℂ) := by
      push_cast
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (Real.pi : ℂ) * Complex.I * (Complex.I * (t : ℂ)⁻¹)
          = (Real.pi : ℂ) * (Complex.I * Complex.I) * (t : ℂ)⁻¹ := by ring
        _ = (Real.pi : ℂ) * (-1) * (t : ℂ)⁻¹ := by rw [hII]
        _ = -((Real.pi : ℂ) * (t : ℂ)⁻¹) := by ring
    rw [this]
  have hfeq : (fun x : ℝ¹ => f x) =
      fun x : ℝ¹ => Complex.exp (-(((Real.pi * t⁻¹ : ℝ) : ℂ)) * (‖x‖ : ℂ) ^ 2) := by
    funext x
    show f x = _
    rw [show f x = thetaKernel1 (Complex.I * (t : ℂ)⁻¹) hτ₁ x from rfl, thetaKernel1_apply,
      hb_eq x]
    push_cast
    ring
  have hbpos : (0 : ℝ) < Real.pi * t⁻¹ := mul_pos Real.pi_pos htinv
  have hfourier : ∀ m : dualLattice (d := 1) L,
      (𝓕 (fun x : ℝ¹ => f x) (m : ℝ¹)) =
        (Real.sqrt t : ℂ) * thetaTerm1 (dualLattice (d := 1) L) (Complex.I * t) m := by
    intro m
    rw [hfeq]
    have hg := fourier_gaussian_innerProductSpace
      (V := ℝ¹) (b := ((Real.pi * t⁻¹ : ℝ) : ℂ)) (by simpa using hbpos) (m : ℝ¹)
    rw [hg]
    have hfinrank1 : Module.finrank ℝ ℝ¹ = 1 := by simp
    have hpow : ((Real.pi : ℂ) / ((Real.pi * t⁻¹ : ℝ) : ℂ)) ^ (Module.finrank ℝ ℝ¹ / 2 : ℂ) =
        (Real.sqrt t : ℂ) := by
      rw [hfinrank1]
      have hval : (Real.pi : ℂ) / ((Real.pi * t⁻¹ : ℝ) : ℂ) = (t : ℂ) := by
        push_cast
        field_simp
      have hexp1 : ((1 : ℕ) : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hval, hexp1, ← Complex.ofReal_cpow ht.le, Real.sqrt_eq_rpow]
    rw [hpow]
    unfold thetaTerm1
    congr 1
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hrhs :
      (1 / ZLattice.covolume L MeasureTheory.volume) *
          ∑' m : dualLattice (d := 1) L,
            (𝓕 (fun x : ℝ¹ => f x) (m : ℝ¹)) *
              Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : ℝ¹), (m : ℝ¹)⟫_[ℝ]) =
        (1 / ZLattice.covolume L MeasureTheory.volume) * (Real.sqrt t : ℂ) *
          thetaSeries1 (dualLattice (d := 1) L) (Complex.I * t) := by
    simp [thetaSeries1, thetaTerm1, hfourier, mul_assoc, mul_left_comm, mul_comm, tsum_mul_left]
  have hps' :
      thetaSeries1 L (Complex.I * (t : ℂ)⁻¹) =
        (1 / ZLattice.covolume L MeasureTheory.volume) *
          ∑' m : dualLattice (d := 1) L,
            (𝓕 (fun x : ℝ¹ => f x) (m : ℝ¹)) *
              Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : ℝ¹), (m : ℝ¹)⟫_[ℝ]) := by
    have hps0 :
        (∑' ℓ : L, f (ℓ : ℝ¹)) =
          (1 / ZLattice.covolume L MeasureTheory.volume) *
            ∑' m : dualLattice (d := 1) L,
              (𝓕 (fun x : ℝ¹ => f x) (m : ℝ¹)) *
                Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : ℝ¹), (m : ℝ¹)⟫_[ℝ]) := by
      simpa [zero_add] using hps
    simpa using hlhs.symm.trans hps0
  exact hps'.trans hrhs

end

end ClassicalRH.Confluence.RankOneThetaViaLattice
