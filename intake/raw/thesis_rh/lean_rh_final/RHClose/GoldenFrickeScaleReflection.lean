import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# GoldenFrickeScaleReflection -- Fricke is reflection of logarithmic scale

For `N > 0`, normalize the positive imaginary axis about the Fricke fixed
point by

`tau_N(u) = i * exp(u) / sqrt(N)`.

The scalar Fricke action `tau |-> -1/(N*tau)` then sends `tau_N(u)` exactly to
`tau_N(-u)`.  This is the reciprocal-scale involution needed by the horizon
coordinate.  It is not a construction of a sphere eversion.  Any such physical
interpretation additionally needs a configuration space, a regular eversion,
and an equivariant map from configurations to the modular curve.
-/

namespace RHClose.GoldenFrickeScaleReflection

noncomputable section

/-- The scalar fractional-linear Fricke action. -/
def frickeMobius (N : ℝ) (tau : ℂ) : ℂ :=
  -(1 : ℂ) / ((N : ℂ) * tau)

/-- Logarithmic coordinate on the positive imaginary axis, centered at the
self-dual Fricke scale `i/sqrt(N)`. -/
def frickeAxis (N u : ℝ) : ℂ :=
  Complex.I * (Real.exp u / Real.sqrt N : ℝ)

/-- Every normalized axis point lies on the imaginary axis. -/
theorem frickeAxis_re (N u : ℝ) : (frickeAxis N u).re = 0 := by
  simp [frickeAxis]

/-- For positive level, every normalized axis point lies in the upper half
plane. -/
theorem frickeAxis_im_pos {N : ℝ} (hN : 0 < N) (u : ℝ) :
    0 < (frickeAxis N u).im := by
  simp only [frickeAxis, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul]
  simpa only [zero_add] using div_pos (Real.exp_pos u) (Real.sqrt_pos.2 hN)

/-- **Exact reciprocal-scale reversal.** Fricke exchanges expansion and
contraction around the self-dual scale. -/
theorem frickeMobius_frickeAxis {N : ℝ} (hN : 0 < N) (u : ℝ) :
    frickeMobius N (frickeAxis N u) = frickeAxis N (-u) := by
  have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hsqC : ((Real.sqrt N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast hsq
  have hsC : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have heC : ((Real.exp u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast he
  unfold frickeMobius frickeAxis
  rw [← hsqC, Real.exp_neg]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]

/-- The central logarithmic scale is fixed by Fricke. -/
theorem frickeMobius_selfDual_fixed {N : ℝ} (hN : 0 < N) :
    frickeMobius N (frickeAxis N 0) = frickeAxis N 0 := by
  simpa using frickeMobius_frickeAxis hN 0

/-- Applying Fricke twice on this axis returns the original scale. -/
theorem frickeMobius_frickeAxis_involutive {N : ℝ} (hN : 0 < N) (u : ℝ) :
    frickeMobius N (frickeMobius N (frickeAxis N u)) = frickeAxis N u := by
  rw [frickeMobius_frickeAxis hN u, frickeMobius_frickeAxis hN (-u)]
  simp

/-- Cayley parametrization of the Fricke axis by a signed local branch
coordinate.  The geometric sheet is `s = 0`; the two orientations are `s`
and `-s`. -/
def frickeCayley (N s : ℝ) : ℂ :=
  Complex.I * (((1 + s) / (1 - s)) / Real.sqrt N : ℝ)

/-- The disk coordinate centered at the self-dual Fricke point. -/
def frickeDiskCoordinate (N : ℝ) (tau : ℂ) : ℂ :=
  (tau - frickeAxis N 0) / (tau + frickeAxis N 0)

/-- On the physical interval, the Cayley point lies on the positive imaginary
axis. -/
theorem frickeCayley_im_pos {N s : ℝ} (hN : 0 < N) (hs : |s| < 1) :
    0 < (frickeCayley N s).im := by
  have hnum : 0 < 1 + s := by linarith [neg_lt_of_abs_lt hs]
  have hden : 0 < 1 - s := by linarith [lt_of_abs_lt hs]
  simp only [frickeCayley, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
  exact div_pos (div_pos hnum hden) (Real.sqrt_pos.2 hN)

/-- The local branch coordinate really recovers the signed height. -/
theorem frickeDiskCoordinate_frickeCayley {N s : ℝ} (hN : 0 < N)
    (hs : |s| < 1) :
    frickeDiskCoordinate N (frickeCayley N s) = (s : ℂ) := by
  have hsqrt : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have hplus : 1 + s ≠ 0 := by linarith [neg_lt_of_abs_lt hs]
  have hminus : 1 - s ≠ 0 := by linarith [lt_of_abs_lt hs]
  have hsqrtC : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt
  have hplusC : ((1 + s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hplus
  have hminusC : ((1 - s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hminus
  have hminusC' : (1 - (s : ℂ)) ≠ 0 := by exact_mod_cast hminus
  have hdenDisk : frickeCayley N s + frickeAxis N 0 ≠ 0 := by
    intro hz
    have him := congrArg Complex.im hz
    rw [Complex.add_im, Complex.zero_im] at him
    have hcayley := frickeCayley_im_pos hN hs
    have haxis := frickeAxis_im_pos hN 0
    linarith
  unfold frickeDiskCoordinate
  apply (div_eq_iff hdenDisk).2
  unfold frickeCayley frickeAxis
  simp only [Real.exp_zero]
  push_cast
  field_simp [hminusC']
  ring

/-- **Finite-cell Fricke lift.** Reversing the signed height is exactly the
Fricke involution of its Cayley modular parameter. -/
theorem frickeMobius_frickeCayley {N s : ℝ} (hN : 0 < N)
    (hs : |s| < 1) :
    frickeMobius N (frickeCayley N s) = frickeCayley N (-s) := by
  have hsqrt : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hplus : 1 + s ≠ 0 := by linarith [neg_lt_of_abs_lt hs]
  have hminus : 1 - s ≠ 0 := by linarith [lt_of_abs_lt hs]
  have hsqrtC : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt
  have hsqC : ((Real.sqrt N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast hsq
  have hplusC : ((1 + s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hplus
  have hminusC : ((1 - s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hminus
  unfold frickeMobius frickeCayley
  rw [← hsqC]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The branch coordinate changes sign under Fricke. -/
theorem frickeDiskCoordinate_frickeMobius_frickeCayley {N s : ℝ}
    (hN : 0 < N) (hs : |s| < 1) :
    frickeDiskCoordinate N (frickeMobius N (frickeCayley N s)) =
      -frickeDiskCoordinate N (frickeCayley N s) := by
  rw [frickeMobius_frickeCayley hN hs,
    frickeDiskCoordinate_frickeCayley hN (by simpa using hs),
    frickeDiskCoordinate_frickeCayley hN hs]
  norm_num

/-- The Cayley transform of the half-rapidity imbalance is the logarithmic
Fricke scale. -/
theorem frickeCayley_tanh_half (N u : ℝ) :
    frickeCayley N (Real.tanh (u / 2)) = frickeAxis N u := by
  have hsum : Real.exp (u / 2) + Real.exp (-(u / 2)) ≠ 0 := by positivity
  have htanh : 1 - Real.tanh (u / 2) ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (Real.tanh_lt_one _))
  have hu : u = u / 2 + u / 2 := by ring
  unfold frickeCayley frickeAxis
  rw [Real.tanh_eq]
  rw [Real.exp_neg]
  congr 1
  rw [hu, Real.exp_add]
  field_simp [hsum, Real.exp_ne_zero]
  ring

/-- The centered disk coordinate of logarithmic scale is exactly the
half-rapidity `tanh` used by the horizon mirror weights. -/
theorem frickeDiskCoordinate_frickeAxis_eq_tanh {N : ℝ} (hN : 0 < N)
    (u : ℝ) :
    frickeDiskCoordinate N (frickeAxis N u) = (Real.tanh (u / 2) : ℂ) := by
  rw [← frickeCayley_tanh_half N u]
  exact frickeDiskCoordinate_frickeCayley hN (Real.abs_tanh_lt_one _)

/-- The quotient coordinate of the local two-sheeted cover. -/
def frickeQuotientCoordinate (N : ℝ) (tau : ℂ) : ℂ :=
  frickeDiskCoordinate N tau ^ 2

/-- The quotient forgets the sign of the physical sheet coordinate. -/
theorem frickeQuotientCoordinate_frickeCayley {N s : ℝ} (hN : 0 < N)
    (hs : |s| < 1) :
    frickeQuotientCoordinate N (frickeCayley N s) = (s : ℂ) ^ 2 := by
  simp [frickeQuotientCoordinate, frickeDiskCoordinate_frickeCayley hN hs]

/-- Signed heights in the open physical cell range. -/
abbrev SignedHeight := {s : ℝ // |s| < 1}

/-- Reflection through the rank-two sheet. -/
def signedHeightReflection (s : SignedHeight) : SignedHeight :=
  ⟨-s.1, by simpa using s.2⟩

/-- The explicit configuration-to-modular-parameter map for the signed-height
cell family. -/
def signedHeightProjection (N : ℝ) (s : SignedHeight) : ℂ :=
  frickeCayley N s.1

/-- The exact commuting-square condition required of any proposed geometric
lift of Fricke.  This condition alone does not say that `eversion` is a sphere
eversion or provide a regular homotopy realizing it. -/
def FrickeEquivariantProjection {Configuration : Type*} (N : ℝ)
    (eversion : Configuration → Configuration)
    (project : Configuration → ℂ) : Prop :=
  ∀ q, project (eversion q) = frickeMobius N (project q)

/-- Logarithmic sign reversal is an exact equivariant model of Fricke on the
normalized imaginary axis.  It is the arithmetic scale model, not a physical
sphere-eversion construction. -/
theorem frickeAxis_equivariant {N : ℝ} (hN : 0 < N) :
    FrickeEquivariantProjection N (fun u : ℝ ↦ -u) (frickeAxis N) := by
  intro u
  exact (frickeMobius_frickeAxis hN u).symm

/-- The fixed-face signed-height cell has an explicit Fricke-equivariant
projection.  This supplies the finite cell commuting square; it does not by
itself construct a regular homotopy of an immersed sphere. -/
theorem signedHeightProjection_equivariant {N : ℝ} (hN : 0 < N) :
    FrickeEquivariantProjection N signedHeightReflection
      (signedHeightProjection N) := by
  intro s
  exact (frickeMobius_frickeCayley hN s.2).symm

#print axioms frickeMobius
#print axioms frickeAxis
#print axioms frickeAxis_re
#print axioms frickeAxis_im_pos
#print axioms frickeMobius_frickeAxis
#print axioms frickeMobius_selfDual_fixed
#print axioms frickeMobius_frickeAxis_involutive
#print axioms frickeCayley
#print axioms frickeDiskCoordinate
#print axioms frickeCayley_im_pos
#print axioms frickeDiskCoordinate_frickeCayley
#print axioms frickeMobius_frickeCayley
#print axioms frickeDiskCoordinate_frickeMobius_frickeCayley
#print axioms frickeCayley_tanh_half
#print axioms frickeDiskCoordinate_frickeAxis_eq_tanh
#print axioms frickeQuotientCoordinate
#print axioms frickeQuotientCoordinate_frickeCayley
#print axioms SignedHeight
#print axioms signedHeightReflection
#print axioms signedHeightProjection
#print axioms FrickeEquivariantProjection
#print axioms frickeAxis_equivariant
#print axioms signedHeightProjection_equivariant

end

end RHClose.GoldenFrickeScaleReflection
