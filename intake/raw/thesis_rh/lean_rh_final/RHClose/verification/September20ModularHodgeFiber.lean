import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import RHClose.GoldenFrickeScaleReflection

/-!
Exact coordinate checks for the Hodge circle over a modular curve.
For E_tau = C/(Z + tau Z), the differential a dz has squared Hodge norm
|a|^2 Im(tau). The SL2(Z) invariance proved below therefore restricts to
every prime-level congruence subgroup; no prime census is used.

The two Hecke formulas check the normalized differential pullbacks in the
standard lattice charts tau -> q tau and tau -> (tau+b)/q. Construction of
the elliptic curves/isogenies and their compactification is not formalized
here. Nor is a Ricci-flow PDE or a transfer to the zeta Weil form asserted.
-/

namespace RHClose.Verification.ModularHodgeFiber

open Complex UpperHalfPlane Matrix
open scoped MatrixGroups ComplexConjugate

noncomputable section

def fiberMass (y : ℝ) (a : ℂ) : ℝ := Complex.normSq a * y

def hodgeMass (tau : ℍ) (a : ℂ) : ℝ := fiberMass tau.im a

/-- The natural Hodge metric descends under the actual modular action. -/
theorem hodgeMass_modular (g : SL(2, ℤ)) (tau : ℍ) (a : ℂ) :
    hodgeMass (g • tau) (denom g tau * a) = hodgeMass tau a := by
  have hd : Complex.normSq (denom g tau) ≠ 0 :=
    (normSq_denom_pos (g : GL (Fin 2) ℝ) tau.im_ne_zero).ne'
  unfold hodgeMass fiberMass
  rw [Complex.normSq_mul, ModularGroup.im_smul_eq_div_normSq]
  field_simp

/-- After unit normalization the modular automorphy factor is a phase. -/
def unitFiberFactor (g : SL(2, ℤ)) (tau : ℍ) : ℂ :=
  denom g tau / (‖denom g tau‖ : ℂ)

theorem unitFiberFactor_norm (g : SL(2, ℤ)) (tau : ℍ) :
    ‖unitFiberFactor g tau‖ = 1 := by
  have hd : denom g tau ≠ 0 := denom_ne_zero (g : GL (Fin 2) ℝ) tau
  rw [unitFiberFactor, norm_div, Complex.norm_real,
    norm_norm, div_self (norm_ne_zero_iff.mpr hd)]

/-- In the tau -> q tau chart, pullback is a -> q a. Dividing by sqrt(q)
gives a -> sqrt(q) a and preserves the Hodge norm between the two fibers. -/
theorem normalized_hecke_infinity_mass {q : ℝ} (hq : 0 < q) (y : ℝ) (a : ℂ) :
    fiberMass y ((Real.sqrt q : ℂ) * a) = fiberMass (q * y) a := by
  unfold fiberMass
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  have hs : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  rw [hs]
  ring

/-- In the tau -> (tau+b)/q chart, pullback is a -> a. Dividing by sqrt(q)
preserves the Hodge norm since the target imaginary coordinate is y/q. -/
theorem normalized_hecke_finite_mass {q : ℝ} (hq : 0 < q) (y : ℝ) (a : ℂ) :
    fiberMass y ((Real.sqrt q : ℂ)⁻¹ * a) = fiberMass (y / q) a := by
  unfold fiberMass
  rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal]
  have hs : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  rw [hs]
  ring

/-- The normalized dual transports cancel, retaining the complex amplitude. -/
theorem normalized_dual_roundtrip {q : ℝ} (hq : 0 < q) (a : ℂ) :
    (Real.sqrt q : ℂ)⁻¹ * ((Real.sqrt q : ℂ) * a) = a := by
  have hs : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- Local conformal scaling on a real two-dimensional fiber: inverse metric
and area factors cancel in the differential's L2 norm. This is the scaling
identity only, not a theorem constructing a geometric Ricci flow. -/
theorem fiber_L2_conformal_scaling {epsilon : ℝ} (he : epsilon ≠ 0)
    (pointNormSq areaDensity : ℝ) :
    (pointNormSq / epsilon) * (epsilon * areaDensity) = pointNormSq * areaDensity := by
  field_simp

/-! ## The actual Fricke automorphy factor on the Hodge fiber

Use the determinant-one real matrix [[0,-1/sqrt(N)],[sqrt(N),0]].
Its base action is the existing frickeMobius, but its Hodge factor is
sqrt(N)*tau. This particular lift squares to -1 on weight one. A different
constant phase convention can change the lifted square; no convention is
silently identified with the normalized dual-isogeny round trip above.
-/

open RHClose.GoldenFrickeScaleReflection

def frickeFiberFactor (N : ℝ) (tau : ℂ) : ℂ := (Real.sqrt N : ℂ) * tau

/-- Two standard Fricke lifts return the base point with a fiber half-turn. -/
theorem frickeFiberFactor_roundtrip {N : ℝ} (hN : 0 < N)
    {tau : ℂ} (htau : tau ≠ 0) :
    frickeFiberFactor N (frickeMobius N tau) * frickeFiberFactor N tau = -1 := by
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt hN.le
  unfold frickeFiberFactor frickeMobius
  field_simp
  linear_combination -hs

/-- Every tensor weight retains its correct central sign. -/
theorem frickeFiberFactor_weight_roundtrip {N : ℝ} (hN : 0 < N)
    {tau : ℂ} (htau : tau ≠ 0) (k : ℕ) (a : ℂ) :
    frickeFiberFactor N (frickeMobius N tau) ^ k *
      (frickeFiberFactor N tau ^ k * a) = (-1 : ℂ) ^ k * a := by
  rw [← mul_assoc, ← mul_pow, frickeFiberFactor_roundtrip hN htau]

/-- The weight-two double copy is an involution even though weight one
has the central minus sign. This is tensor-weight algebra, not a Weil gap. -/
theorem frickeFiberFactor_double_copy {N : ℝ} (hN : 0 < N)
    {tau : ℂ} (htau : tau ≠ 0) (a : ℂ) :
    frickeFiberFactor N (frickeMobius N tau) ^ 2 *
      (frickeFiberFactor N tau ^ 2 * a) = a := by
  simpa using frickeFiberFactor_weight_roundtrip hN htau 2 a

/-- Imaginary-coordinate change at Fricke, keeping the denominator metric. -/
theorem frickeMobius_im {N : ℝ} (hN : 0 < N)
    {tau : ℂ} (htau : tau ≠ 0) :
    (frickeMobius N tau).im = tau.im / (N * Complex.normSq tau) := by
  have hnorm : Complex.normSq tau ≠ 0 := (Complex.normSq_pos.mpr htau).ne'
  simp only [frickeMobius, Complex.div_im, Complex.neg_im, Complex.one_im,
    neg_zero, Complex.neg_re, Complex.one_re, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    zero_div, sub_zero, add_zero, Complex.normSq_mul,
    Complex.normSq_ofReal]
  field_simp
  ring

/-- The lifted Fricke map preserves the Hodge norm, not just the base. -/
theorem frickeFiberFactor_preserves_mass {N : ℝ} (hN : 0 < N)
    {tau : ℂ} (htau : tau ≠ 0) (a : ℂ) :
    fiberMass (frickeMobius N tau).im (frickeFiberFactor N tau * a) =
      fiberMass tau.im a := by
  have hnorm : Complex.normSq tau ≠ 0 := (Complex.normSq_pos.mpr htau).ne'
  have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  unfold fiberMass frickeFiberFactor
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, hs,
    frickeMobius_im hN htau]
  field_simp

/-- On the complex-time chart, the omitted Hodge factor is i exp(z).
The reciprocal base coordinate alone therefore does not describe the lift. -/
theorem frickeFiberFactor_complex_time {N : ℝ} (hN : 0 < N) (z : ℂ) :
    frickeFiberFactor N (Complex.I * Complex.exp z / (Real.sqrt N : ℂ)) =
      Complex.I * Complex.exp z := by
  have hs : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hN).ne'
  unfold frickeFiberFactor
  field_simp

/-- Joint base reversal and Hodge transport retains the central half-turn
for every complex time, including nonzero real Ricci-scale depth. -/
theorem complex_time_lift_roundtrip (z : ℂ) :
    (Complex.I * Complex.exp (-z)) * (Complex.I * Complex.exp z) = -1 := by
  have he : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    _ = (Complex.I * Complex.I) * (Complex.exp (-z) * Complex.exp z) := by ring
    _ = -1 := by rw [he, mul_one, ← pow_two, Complex.I_sq]

/-- The Hermitian pairing is different from holomorphic composition.
With the reflected argument -conj(z), both Hodge factors cancel and the
actual initial amplitude is retained. The central sign cannot be inserted
into a Born pairing without also conjugating the fiber factor. -/
theorem complex_time_lift_born_pair (z a : ℂ) :
    conj (Complex.I * Complex.exp (-conj z) * a) *
      (Complex.I * Complex.exp z * a) = (Complex.normSq a : ℂ) := by
  have hstar : conj (Complex.I * Complex.exp (-conj z)) =
      -Complex.I * Complex.exp (-z) := by
    rw [map_mul, Complex.conj_I, ← Complex.exp_conj]
    simp
  have he : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [map_mul, hstar]
  calc
    _ = -(Complex.I * Complex.I) *
        (Complex.exp (-z) * Complex.exp z) * (conj a * a) := by ring
    _ = _ := by
      rw [he, ← pow_two Complex.I, Complex.I_sq]
      simpa using (Complex.normSq_eq_conj_mul_self (z := a)).symm

end

end RHClose.Verification.ModularHodgeFiber

#print axioms RHClose.Verification.ModularHodgeFiber.fiberMass
#print axioms RHClose.Verification.ModularHodgeFiber.hodgeMass
#print axioms RHClose.Verification.ModularHodgeFiber.unitFiberFactor
#print axioms RHClose.Verification.ModularHodgeFiber.hodgeMass_modular
#print axioms RHClose.Verification.ModularHodgeFiber.unitFiberFactor_norm
#print axioms RHClose.Verification.ModularHodgeFiber.normalized_hecke_infinity_mass
#print axioms RHClose.Verification.ModularHodgeFiber.normalized_hecke_finite_mass
#print axioms RHClose.Verification.ModularHodgeFiber.normalized_dual_roundtrip
#print axioms RHClose.Verification.ModularHodgeFiber.fiber_L2_conformal_scaling
#print axioms RHClose.Verification.ModularHodgeFiber.frickeFiberFactor
#print axioms RHClose.Verification.ModularHodgeFiber.frickeFiberFactor_roundtrip
#print axioms RHClose.Verification.ModularHodgeFiber.frickeFiberFactor_weight_roundtrip
#print axioms RHClose.Verification.ModularHodgeFiber.frickeFiberFactor_double_copy
#print axioms RHClose.Verification.ModularHodgeFiber.frickeMobius_im
#print axioms RHClose.Verification.ModularHodgeFiber.frickeFiberFactor_preserves_mass
#print axioms RHClose.Verification.ModularHodgeFiber.frickeFiberFactor_complex_time
#print axioms RHClose.Verification.ModularHodgeFiber.complex_time_lift_roundtrip
#print axioms RHClose.Verification.ModularHodgeFiber.complex_time_lift_born_pair
