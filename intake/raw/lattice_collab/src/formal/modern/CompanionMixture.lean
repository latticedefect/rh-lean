import Mathlib

/-!
Finite algebra for the V113 degree-32 companion formulas. This module does not
identify these formulas with complete octavian shell operators: that identification
is still a paper/external input. It proves the interpolation and variance identities
without any prime distribution or signed-gate hypothesis.
-/
namespace DesertCompanion
noncomputable section

def mix3 (w x : Fin 3 → ℝ) : ℝ := w 0*x 0 + w 1*x 1 + w 2*x 2

def pairVariance (w x : Fin 3 → ℝ) : ℝ :=
  w 0*w 1*(x 0-x 1)^2 + w 0*w 2*(x 0-x 2)^2 + w 1*w 2*(x 1-x 2)^2

theorem variance_identity (w x : Fin 3 → ℝ) (hw : w 0+w 1+w 2=1) :
    mix3 w (fun j => x j^2) - (mix3 w x)^2 = pairVariance w x := by
  dsimp [mix3, pairVariance]
  have h2 : w 2=1-w 0-w 1 := by linarith
  rw [h2]
  ring

theorem pairVariance_nonneg (w x : Fin 3 → ℝ) (hw : ∀ j, 0≤w j) :
    0≤pairVariance w x := by
  unfold pairVariance
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  positivity

theorem primePower_defect (w x : Fin 3 → ℝ) (q : ℝ)
    (hw : w 0+w 1+w 2=1) :
    (mix3 w x)^2 - mix3 w (fun j => x j^2-q) - q = -pairVariance w x := by
  have h := variance_identity w x hw
  have hq := congrArg (fun z : ℝ => z*q) hw
  dsimp [mix3] at h ⊢
  nlinarith [hq]

theorem primePower_defect_nonpos (w x : Fin 3 → ℝ) (q : ℝ)
    (hw : w 0+w 1+w 2=1) (hpos : ∀ j, 0≤w j) :
    (mix3 w x)^2 - mix3 w (fun j => x j^2-q) - q ≤ 0 := by
  rw [primePower_defect w x q hw]
  exact neg_nonpos.mpr (pairVariance_nonneg w x hpos)

/-- The three scalar coefficient coordinates recorded in V113. -/
def cubicValue (a b c z : ℝ) : ℝ :=
  a + (z-1416)*b + (-z^2/72+2025*z+478120448)*c

def companionValue (a b c alpha : ℝ) : ℝ :=
  a + (alpha-1416)*b + (762*alpha-24252480)*c

/-- A fixed weight vector works for every coefficient triple, hence is independent
of n whenever the recorded all-shell formula has been justified. -/
theorem interpolation_identity (w beta : Fin 3 → ℝ) (alpha a b c : ℝ)
    (h0 : w 0+w 1+w 2=1)
    (h1 : mix3 w beta=alpha)
    (h2 : mix3 w (fun j => beta j^2)=90936*alpha+36170850816) :
    mix3 w (fun j => cubicValue a b c (beta j))=companionValue a b c alpha := by
  dsimp [mix3, cubicValue, companionValue] at *
  linear_combination
    (a-1416*b+478120448*c)*h0 + (b+2025*c)*h1 - c/72*h2

/-- Numerator in the Lagrange weights for the cubic A2/240 spectrum. -/
def weightNumerator (alpha beta : ℝ) : ℝ :=
  beta^2+(alpha-139656)*beta-48720*alpha-23037488640

def cubicDerivative (beta : ℝ) : ℝ := 3*beta^2-279312*beta-59208339456

def spectralWeight (alpha beta : ℝ) : ℝ :=
  weightNumerator alpha beta / cubicDerivative beta

/-- Bounds contain both exact quadratic companion eigenvalues. -/
theorem weight_left_pos (alpha beta : ℝ)
    (ha : -10627≤alpha ∧ alpha≤61104)
    (hb : -165110≤beta ∧ beta≤-165109) : 0<spectralWeight alpha beta := by
  have hn : 0<weightNumerator alpha beta := by
    unfold weightNumerator
    nlinarith [sq_nonneg (beta+165109),
      mul_nonneg (sub_nonneg.mpr ha.2) (show 0≤48720-beta by linarith)]
  have hd : 0<cubicDerivative beta := by
    unfold cubicDerivative
    nlinarith [sq_nonneg (beta+165109)]
  exact div_pos hn hd

theorem weight_middle_pos (alpha beta : ℝ)
    (ha : -10627≤alpha ∧ alpha≤61104)
    (hb : -26809≤beta ∧ beta≤-26808) : 0<spectralWeight alpha beta := by
  have hn : weightNumerator alpha beta<0 := by
    unfold weightNumerator
    nlinarith [mul_nonneg (show 0≤beta+26809 by linarith)
        (show 0≤-26808-beta by linarith),
      mul_nonneg (show 0≤alpha+10627 by linarith) (show 0≤48720-beta by linarith)]
  have hd : cubicDerivative beta<0 := by
    unfold cubicDerivative
    nlinarith [mul_nonneg (show 0≤beta+26809 by linarith)
      (show 0≤-26808-beta by linarith)]
  exact div_pos_of_neg_of_neg hn hd

theorem weight_right_pos (alpha beta : ℝ)
    (ha : -10627≤alpha ∧ alpha≤61104)
    (hb : 331573≤beta ∧ beta≤331574) : 0<spectralWeight alpha beta := by
  have hn : 0<weightNumerator alpha beta := by
    unfold weightNumerator
    nlinarith [sq_nonneg (beta-331573),
      mul_nonneg (show 0≤alpha+10627 by linarith) (show 0≤beta-48720 by linarith)]
  have hd : 0<cubicDerivative beta := by
    unfold cubicDerivative
    nlinarith [sq_nonneg (beta-331573)]
  exact div_pos hn hd

/-- The Lagrange formula uses only three distinct nodes and two prescribed moments. -/
def lagrangeWeight (alpha moment x y z : ℝ) : ℝ :=
  (moment-(y+z)*alpha+y*z)/((x-y)*(x-z))

theorem lagrange_moments (alpha moment x y z : ℝ)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    let u := lagrangeWeight alpha moment x y z
    let v := lagrangeWeight alpha moment y x z
    let w := lagrangeWeight alpha moment z x y
    u+v+w=1 ∧ u*x+v*y+w*z=alpha ∧ u*x^2+v*y^2+w*z^2=moment := by
  dsimp [lagrangeWeight]
  have hxy' : x-y≠0 := sub_ne_zero.mpr hxy
  have hyx' : y-x≠0 := sub_ne_zero.mpr hxy.symm
  have hxz' : x-z≠0 := sub_ne_zero.mpr hxz
  have hzx' : z-x≠0 := sub_ne_zero.mpr hxz.symm
  have hyz' : y-z≠0 := sub_ne_zero.mpr hyz
  have hzy' : z-y≠0 := sub_ne_zero.mpr hyz.symm
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- These two symmetric equations are the displayed cubic's first Vieta data. -/
theorem spectralWeight_eq_lagrange (alpha x y z : ℝ)
    (hs : x+y+z=139656) (hp : x*y+x*z+y*z= -59208339456) :
    spectralWeight alpha x =
      lagrangeWeight alpha (90936*alpha+36170850816) x y z := by
  have hsx := congrArg (fun v : ℝ => x*v) hs
  have hsa := congrArg (fun v : ℝ => alpha*v) hs
  have hd : cubicDerivative x=(x-y)*(x-z) := by
    unfold cubicDerivative
    nlinarith [hsx]
  have hn : weightNumerator alpha x =
      (90936*alpha+36170850816)-(y+z)*alpha+y*z := by
    unfold weightNumerator
    nlinarith [hsx,hsa]
  unfold spectralWeight lagrangeWeight
  rw [hd,hn]

/-- Full interpolation by the explicit rational weights, conditional only on
stated real root data. Actual shell identification is deliberately absent. -/
theorem explicit_spectral_interpolation (alpha x y z a b c : ℝ)
    (hs : x+y+z=139656) (hp : x*y+x*z+y*z= -59208339456)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    spectralWeight alpha x*cubicValue a b c x +
    spectralWeight alpha y*cubicValue a b c y +
    spectralWeight alpha z*cubicValue a b c z = companionValue a b c alpha := by
  rw [spectralWeight_eq_lagrange alpha x y z hs hp,
      spectralWeight_eq_lagrange alpha y x z (by linarith) (by nlinarith),
      spectralWeight_eq_lagrange alpha z x y (by linarith) (by nlinarith)]
  obtain ⟨h0,h1,h2⟩ := lagrange_moments alpha (90936*alpha+36170850816) x y z hxy hxz hyz
  unfold cubicValue companionValue
  linear_combination
    (a-1416*b+478120448*c)*h0 + (b+2025*c)*h1 - c/72*h2

/-- The coefficient data at n=4 give a strictly nonzero prime-power defect. -/
theorem prime_two_defect_exact (alpha : ℝ)
    (h : 5*alpha^2-252384*alpha-3246704640=0) :
    alpha^2 - companionValue 271386688 145800 (-72) alpha - 2^35 =
      -(202296/5)*alpha-35521509888 := by
  unfold companionValue
  nlinarith

theorem prime_two_defect_neg (alpha : ℝ)
    (h : 5*alpha^2-252384*alpha-3246704640=0) (ha : -10627≤alpha) :
    alpha^2 - companionValue 271386688 145800 (-72) alpha - 2^35 < 0 := by
  rw [prime_two_defect_exact alpha h]
  linarith

/-- Convex compression applies to signed inputs as well; the upper bounds on the
three inputs are explicit hypotheses and are not supplied by this theorem. -/
theorem mix3_le (w x : Fin 3 → ℝ) (upper : ℝ)
    (hw : w 0+w 1+w 2=1) (hpos : ∀ j,0≤w j) (hx : ∀ j,x j≤upper) :
    mix3 w x≤upper := by
  have h0 := mul_le_mul_of_nonneg_left (hx 0) (hpos 0)
  have h1 := mul_le_mul_of_nonneg_left (hx 1) (hpos 1)
  have h2 := mul_le_mul_of_nonneg_left (hx 2) (hpos 2)
  have hu := congrArg (fun z : ℝ => z*upper) hw
  dsimp [mix3]
  nlinarith

/-- No positivity assumption is made on the arithmetic coefficients here. -/
theorem mix3_signed_sum {ι : Type*} (s : Finset ι) (w : Fin 3 → ℝ)
    (coeff : ι → ℝ) (channel : ι → Fin 3 → ℝ) :
    (∑ n ∈ s, coeff n*mix3 w (channel n)) =
      mix3 w (fun j => ∑ n ∈ s, coeff n*channel n j) := by
  dsimp [mix3]
  simp only [mul_add, Finset.sum_add_distrib]
  simp only [Finset.mul_sum, mul_left_comm]

#print axioms variance_identity
#print axioms primePower_defect
#print axioms interpolation_identity
#print axioms weight_left_pos
#print axioms weight_middle_pos
#print axioms weight_right_pos
#print axioms lagrange_moments
#print axioms spectralWeight_eq_lagrange
#print axioms explicit_spectral_interpolation
#print axioms prime_two_defect_exact
#print axioms prime_two_defect_neg
#print axioms mix3_le
#print axioms mix3_signed_sum
#print axioms pairVariance_nonneg
#print axioms primePower_defect_nonpos
end
end DesertCompanion
