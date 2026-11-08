import ProjectedCubicStability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Development source for the V298 width-2/4 multiplier algebra.

The coefficient lists are the literal coefficients in the frozen V297
CERTIFICATE.json. That file is guidance for these definitions, never a proof
premise. The identities below are proved by ring normalization; the signs use
internally proved enclosures of the actual real constants and rational arithmetic.

This module contains no integration or Mellin-transform dictionary. In particular,
the common-mode hypotheses of `actual_resultant_zero_of_common` are algebraic
hypotheses; no assertion about zeros of the integral multipliers is imported.
Development compilation is separate from full-unit axiom audit and independent review.
-/

namespace DesertTargetAudit.V298

namespace MultiplierAlgebra

/-- A term `coefficient * L^logPower * r^rootPower`. -/
structure Monomial where
  coefficient : ℚ
  logPower : ℕ
  rootPower : ℕ

def evalTerms {K : Type*} [Field K] [CharZero K] (L r : K) : List Monomial → K
  | [] => 0
  | m :: ms => (m.coefficient : K) * L ^ m.logPower * r ^ m.rootPower +
      evalTerms L r ms

/-- Coefficient of `z^0` in the frozen, unshifted quotient. -/
def c0Terms : List Monomial :=
  [⟨-128 / 3, 9, 1⟩, ⟨64, 9, 0⟩,
   ⟨512, 8, 1⟩, ⟨-2176 / 3, 8, 0⟩,
   ⟨-1240 / 3, 7, 1⟩, ⟨588, 7, 0⟩,
   ⟨-448, 6, 1⟩, ⟨1880 / 3, 6, 0⟩,
   ⟨424, 5, 1⟩, ⟨-602, 5, 0⟩,
   ⟨80, 4, 1⟩, ⟨-108, 4, 0⟩,
   ⟨-310 / 3, 3, 1⟩, ⟨146, 3, 0⟩,
   ⟨8, 2, 1⟩, ⟨-12, 2, 0⟩]

/-- Coefficient of `z^1` in the frozen, unshifted quotient. -/
def c1Terms : List Monomial :=
  [⟨-256 / 3, 9, 1⟩, ⟨128, 9, 0⟩,
   ⟨440, 8, 1⟩, ⟨-1820 / 3, 8, 0⟩,
   ⟨-672, 7, 1⟩, ⟨952, 7, 0⟩,
   ⟨-488, 6, 1⟩, ⟨2000 / 3, 6, 0⟩,
   ⟨3548 / 3, 5, 1⟩, ⟨-1694, 5, 0⟩,
   ⟨-137, 4, 1⟩, ⟨1327 / 6, 4, 0⟩,
   ⟨-392, 3, 1⟩, ⟨556, 3, 0⟩,
   ⟨120, 2, 1⟩, ⟨-174, 2, 0⟩]

/-- Coefficient of `z^2` in the frozen, unshifted quotient. -/
def c2Terms : List Monomial :=
  [⟨-128 / 3, 9, 1⟩, ⟨64, 9, 0⟩,
   ⟨-720, 8, 1⟩, ⟨3248 / 3, 8, 0⟩,
   ⟨1672, 7, 1⟩, ⟨-2420, 7, 0⟩,
   ⟨-936, 6, 1⟩, ⟨3992 / 3, 6, 0⟩,
   ⟨736 / 3, 5, 1⟩, ⟨-402, 5, 0⟩,
   ⟨28, 4, 1⟩, ⟨10 / 3, 4, 0⟩,
   ⟨-1358 / 3, 3, 1⟩, ⟨650, 3, 0⟩,
   ⟨248, 2, 1⟩, ⟨-360, 2, 0⟩]

/-- Leading coefficient of the frozen quotient and of its translate. -/
def c3Terms : List Monomial :=
  [⟨-640, 8, 1⟩, ⟨976, 8, 0⟩,
   ⟨1952, 7, 1⟩, ⟨-2856, 7, 0⟩,
   ⟨-1616, 6, 1⟩, ⟨7000 / 3, 6, 0⟩,
   ⟨-296 / 3, 5, 1⟩, ⟨100, 5, 0⟩,
   ⟨540, 4, 1⟩, ⟨-2242 / 3, 4, 0⟩,
   ⟨-356, 3, 1⟩, ⟨516, 3, 0⟩,
   ⟨152, 2, 1⟩, ⟨-222, 2, 0⟩]

/-- Constant coefficient of `Qhat(s - 1/2)`. -/
def a0Terms : List Monomial :=
  [⟨-32 / 3, 9, 1⟩, ⟨16, 9, 0⟩,
   ⟨192, 8, 1⟩, ⟨-820 / 3, 8, 0⟩,
   ⟨290 / 3, 7, 1⟩, ⟨-136, 7, 0⟩,
   ⟨-236, 6, 1⟩, ⟨1003 / 3, 6, 0⟩,
   ⟨-281 / 3, 5, 1⟩, ⟨132, 5, 0⟩,
   ⟨88, 4, 1⟩, ⟨-373 / 3, 4, 0⟩,
   ⟨24, 3, 1⟩, ⟨-34, 3, 0⟩,
   ⟨-9, 2, 1⟩, ⟨51 / 4, 2, 0⟩]

/-- Linear coefficient of `Qhat(s - 1/2)`. -/
def a1Terms : List Monomial :=
  [⟨-128 / 3, 9, 1⟩, ⟨64, 9, 0⟩,
   ⟨680, 8, 1⟩, ⟨-2872 / 3, 8, 0⟩,
   ⟨-880, 7, 1⟩, ⟨1230, 7, 0⟩,
   ⟨-764, 6, 1⟩, ⟨1086, 6, 0⟩,
   ⟨2590 / 3, 5, 1⟩, ⟨-1217, 5, 0⟩,
   ⟨240, 4, 1⟩, ⟨-1028 / 3, 4, 0⟩,
   ⟨-619 / 3, 3, 1⟩, ⟨293, 3, 0⟩,
   ⟨-14, 2, 1⟩, ⟨39 / 2, 2, 0⟩]

/-- Quadratic coefficient of `Qhat(s - 1/2)`. -/
def a2Terms : List Monomial :=
  [⟨-128 / 3, 9, 1⟩, ⟨64, 9, 0⟩,
   ⟨240, 8, 1⟩, ⟨-1144 / 3, 8, 0⟩,
   ⟨-1256, 7, 1⟩, ⟨1864, 7, 0⟩,
   ⟨1488, 6, 1⟩, ⟨-6508 / 3, 6, 0⟩,
   ⟨1180 / 3, 5, 1⟩, ⟨-552, 5, 0⟩,
   ⟨-782, 4, 1⟩, ⟨3373 / 3, 4, 0⟩,
   ⟨244 / 3, 3, 1⟩, ⟨-124, 3, 0⟩,
   ⟨20, 2, 1⟩, ⟨-27, 2, 0⟩]

def qhat {K : Type*} [Field K] [CharZero K] (L r z : K) : K :=
  evalTerms L r c3Terms * z ^ 3 + evalTerms L r c2Terms * z ^ 2 +
    evalTerms L r c1Terms * z + evalTerms L r c0Terms

def shifted {K : Type*} [Field K] [CharZero K] (L r s : K) : K :=
  evalTerms L r c3Terms * s ^ 3 + evalTerms L r a2Terms * s ^ 2 +
    evalTerms L r a1Terms * s + evalTerms L r a0Terms

theorem qhat_shift {K : Type*} [Field K] [CharZero K] (L r s : K) :
    qhat L r (s - 1 / 2) = shifted L r s := by
  norm_num [qhat, shifted, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms,
    a0Terms, a1Terms, a2Terms]
  ring

/-- The actual continuum variance expression, before specialization of width. -/
def widthVariance {K : Type*} [Field K] (w L : K) : K :=
  ((w - 1) ^ 2 - w * L ^ 2) / (w - 1)

def widthCovariance {K : Type*} [Field K] (L r : K) : K :=
  4 * L * (r - 1) - (r + 1) * L ^ 2

/-- Literal `V_w * A_w` from ROOT_TRANSFER_REDUCTION, with no division by V. -/
def widthAhat {K : Type*} [Field K] (w L r z : K) : K :=
  widthVariance w L * (2 * (r - 1)) * (z + 1 / 2) * (z + 1) ^ 2 -
    widthVariance w L * L * r * z * (z + 1) ^ 2 -
    widthCovariance L r * w * z * (z + 1 / 2) *
      ((1 - L / (w - 1)) * (z + 1) - 1)

/-- Literal `V_w * B_w` from ROOT_TRANSFER_REDUCTION, with no division by V. -/
def widthBhat {K : Type*} [Field K] (w L r z : K) : K :=
  -widthVariance w L * (2 * (r - 1)) * (z + 1 / 2) * (z + 1) ^ 2 +
    widthVariance w L * L * z * (z + 1) ^ 2 -
    widthCovariance L r * z * (z + 1 / 2) *
      ((w * L / (w - 1) - 1) * (z + 1) + 1)

/-- Explicit elimination expression, including all forced factors. -/
def resultant {K : Type*} [Field K] (L r z : K) : K :=
  widthAhat 4 (2 * L) 2 z * (widthBhat 2 L r z) ^ 2 +
    widthBhat 4 (2 * L) 2 z * (widthAhat 2 L r z) ^ 2

theorem variance_two {K : Type*} [Field K] [CharZero K] (L : K) :
    widthVariance 2 L = 1 - 2 * L ^ 2 := by
  norm_num [widthVariance]

theorem variance_four {K : Type*} [Field K] [CharZero K] (L : K) :
    widthVariance 4 (2 * L) = 3 - 16 / 3 * L ^ 2 := by
  norm_num [widthVariance]
  ring

/- The coefficientwise assembly keeps each ring normalization below the default
per-declaration proof limit. All coefficient identities are checked internally. -/

private structure FourCoeffs (K : Type*) where
  t0 : K
  t1 : K
  t2 : K
  t3 : K

private def evalFour {K : Type*} [Field K] (a : FourCoeffs K) (z : K) : K :=
  a.t3 * z^3 + a.t2 * z^2 + a.t1 * z + a.t0

private def twoACoeffs {K : Type*} [Field K] (L r : K) : FourCoeffs K :=
  ⟨-2 * L^2*r + 2 * L^2 + r - 1,
   L^3*r - L^3 - 4 * L^2*r + 4 * L^2 - L*r + 4 * r - 4,
   L^3*r - 3 * L^3 + 3 * L^2*r - L^2 - 6 * L*r + 4 * L + 5 * r - 5,
   -2 * L^3 + 6 * L^2*r - 2 * L^2 - 9 * L*r + 8 * L + 2 * r - 2⟩

private def twoBCoeffs {K : Type*} [Field K] (L r : K) : FourCoeffs K :=
  ⟨2 * L^2*r - 2 * L^2 - r + 1,
   L^3*r - L^3 + 4 * L^2*r - 4 * L^2 + L - 4 * r + 4,
   3 * L^3*r - L^3 - 5/2 * L^2*r + 3/2 * L^2 + 2 * L*r - 5 * r + 5,
   2 * L^3*r - 5 * L^2*r + 3 * L^2 + 4 * L*r - 3 * L - 2 * r + 2⟩

private def fourACoeffs {K : Type*} [Field K] (L : K) : FourCoeffs K :=
  ⟨-16/3 * L^2 + 3,
   16/3 * L^3 - 32/3 * L^2 - 12 * L + 12,
   -16/3 * L^3 + 88/3 * L^2 - 40 * L + 15,
   -32/3 * L^3 + 176/3 * L^2 - 44 * L + 6⟩

private def fourBCoeffs {K : Type*} [Field K] (L : K) : FourCoeffs K :=
  ⟨16/3 * L^2 - 3,
   16/3 * L^3 + 32/3 * L^2 + 6 * L - 12,
   80/3 * L^3 - 34/3 * L^2 + 16 * L - 15,
   64/3 * L^3 - 68/3 * L^2 + 14 * L - 6⟩

private def quotientCoeffs {K : Type*} [Field K] [CharZero K]
    (L r : K) : FourCoeffs K :=
  ⟨evalTerms L r c0Terms, evalTerms L r c1Terms,
   evalTerms L r c2Terms, evalTerms L r c3Terms⟩

private theorem widthAhat_two_expanded {K : Type*} [Field K] [CharZero K]
    (L r z : K) : widthAhat 2 L r z = evalFour (twoACoeffs L r) z := by
  norm_num [widthAhat, widthVariance, widthCovariance, evalFour, twoACoeffs]
  ring

private theorem widthBhat_two_expanded {K : Type*} [Field K] [CharZero K]
    (L r z : K) : widthBhat 2 L r z = evalFour (twoBCoeffs L r) z := by
  norm_num [widthBhat, widthVariance, widthCovariance, evalFour, twoBCoeffs]
  ring

private theorem widthAhat_four_expanded {K : Type*} [Field K] [CharZero K]
    (L z : K) : widthAhat 4 (2 * L) 2 z = evalFour (fourACoeffs L) z := by
  norm_num [widthAhat, widthVariance, widthCovariance, evalFour, fourACoeffs]
  ring

private theorem widthBhat_four_expanded {K : Type*} [Field K] [CharZero K]
    (L z : K) : widthBhat 4 (2 * L) 2 z = evalFour (fourBCoeffs L) z := by
  norm_num [widthBhat, widthVariance, widthCovariance, evalFour, fourBCoeffs]
  ring

private def squareCoeff {K : Type*} [Field K] (b : FourCoeffs K) : ℕ → K
  | 0 => b.t0^2
  | 1 => 2 * b.t0*b.t1
  | 2 => b.t1^2 + 2 * b.t0*b.t2
  | 3 => 2 * b.t0*b.t3 + 2 * b.t1*b.t2
  | 4 => b.t2^2 + 2 * b.t1*b.t3
  | 5 => 2 * b.t2*b.t3
  | 6 => b.t3^2
  | _ => 0

private def productCoeff {K : Type*} [Field K]
    (a b : FourCoeffs K) : ℕ → K
  | 0 => a.t0 * squareCoeff b 0
  | 1 => a.t0 * squareCoeff b 1 + a.t1 * squareCoeff b 0
  | 2 => a.t0 * squareCoeff b 2 + a.t1 * squareCoeff b 1 + a.t2 * squareCoeff b 0
  | 3 => a.t0 * squareCoeff b 3 + a.t1 * squareCoeff b 2 +
      a.t2 * squareCoeff b 1 + a.t3 * squareCoeff b 0
  | 4 => a.t0 * squareCoeff b 4 + a.t1 * squareCoeff b 3 +
      a.t2 * squareCoeff b 2 + a.t3 * squareCoeff b 1
  | 5 => a.t0 * squareCoeff b 5 + a.t1 * squareCoeff b 4 +
      a.t2 * squareCoeff b 3 + a.t3 * squareCoeff b 2
  | 6 => a.t0 * squareCoeff b 6 + a.t1 * squareCoeff b 5 +
      a.t2 * squareCoeff b 4 + a.t3 * squareCoeff b 3
  | 7 => a.t1 * squareCoeff b 6 + a.t2 * squareCoeff b 5 + a.t3 * squareCoeff b 4
  | 8 => a.t2 * squareCoeff b 6 + a.t3 * squareCoeff b 5
  | 9 => a.t3 * squareCoeff b 6
  | _ => 0

private def factorCoeff {K : Type*} [Field K] (q : FourCoeffs K) : ℕ → K
  | 3 => q.t0 / 2
  | 4 => 2 * q.t0 + q.t1 / 2
  | 5 => 5/2 * q.t0 + 2 * q.t1 + q.t2 / 2
  | 6 => q.t0 + 5/2 * q.t1 + 2 * q.t2 + q.t3 / 2
  | 7 => q.t1 + 5/2 * q.t2 + 2 * q.t3
  | 8 => q.t2 + 5/2 * q.t3
  | 9 => q.t3
  | _ => 0

private def evalTen {K : Type*} [Field K] (c : ℕ → K) (z : K) : K :=
  c 9 * z^9 + c 8 * z^8 + c 7 * z^7 + c 6 * z^6 + c 5 * z^5 +
    c 4 * z^4 + c 3 * z^3 + c 2 * z^2 + c 1 * z + c 0

private theorem evalTen_add {K : Type*} [Field K] (a b : ℕ → K) (z : K) :
    evalTen (fun n => a n + b n) z = evalTen a z + evalTen b z := by
  unfold evalTen
  ring

private theorem evalFour_product_square {K : Type*} [Field K]
    (a b : FourCoeffs K) (z : K) :
    evalFour a z * (evalFour b z)^2 = evalTen (productCoeff a b) z := by
  simp only [evalFour, evalTen, productCoeff, squareCoeff]
  ring

private theorem evalTen_factor {K : Type*} [Field K] [CharZero K]
    (q : FourCoeffs K) (z : K) :
    evalTen (factorCoeff q) z = z^3 * (z + 1/2) * (z + 1)^2 * evalFour q z := by
  norm_num [evalTen, factorCoeff, evalFour]
  ring

private theorem resultant_coeff_0 {K : Type*} [Field K] [CharZero K]
    (L r : K) :
    productCoeff (fourACoeffs L) (twoBCoeffs L r) 0 +
      productCoeff (fourBCoeffs L) (twoACoeffs L r) 0 = factorCoeff (quotientCoeffs L r) 0 := by
  norm_num [productCoeff, squareCoeff, fourACoeffs, fourBCoeffs, twoACoeffs, twoBCoeffs,
    factorCoeff, quotientCoeffs, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms]
  ring

private theorem resultant_coeff_1 {K : Type*} [Field K] [CharZero K]
    (L r : K) :
    productCoeff (fourACoeffs L) (twoBCoeffs L r) 1 +
      productCoeff (fourBCoeffs L) (twoACoeffs L r) 1 = factorCoeff (quotientCoeffs L r) 1 := by
  norm_num [productCoeff, squareCoeff, fourACoeffs, fourBCoeffs, twoACoeffs, twoBCoeffs,
    factorCoeff, quotientCoeffs, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms]
  ring

private theorem resultant_coeff_2 {K : Type*} [Field K] [CharZero K]
    (L r : K) :
    productCoeff (fourACoeffs L) (twoBCoeffs L r) 2 +
      productCoeff (fourBCoeffs L) (twoACoeffs L r) 2 = factorCoeff (quotientCoeffs L r) 2 := by
  norm_num [productCoeff, squareCoeff, fourACoeffs, fourBCoeffs, twoACoeffs, twoBCoeffs,
    factorCoeff, quotientCoeffs, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms]
  ring

private theorem resultant_coeff_3 {K : Type*} [Field K] [CharZero K]
    (L r : K) (hr : r^2 = 2) :
    productCoeff (fourACoeffs L) (twoBCoeffs L r) 3 +
      productCoeff (fourBCoeffs L) (twoACoeffs L r) 3 = factorCoeff (quotientCoeffs L r) 3 := by
  norm_num [productCoeff, squareCoeff, fourACoeffs, fourBCoeffs, twoACoeffs, twoBCoeffs,
    factorCoeff, quotientCoeffs, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms]
  ring_nf
  simp only [hr]
  ring

private theorem resultant_coeff_4 {K : Type*} [Field K] [CharZero K]
    (L r : K) (hr : r^2 = 2) :
    productCoeff (fourACoeffs L) (twoBCoeffs L r) 4 +
      productCoeff (fourBCoeffs L) (twoACoeffs L r) 4 = factorCoeff (quotientCoeffs L r) 4 := by
  norm_num [productCoeff, squareCoeff, fourACoeffs, fourBCoeffs, twoACoeffs, twoBCoeffs,
    factorCoeff, quotientCoeffs, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms]
  ring_nf
  simp only [hr]
  ring

private theorem resultant_coeff_5 {K : Type*} [Field K] [CharZero K]
    (L r : K) (hr : r^2 = 2) :
    productCoeff (fourACoeffs L) (twoBCoeffs L r) 5 +
      productCoeff (fourBCoeffs L) (twoACoeffs L r) 5 = factorCoeff (quotientCoeffs L r) 5 := by
  norm_num [productCoeff, squareCoeff, fourACoeffs, fourBCoeffs, twoACoeffs, twoBCoeffs,
    factorCoeff, quotientCoeffs, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms]
  ring_nf
  simp only [hr]
  ring

private theorem resultant_coeff_6 {K : Type*} [Field K] [CharZero K]
    (L r : K) (hr : r^2 = 2) :
    productCoeff (fourACoeffs L) (twoBCoeffs L r) 6 +
      productCoeff (fourBCoeffs L) (twoACoeffs L r) 6 = factorCoeff (quotientCoeffs L r) 6 := by
  norm_num [productCoeff, squareCoeff, fourACoeffs, fourBCoeffs, twoACoeffs, twoBCoeffs,
    factorCoeff, quotientCoeffs, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms]
  ring_nf
  simp only [hr]
  ring

private theorem resultant_coeff_7 {K : Type*} [Field K] [CharZero K]
    (L r : K) (hr : r^2 = 2) :
    productCoeff (fourACoeffs L) (twoBCoeffs L r) 7 +
      productCoeff (fourBCoeffs L) (twoACoeffs L r) 7 = factorCoeff (quotientCoeffs L r) 7 := by
  norm_num [productCoeff, squareCoeff, fourACoeffs, fourBCoeffs, twoACoeffs, twoBCoeffs,
    factorCoeff, quotientCoeffs, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms]
  ring_nf
  simp only [hr]
  ring

private theorem resultant_coeff_8 {K : Type*} [Field K] [CharZero K]
    (L r : K) (hr : r^2 = 2) :
    productCoeff (fourACoeffs L) (twoBCoeffs L r) 8 +
      productCoeff (fourBCoeffs L) (twoACoeffs L r) 8 = factorCoeff (quotientCoeffs L r) 8 := by
  norm_num [productCoeff, squareCoeff, fourACoeffs, fourBCoeffs, twoACoeffs, twoBCoeffs,
    factorCoeff, quotientCoeffs, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms]
  ring_nf
  simp only [hr]
  ring

private theorem resultant_coeff_9 {K : Type*} [Field K] [CharZero K]
    (L r : K) (hr : r^2 = 2) :
    productCoeff (fourACoeffs L) (twoBCoeffs L r) 9 +
      productCoeff (fourBCoeffs L) (twoACoeffs L r) 9 = factorCoeff (quotientCoeffs L r) 9 := by
  norm_num [productCoeff, squareCoeff, fourACoeffs, fourBCoeffs, twoACoeffs, twoBCoeffs,
    factorCoeff, quotientCoeffs, evalTerms, c0Terms, c1Terms, c2Terms, c3Terms]
  ring_nf
  simp only [hr]
  ring

/-- Pointwise polynomial identity in the coefficient ring with relation r²=2.
It does not identify any polynomial with an integral multiplier. -/
theorem resultant_factorization {K : Type*} [Field K] [CharZero K]
    (L r z : K) (hr : r ^ 2 = 2) :
    resultant L r z = z ^ 3 * (z + 1 / 2) * (z + 1) ^ 2 * qhat L r z := by
  unfold resultant
  rw [widthAhat_four_expanded, widthBhat_two_expanded,
    widthBhat_four_expanded, widthAhat_two_expanded]
  rw [evalFour_product_square, evalFour_product_square, ← evalTen_add]
  change evalTen _ z = z^3 * (z + 1/2) * (z + 1)^2 * evalFour (quotientCoeffs L r) z
  rw [← evalTen_factor]
  simp only [evalTen, resultant_coeff_0 L r, resultant_coeff_1 L r,
    resultant_coeff_2 L r, resultant_coeff_3 L r hr, resultant_coeff_4 L r hr,
    resultant_coeff_5 L r hr, resultant_coeff_6 L r hr, resultant_coeff_7 L r hr,
    resultant_coeff_8 L r hr, resultant_coeff_9 L r hr]

/-- Algebraic elimination retains the case Ahat₂=0 and uses no division by it. -/
theorem resultant_zero_of_common {K : Type*} [Field K]
    {L r z t : K}
    (h2 : widthAhat 2 L r z * t + widthBhat 2 L r z = 0)
    (h4 : widthAhat 4 (2 * L) 2 z * t ^ 2 + widthBhat 4 (2 * L) 2 z = 0) :
    resultant L r z = 0 := by
  calc
    resultant L r z =
        widthAhat 4 (2 * L) 2 z *
          (widthBhat 2 L r z - widthAhat 2 L r z * t) *
          (widthAhat 2 L r z * t + widthBhat 2 L r z) +
        (widthAhat 2 L r z) ^ 2 *
          (widthAhat 4 (2 * L) 2 z * t ^ 2 + widthBhat 4 (2 * L) 2 z) := by
      unfold resultant
      ring
    _ = 0 := by rw [h2, h4]; ring

/- The following decimal rationals have twenty digits after the point. Their
validity is proved here, from 24 terms of the log series and square comparisons. -/

def logLower : ℚ := 69314718055994530941 / 100000000000000000000
def logUpper : ℚ := 69314718055994530942 / 100000000000000000000
def rootLower : ℚ := 141421356237309504880 / 100000000000000000000
def rootUpper : ℚ := 141421356237309504881 / 100000000000000000000

theorem log_two_bounds :
    (logLower : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (logUpper : ℝ) := by
  have hlo := Real.sum_range_le_log_div
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) (show (1 / 3 : ℝ) < 1 by norm_num) 24
  have hhi := Real.log_div_le_sum_range_add
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) (show (1 / 3 : ℝ) < 1 by norm_num) 24
  norm_num [Finset.sum_range_succ] at hlo hhi
  norm_num [logLower, logUpper]
  constructor <;> linarith

theorem sqrt_two_bounds :
    (rootLower : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (rootUpper : ℝ) := by
  constructor
  · apply le_of_lt
    apply (Real.lt_sqrt (by norm_num [rootLower])).2
    norm_num [rootLower]
  · apply le_of_lt
    apply (Real.sqrt_lt (by norm_num) (by norm_num [rootUpper])).2
    norm_num [rootUpper]

def termLower (m : Monomial) : ℚ :=
  if 0 ≤ m.coefficient then
    m.coefficient * logLower ^ m.logPower * rootLower ^ m.rootPower
  else m.coefficient * logUpper ^ m.logPower * rootUpper ^ m.rootPower

def termUpper (m : Monomial) : ℚ :=
  if 0 ≤ m.coefficient then
    m.coefficient * logUpper ^ m.logPower * rootUpper ^ m.rootPower
  else m.coefficient * logLower ^ m.logPower * rootLower ^ m.rootPower

def termsLower : List Monomial → ℚ
  | [] => 0
  | m :: ms => termLower m + termsLower ms

def termsUpper : List Monomial → ℚ
  | [] => 0
  | m :: ms => termUpper m + termsUpper ms

/-- Soundness of the signed monomial interval operation. -/
theorem term_bounds (m : Monomial) {L r : ℝ}
    (hL : (logLower : ℝ) ≤ L ∧ L ≤ (logUpper : ℝ))
    (hr : (rootLower : ℝ) ≤ r ∧ r ≤ (rootUpper : ℝ)) :
    (termLower m : ℝ) ≤ (m.coefficient : ℝ) * L ^ m.logPower * r ^ m.rootPower ∧
      (m.coefficient : ℝ) * L ^ m.logPower * r ^ m.rootPower ≤ (termUpper m : ℝ) := by
  have hll : (0 : ℝ) ≤ logLower := by norm_num [logLower]
  have hrl : (0 : ℝ) ≤ rootLower := by norm_num [rootLower]
  have hL0 : 0 ≤ L := hll.trans hL.1
  have hr0 : 0 ≤ r := hrl.trans hr.1
  have hlo : (logLower : ℝ) ^ m.logPower * (rootLower : ℝ) ^ m.rootPower ≤
      L ^ m.logPower * r ^ m.rootPower :=
    mul_le_mul (pow_le_pow_left₀ hll hL.1 m.logPower)
      (pow_le_pow_left₀ hrl hr.1 m.rootPower)
      (pow_nonneg hrl _) (pow_nonneg hL0 _)
  have hhi : L ^ m.logPower * r ^ m.rootPower ≤
      (logUpper : ℝ) ^ m.logPower * (rootUpper : ℝ) ^ m.rootPower :=
    mul_le_mul (pow_le_pow_left₀ hL0 hL.2 m.logPower)
      (pow_le_pow_left₀ hr0 hr.2 m.rootPower)
      (pow_nonneg hr0 _) (pow_nonneg (hL0.trans hL.2) _)
  by_cases hc : 0 ≤ m.coefficient
  · have hc' : (0 : ℝ) ≤ m.coefficient := by exact_mod_cast hc
    constructor
    · simpa only [termLower, if_pos hc, Rat.cast_mul, Rat.cast_pow, mul_assoc]
        using mul_le_mul_of_nonneg_left hlo hc'
    · simpa only [termUpper, if_pos hc, Rat.cast_mul, Rat.cast_pow, mul_assoc]
        using mul_le_mul_of_nonneg_left hhi hc'
  · have hc' : (m.coefficient : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hc))
    constructor
    · simpa only [termLower, if_neg hc, Rat.cast_mul, Rat.cast_pow, mul_assoc]
        using mul_le_mul_of_nonpos_left hhi hc'
    · simpa only [termUpper, if_neg hc, Rat.cast_mul, Rat.cast_pow, mul_assoc]
        using mul_le_mul_of_nonpos_left hlo hc'

/-- Soundness for every literal coefficient list; the interval endpoints are not
accepted until the independent rational comparisons below are kernel checked. -/
theorem terms_bounds (ms : List Monomial) {L r : ℝ}
    (hL : (logLower : ℝ) ≤ L ∧ L ≤ (logUpper : ℝ))
    (hr : (rootLower : ℝ) ≤ r ∧ r ≤ (rootUpper : ℝ)) :
    (termsLower ms : ℝ) ≤ evalTerms L r ms ∧
      evalTerms L r ms ≤ (termsUpper ms : ℝ) := by
  induction ms with
  | nil => simp [termsLower, termsUpper, evalTerms]
  | cons m ms ih =>
    have hm := term_bounds m hL hr
    constructor
    · simpa only [termsLower, evalTerms, Rat.cast_add] using add_le_add hm.1 ih.1
    · simpa only [termsUpper, evalTerms, Rat.cast_add] using add_le_add hm.2 ih.2

/- These are closed rational comparisons. `norm_num` constructs proof terms;
there is no imported interval, certificate axiom, or external decision procedure. -/

private theorem lower_a0_pos : (0 : ℚ) < termsLower a0Terms := by
  norm_num [termsLower, termLower, a0Terms, logLower, logUpper, rootLower, rootUpper]

private theorem lower_a1_pos : (0 : ℚ) < termsLower a1Terms := by
  norm_num [termsLower, termLower, a1Terms, logLower, logUpper, rootLower, rootUpper]

private theorem lower_a2_pos : (0 : ℚ) < termsLower a2Terms := by
  norm_num [termsLower, termLower, a2Terms, logLower, logUpper, rootLower, rootUpper]

private theorem lower_a3_pos : (0 : ℚ) < termsLower c3Terms := by
  norm_num [termsLower, termLower, c3Terms, logLower, logUpper, rootLower, rootUpper]

private theorem rational_stability :
    termsUpper c3Terms * termsUpper a0Terms < termsLower a2Terms * termsLower a1Terms := by
  norm_num [termsLower, termsUpper, termLower, termUpper,
    a0Terms, a1Terms, a2Terms, c3Terms, logLower, logUpper, rootLower, rootUpper]

noncomputable def a0 : ℝ := evalTerms (Real.log 2) (Real.sqrt 2) a0Terms
noncomputable def a1 : ℝ := evalTerms (Real.log 2) (Real.sqrt 2) a1Terms
noncomputable def a2 : ℝ := evalTerms (Real.log 2) (Real.sqrt 2) a2Terms
noncomputable def a3 : ℝ := evalTerms (Real.log 2) (Real.sqrt 2) c3Terms

theorem actual_coefficient_signs :
    0 < a0 ∧ 0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ a3 * a0 < a2 * a1 := by
  have h0 := terms_bounds a0Terms log_two_bounds sqrt_two_bounds
  have h1 := terms_bounds a1Terms log_two_bounds sqrt_two_bounds
  have h2 := terms_bounds a2Terms log_two_bounds sqrt_two_bounds
  have h3 := terms_bounds c3Terms log_two_bounds sqrt_two_bounds
  have l0 : (0 : ℝ) < termsLower a0Terms := by exact_mod_cast lower_a0_pos
  have l1 : (0 : ℝ) < termsLower a1Terms := by exact_mod_cast lower_a1_pos
  have l2 : (0 : ℝ) < termsLower a2Terms := by exact_mod_cast lower_a2_pos
  have l3 : (0 : ℝ) < termsLower c3Terms := by exact_mod_cast lower_a3_pos
  have p0 : 0 < a0 := lt_of_lt_of_le l0 h0.1
  have p1 : 0 < a1 := lt_of_lt_of_le l1 h1.1
  have p2 : 0 < a2 := lt_of_lt_of_le l2 h2.1
  have p3 : 0 < a3 := lt_of_lt_of_le l3 h3.1
  refine ⟨p0, p1, p2, p3, ?_⟩
  calc
    a3 * a0 ≤ (termsUpper c3Terms : ℝ) * (termsUpper a0Terms : ℝ) :=
      mul_le_mul h3.2 h0.2 p0.le (p3.le.trans h3.2)
    _ < (termsLower a2Terms : ℝ) * (termsLower a1Terms : ℝ) := by
      exact_mod_cast rational_stability
    _ ≤ a2 * a1 := mul_le_mul h2.1 h1.1 l1.le p2.le

theorem evalTerms_ofReal (L r : ℝ) (ms : List Monomial) :
    evalTerms (L : ℂ) (r : ℂ) ms = ((evalTerms L r ms : ℝ) : ℂ) := by
  induction ms with
  | nil => simp [evalTerms]
  | cons m ms ih => simp [evalTerms, ih]

noncomputable def actualQhat (z : ℂ) : ℂ := qhat (Real.log 2 : ℂ) (Real.sqrt 2 : ℂ) z

theorem actual_qhat_shift (s : ℂ) :
    actualQhat (s - 1 / 2) =
      (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) := by
  rw [actualQhat, qhat_shift]
  simp only [shifted, evalTerms_ofReal, a0, a1, a2, a3]

/-- Specific cubic root exclusion, with actual log(2)/sqrt(2) coefficients and
no coefficient-sign or arithmetic-certificate hypothesis. -/
theorem actual_qhat_ne_zero_of_re_ge {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) :
    actualQhat z ≠ 0 := by
  rcases actual_coefficient_signs with ⟨h0, h1, h2, h3, hgap⟩
  have hs : 0 ≤ (z + 1 / 2).re := by
    norm_num [Complex.add_re, Complex.div_re]
    linarith
  have hne := cubic_ne_zero_of_re_nonneg h0 h1 h2 h3 hgap hs
  have hid := actual_qhat_shift (z + 1 / 2)
  have hzid : z + 1 / 2 - 1 / 2 = z := by ring
  rw [hzid] at hid
  rw [hid]
  exact hne

theorem actual_qhat_root_re_lt {z : ℂ} (hz : actualQhat z = 0) :
    z.re < -(1 / 2 : ℝ) := by
  apply lt_of_not_ge
  intro hge
  exact actual_qhat_ne_zero_of_re_ge hge hz

theorem log_four_eq_two_log_two : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem actual_variances_pos :
    0 < widthVariance (2 : ℝ) (Real.log 2) ∧
      0 < widthVariance (4 : ℝ) (Real.log 4) := by
  have hL := log_two_bounds
  have hL0 : 0 ≤ Real.log 2 := le_trans (by norm_num [logLower]) hL.1
  have hLu : Real.log 2 ≤ (7 / 10 : ℝ) := by
    have := hL.2
    norm_num [logUpper] at this
    linarith
  have hsq := pow_le_pow_left₀ hL0 hLu 2
  rw [variance_two, log_four_eq_two_log_two, variance_four]
  constructor <;> nlinarith

/-- The actual two-width elimination polynomial, normalized using log(4)=2log(2)
and sqrt(4)=2, rather than treating those constants as unrelated variables. -/
noncomputable def actualResultant (z : ℂ) : ℂ :=
  resultant (Real.log 2 : ℂ) (Real.sqrt 2 : ℂ) z

theorem actual_resultant_factorization (z : ℂ) :
    actualResultant z = z ^ 3 * (z + 1 / 2) * (z + 1) ^ 2 * actualQhat z := by
  apply resultant_factorization
  have hr : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  exact_mod_cast hr

/-- Common algebraic modes imply the normalized resultant vanishes. The two
hypotheses still require the separate analytic multiplier dictionary. -/
theorem actual_resultant_zero_of_common {z t : ℂ}
    (h2 : widthAhat 2 (Real.log 2 : ℂ) (Real.sqrt 2 : ℂ) z * t +
      widthBhat 2 (Real.log 2 : ℂ) (Real.sqrt 2 : ℂ) z = 0)
    (h4 : widthAhat 4 (Real.log 4 : ℂ) (Real.sqrt 4 : ℂ) z * t ^ 2 +
      widthBhat 4 (Real.log 4 : ℂ) (Real.sqrt 4 : ℂ) z = 0) :
    actualResultant z = 0 := by
  apply resultant_zero_of_common h2
  simpa only [log_four_eq_two_log_two, sqrt_four_eq_two,
    Complex.ofReal_mul, Complex.ofReal_ofNat] using h4

/-- All forced elimination factors remain visible. Root exclusion alone does
not remove z=0,-1/2,-1 from the algebraic resultant. -/
theorem actual_resultant_zero_iff {z : ℂ} :
    actualResultant z = 0 ↔
      z = 0 ∨ z = -(1 / 2 : ℂ) ∨ z = -1 ∨ actualQhat z = 0 := by
  rw [actual_resultant_factorization]
  simp only [mul_eq_zero, pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0),
    pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), add_eq_zero_iff_eq_neg, or_assoc]

/-- In the open half-plane Re z>-1/2, the only remaining algebraic common mode
is zero. No integral-multiplier or zeta statement is asserted here. -/
theorem actual_common_mode_eq_zero {z t : ℂ} (hz : -(1 / 2 : ℝ) < z.re)
    (h2 : widthAhat 2 (Real.log 2 : ℂ) (Real.sqrt 2 : ℂ) z * t +
      widthBhat 2 (Real.log 2 : ℂ) (Real.sqrt 2 : ℂ) z = 0)
    (h4 : widthAhat 4 (Real.log 4 : ℂ) (Real.sqrt 4 : ℂ) z * t ^ 2 +
      widthBhat 4 (Real.log 4 : ℂ) (Real.sqrt 4 : ℂ) z = 0) : z = 0 := by
  rcases actual_resultant_zero_iff.mp (actual_resultant_zero_of_common h2 h4) with
    hzero | hhalf | hone | hq
  · exact hzero
  · subst z
    norm_num at hz
  · subst z
    norm_num at hz
  · exact False.elim (actual_qhat_ne_zero_of_re_ge hz.le hq)

end MultiplierAlgebra

end DesertTargetAudit.V298
