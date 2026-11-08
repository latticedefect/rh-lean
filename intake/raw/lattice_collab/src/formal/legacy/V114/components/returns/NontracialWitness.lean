import Mathlib

/- Exact arithmetic witness only. The limiting state theorem is a separate paper proof.
   starZ below is copied byte-for-byte from the original source; starQ is its rational lift. -/
namespace DesertNontracialWitness

def starZ (u v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![(1) * u 0 * v 0 + (-2) * u 1 * v 1 + (-3) * u 2 * v 2 + (-6) * u 3 * v 3 + (-1) * u 4 * v 4 + (-2) * u 5 * v 5 + (-3) * u 6 * v 6 + (-6) * u 7 * v 7,
    (1) * u 0 * v 1 + (1) * u 1 * v 0 + (-3) * u 2 * v 3 + (3) * u 3 * v 2 + (-1) * u 4 * v 5 + (1) * u 5 * v 4 + (3) * u 6 * v 7 + (-3) * u 7 * v 6,
    (1) * u 0 * v 2 + (2) * u 1 * v 3 + (1) * u 2 * v 0 + (-2) * u 3 * v 1 + (1) * u 4 * v 6 + (2) * u 5 * v 7 + (-1) * u 6 * v 4 + (-2) * u 7 * v 5,
    (1) * u 0 * v 3 + (-1) * u 1 * v 2 + (1) * u 2 * v 1 + (1) * u 3 * v 0 + (1) * u 4 * v 7 + (-1) * u 5 * v 6 + (1) * u 6 * v 5 + (-1) * u 7 * v 4,
    (1) * u 0 * v 4 + (2) * u 1 * v 5 + (-3) * u 2 * v 6 + (-6) * u 3 * v 7 + (1) * u 4 * v 0 + (-2) * u 5 * v 1 + (3) * u 6 * v 2 + (6) * u 7 * v 3,
    (1) * u 0 * v 5 + (-1) * u 1 * v 4 + (-3) * u 2 * v 7 + (3) * u 3 * v 6 + (1) * u 4 * v 1 + (1) * u 5 * v 0 + (-3) * u 6 * v 3 + (3) * u 7 * v 2,
    (1) * u 0 * v 6 + (-2) * u 1 * v 7 + (1) * u 2 * v 4 + (-2) * u 3 * v 5 + (-1) * u 4 * v 2 + (2) * u 5 * v 3 + (1) * u 6 * v 0 + (2) * u 7 * v 1,
    (1) * u 0 * v 7 + (1) * u 1 * v 6 + (1) * u 2 * v 5 + (1) * u 3 * v 4 + (-1) * u 4 * v 3 + (-1) * u 5 * v 2 + (-1) * u 6 * v 1 + (1) * u 7 * v 0]

def starQ (u v : Fin 8 → ℚ) : Fin 8 → ℚ :=
  ![(1) * u 0 * v 0 + (-2) * u 1 * v 1 + (-3) * u 2 * v 2 + (-6) * u 3 * v 3 + (-1) * u 4 * v 4 + (-2) * u 5 * v 5 + (-3) * u 6 * v 6 + (-6) * u 7 * v 7,
    (1) * u 0 * v 1 + (1) * u 1 * v 0 + (-3) * u 2 * v 3 + (3) * u 3 * v 2 + (-1) * u 4 * v 5 + (1) * u 5 * v 4 + (3) * u 6 * v 7 + (-3) * u 7 * v 6,
    (1) * u 0 * v 2 + (2) * u 1 * v 3 + (1) * u 2 * v 0 + (-2) * u 3 * v 1 + (1) * u 4 * v 6 + (2) * u 5 * v 7 + (-1) * u 6 * v 4 + (-2) * u 7 * v 5,
    (1) * u 0 * v 3 + (-1) * u 1 * v 2 + (1) * u 2 * v 1 + (1) * u 3 * v 0 + (1) * u 4 * v 7 + (-1) * u 5 * v 6 + (1) * u 6 * v 5 + (-1) * u 7 * v 4,
    (1) * u 0 * v 4 + (2) * u 1 * v 5 + (-3) * u 2 * v 6 + (-6) * u 3 * v 7 + (1) * u 4 * v 0 + (-2) * u 5 * v 1 + (3) * u 6 * v 2 + (6) * u 7 * v 3,
    (1) * u 0 * v 5 + (-1) * u 1 * v 4 + (-3) * u 2 * v 7 + (3) * u 3 * v 6 + (1) * u 4 * v 1 + (1) * u 5 * v 0 + (-3) * u 6 * v 3 + (3) * u 7 * v 2,
    (1) * u 0 * v 6 + (-2) * u 1 * v 7 + (1) * u 2 * v 4 + (-2) * u 3 * v 5 + (-1) * u 4 * v 2 + (2) * u 5 * v 3 + (1) * u 6 * v 0 + (2) * u 7 * v 1,
    (1) * u 0 * v 7 + (1) * u 1 * v 6 + (1) * u 2 * v 5 + (1) * u 3 * v 4 + (-1) * u 4 * v 3 + (-1) * u 5 * v 2 + (-1) * u 6 * v 1 + (1) * u 7 * v 0]


def octNorm (y : Fin 8 → ℚ) : ℚ :=
  y 0^2+2*y 1^2+3*y 2^2+6*y 3^2+y 4^2+2*y 5^2+3*y 6^2+6*y 7^2

def cm2 (y : Fin 8 → ℚ) : ℚ :=
  2*y 0*y 1+6*y 2*y 3+2*y 4*y 5+6*y 6*y 7

def cm3 (y : Fin 8 → ℚ) : ℚ :=
  2*y 0*y 2+4*y 1*y 3+2*y 4*y 6+4*y 5*y 7

def cm6 (y : Fin 8 → ℚ) : ℚ :=
  2*y 0*y 3+2*y 1*y 2+2*y 4*y 7+2*y 5*y 6

def fieldNorm (y : Fin 8 → ℚ) : ℚ :=
  (octNorm y^2+2*cm2 y^2-3*cm3 y^2-6*cm6 y^2)^2
    -8*(octNorm y*cm2 y-3*cm3 y*cm6 y)^2

def unitI : Fin 8 → ℚ := ![0,0,0,0,1,0,0,0]
def liftTwo : Fin 8 → ℚ := ![1,0,0,0,1,0,0,0]
def liftX : Fin 8 → ℚ := ![0,1,0,0,1,0,0,0]
def liftXbar : Fin 8 → ℚ := ![0,-1,0,0,-1,0,0,0]
def scaledV : Fin 8 → ℚ := ![0,2,0,0,-1,0,0,0]
def witnessY : Fin 8 → ℚ := ![1,1,1,0,0,0,0,0]
def witnessW : Fin 8 → ℚ := ![-4,2,0,-2,-1,-1,1,0]

theorem i_octNorm (y : Fin 8 → ℚ) : octNorm (starQ unitI y)=octNorm y := by
  simp only [octNorm, starQ, unitI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem i_cm2 (y : Fin 8 → ℚ) : cm2 (starQ unitI y)=cm2 y := by
  simp only [cm2, starQ, unitI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem i_cm3 (y : Fin 8 → ℚ) : cm3 (starQ unitI y)= -cm3 y := by
  simp only [cm3, starQ, unitI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem i_cm6 (y : Fin 8 → ℚ) : cm6 (starQ unitI y)= -cm6 y := by
  simp only [cm6, starQ, unitI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The chosen subgroup element preserves the complete field-norm polynomial. -/
theorem i_preserves_fieldNorm (y : Fin 8 → ℚ) :
    fieldNorm (starQ unitI y)=fieldNorm y := by
  unfold fieldNorm
  rw [i_octNorm, i_cm2, i_cm3, i_cm6]
  ring

/-- Unnormalized conjugation identity; division by3 gives R L_i R^{-1}. -/
theorem conjugation_scaled (y : Fin 8 → ℚ) :
    starQ liftX (starQ unitI (starQ liftXbar y)) = starQ scaledV y := by
  funext k
  fin_cases k <;>
    simp only [starQ, liftX, liftXbar, unitI, scaledV,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem scaled_conjugate_octNorm (y : Fin 8 → ℚ) :
    octNorm (starQ scaledV y)=9*octNorm y := by
  simp only [octNorm, starQ, scaledV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem inverse_scaled (y : Fin 8 → ℚ) :
    starQ liftXbar (starQ liftX y) = fun k => 3*y k := by
  funext k
  fin_cases k <;>
    simp only [starQ, liftX, liftXbar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem prime_two_square (y : Fin 8 → ℚ) :
    starQ liftTwo (starQ liftTwo y) = fun k => 2 * (starQ unitI y) k := by
  funext k
  fin_cases k <;>
    simp only [starQ, liftTwo, unitI, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem prime_two_norm : octNorm liftTwo=2 := by
  simp only [octNorm, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem lift_norm : octNorm liftX=3 := by
  simp only [octNorm, liftX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem scaled_witness_image : starQ scaledV witnessY=witnessW := by
  funext k
  fin_cases k <;>
    simp only [starQ, scaledV, witnessY, witnessW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> norm_num

theorem witness_norm : fieldNorm witnessY=64 := by
  simp only [fieldNorm, octNorm, cm2, cm3, cm6, witnessY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem witness_image_norm : fieldNorm witnessW=1345600 := by
  simp only [fieldNorm, octNorm, cm2, cm3, cm6, witnessW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem normalized_witness_image_norm :
    fieldNorm (fun k => witnessW k/3)=1345600/6561 := by
  simp only [fieldNorm, octNorm, cm2, cm3, cm6, witnessW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- An unconditional rational-polynomial counterexample to conjugation invariance. -/
theorem conjugated_map_not_fieldNorm_preserving :
    fieldNorm (fun k => (starQ scaledV witnessY) k/3) ≠ fieldNorm witnessY := by
  rw [scaled_witness_image, normalized_witness_image_norm, witness_norm]
  norm_num

end DesertNontracialWitness

#print axioms DesertNontracialWitness.i_octNorm
#print axioms DesertNontracialWitness.i_cm2
#print axioms DesertNontracialWitness.i_cm3
#print axioms DesertNontracialWitness.i_cm6
#print axioms DesertNontracialWitness.i_preserves_fieldNorm
#print axioms DesertNontracialWitness.conjugation_scaled
#print axioms DesertNontracialWitness.scaled_conjugate_octNorm
#print axioms DesertNontracialWitness.inverse_scaled
#print axioms DesertNontracialWitness.prime_two_square
#print axioms DesertNontracialWitness.prime_two_norm
#print axioms DesertNontracialWitness.lift_norm
#print axioms DesertNontracialWitness.scaled_witness_image
#print axioms DesertNontracialWitness.witness_norm
#print axioms DesertNontracialWitness.witness_image_norm
#print axioms DesertNontracialWitness.normalized_witness_image_norm
#print axioms DesertNontracialWitness.conjugated_map_not_fieldNorm_preserving
