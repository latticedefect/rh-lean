import Mathlib

/- Exact arithmetic witness only. The limiting state theorem is a separate paper proof.
   starZ below is copied byte-for-byte from the original source; starQ is its rational lift. -/
namespace DesertCollisionWitness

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

def liftOne : Fin 8 → ℚ := ![0,0,1/3,0,0,0,0,-1/3]
def liftTwo : Fin 8 → ℚ := ![0,0,2/3,0,0,0,0,1/3]

theorem collision_octNorm (y : Fin 8 → ℚ) : octNorm (starQ liftTwo y) = 2*octNorm (starQ liftOne y) := by
  simp only [octNorm, starQ, liftOne, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem collision_cm2 (y : Fin 8 → ℚ) : cm2 (starQ liftTwo y) = 2*cm2 (starQ liftOne y) := by
  simp only [cm2, starQ, liftOne, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem collision_cm3 (y : Fin 8 → ℚ) : cm3 (starQ liftTwo y) = -2*cm3 (starQ liftOne y) := by
  simp only [cm3, starQ, liftOne, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem collision_cm6 (y : Fin 8 → ℚ) : cm6 (starQ liftTwo y) = -2*cm6 (starQ liftOne y) := by
  simp only [cm6, starQ, liftOne, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Universal equality of the normalized field-norm clocks, before taking roots. -/
theorem cross_shell_collision (y : Fin 8 → ℚ) :
    fieldNorm (starQ liftTwo y) = 16*fieldNorm (starQ liftOne y) := by
  unfold fieldNorm
  rw [collision_octNorm, collision_cm2, collision_cm3, collision_cm6]
  ring

theorem liftOne_norm : octNorm liftOne=1 := by
  simp only [octNorm, liftOne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem liftTwo_norm : octNorm liftTwo=2 := by
  simp only [octNorm, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

def testInput : Fin 8 → ℚ := ![1,0,1,0,0,0,0,0]

theorem collision_is_not_identity :
    fieldNorm (starQ liftOne testInput) ≠ fieldNorm testInput := by
  simp only [fieldNorm, octNorm, cm2, cm3, cm6, starQ, liftOne, testInput,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end DesertCollisionWitness

#print axioms DesertCollisionWitness.collision_octNorm
#print axioms DesertCollisionWitness.collision_cm2
#print axioms DesertCollisionWitness.collision_cm3
#print axioms DesertCollisionWitness.collision_cm6
#print axioms DesertCollisionWitness.cross_shell_collision
#print axioms DesertCollisionWitness.liftOne_norm
#print axioms DesertCollisionWitness.liftTwo_norm
#print axioms DesertCollisionWitness.collision_is_not_identity
