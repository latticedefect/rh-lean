import Mathlib

/- Algebra of the integer coupling kernel at angular degree 32.
The identification with octavian shell operators uses the paper proof in
clock-transport/ANGULAR.md; it is not assumed to be formalized here. -/
namespace DesertAngularKernel

def coupling (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

theorem alternating (u v : ℤ × ℤ) : coupling u v = -coupling v u := by
  simp only [coupling]
  ring

theorem plucker (u v w z : ℤ × ℤ) :
    coupling u v * coupling w z - coupling u w * coupling v z +
      coupling u z * coupling v w = 0 := by
  simp only [coupling]
  ring

theorem anchors_two_three (u v : ℤ × ℤ) :
    coupling u v = coupling (1, 0) u * coupling (672, 1) v -
      coupling (1, 0) v * coupling (672, 1) u := by
  simp only [coupling]
  ring

theorem prime_table :
    coupling (1, 0) (672, 1) = 1 ∧
    coupling (1, 0) (9111680, 2484) = 2484 ∧
    coupling (672, 1) (9111680, 2484) = -7442432 ∧
    coupling (9111680, 2484) (1295217216, 852426) = 4549713371136 := by
  norm_num [coupling]

end DesertAngularKernel

#print axioms DesertAngularKernel.alternating
#print axioms DesertAngularKernel.plucker
#print axioms DesertAngularKernel.anchors_two_three
#print axioms DesertAngularKernel.prime_table
