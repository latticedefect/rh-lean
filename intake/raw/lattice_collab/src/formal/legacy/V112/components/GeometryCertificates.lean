import Mathlib

/- Scoped algebra for V112. Spherical differential formulas, the spectral
limit, distributional integration and triality are separate paper proofs.
No analytic conclusion is encoded as a new axiom here. -/
namespace DesertTransport

theorem phase_coordinate_flow (a b c d : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (-1 / (8*a)) * (4*a-4*a^2) + (-1 / (8*b)) * (-4*a*b) +
      (-1 / (8*c)) * (-4*a*c) + (-1 / (8*d)) * (-4*a*d) =
      2*a-1/2 := by
  field_simp
  ring

theorem phase_coordinate_laplacian (u : ℝ) (hu : u ≠ 0) :
    (-1 / (8*u)) * (4-16*u) + (1 / (8*u^2)) * (4*u-4*u^2) = 3/2 := by
  field_simp
  ring

theorem gradient_coordinate (u : ℝ) (hu : u ≠ 0) :
    (2*u-1/2)^2 / (4*u) = u-1/2+1/(16*u) := by
  field_simp
  ring

theorem gradient_squared (a b c d : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a+b+c+d=1) :
    (2*a-1/2)^2/(4*a) + (2*b-1/2)^2/(4*b) +
      (2*c-1/2)^2/(4*c) + (2*d-1/2)^2/(4*d) =
      (1/a+1/b+1/c+1/d)/16-1 := by
  rw [gradient_coordinate a ha, gradient_coordinate b hb,
    gradient_coordinate c hc, gradient_coordinate d hd]
  calc
    _ = (a+b+c+d)-2+(1/a+1/b+1/c+1/d)/16 := by ring
    _ = _ := by rw [hs]; ring

theorem affine_flow_composition (r s u : ℝ) :
    1/4+r*((1/4+s*(u-1/4))-1/4) = 1/4+(r*s)*(u-1/4) := by ring

theorem cubic_flow (r b c d : ℝ) :
    36*(r*b)*(r*c)*(r*d) = r^3*(36*b*c*d) := by ring

theorem quarter_loss_flow (r coefficient D : ℝ) :
    D*(r*coefficient)^2 = r^2*(D*coefficient^2) := by ring

theorem normalized_charge_balance : (6 : ℚ)-(3/2)*4=0 := by norm_num

theorem twisted_product {R : Type*} [Ring R] (u v A B : R)
    (ha : u*A=A*v) (hb : v*B=B*u) : u*(A*B)=(A*B)*u := by
  calc
    u*(A*B) = (u*A)*B := (mul_assoc _ _ _).symm
    _ = (A*v)*B := by rw [ha]
    _ = A*(v*B) := mul_assoc _ _ _
    _ = A*(B*u) := by rw [hb]
    _ = (A*B)*u := (mul_assoc _ _ _).symm

theorem twisted_commutator {R : Type*} [Ring R] (u v A B : R)
    (ha : u*A=A*v) (hb : v*B=B*u)
    (hc : u*B=B*v) (hd : v*A=A*u) :
    u*(A*B-B*A)=(A*B-B*A)*u := by
  rw [mul_sub, sub_mul, twisted_product u v A B ha hb,
    twisted_product u v B A hc hd]

theorem projective_frame_constant :
    (430080 : ℚ)*165/(2*144^4)=1925/23328 := by norm_num

theorem band_frame_constant :
    (32145263139574200 : ℚ)/389550372643763029 < 1/10 := by norm_num

theorem reader_lower_constant : (1 : ℚ)/(2*(1+1/10))=5/11 := by norm_num

theorem reader_upper_constant : (1 : ℚ)/(2*(1-1/10))=5/9 := by norm_num

end DesertTransport

#print axioms DesertTransport.phase_coordinate_flow
#print axioms DesertTransport.phase_coordinate_laplacian
#print axioms DesertTransport.gradient_coordinate
#print axioms DesertTransport.gradient_squared
#print axioms DesertTransport.affine_flow_composition
#print axioms DesertTransport.cubic_flow
#print axioms DesertTransport.quarter_loss_flow
#print axioms DesertTransport.normalized_charge_balance
#print axioms DesertTransport.twisted_product
#print axioms DesertTransport.twisted_commutator
#print axioms DesertTransport.projective_frame_constant
#print axioms DesertTransport.band_frame_constant
#print axioms DesertTransport.reader_lower_constant
#print axioms DesertTransport.reader_upper_constant
