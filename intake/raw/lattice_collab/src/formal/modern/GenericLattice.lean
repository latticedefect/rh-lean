import FullConjugateReturn

namespace DesertOctavian.V141
open V135 V137 V138

private theorem gi_add {x y : ℝ} (hx : IsInteger x) (hy : IsInteger y) :
    IsInteger (x+y) := by
  rcases hx with ⟨m,hm⟩
  rcases hy with ⟨n,hn⟩
  exact ⟨m+n,by push_cast; rw [hm,hn]⟩

private theorem gi_sub {x y : ℝ} (hx : IsInteger x) (hy : IsInteger y) :
    IsInteger (x-y) := by
  simpa only [sub_eq_add_neg] using gi_add hx ((integer_neg_iff y).mpr hy)

/-- The literal eight tests reduce to four separate-coordinate integer tests
and the two original mixed tests. No balance or unit assumption is used. -/
theorem generic_pair_integer_tests (s u t w x y l k : ℝ) :
    (InOriginalLattice (fullIn s u t w x y l k) ∧
      InOriginalLattice (fullOut s u t w x y l k)) ↔
    (IsInteger (2*s*l) ∧ IsInteger (t*l) ∧ IsInteger (3*(u^2+w^2)*y*l) ∧
      IsInteger (2*(u^2+w^2)*(2*x+y)*l)) ∧
    (IsInteger (2*s*k) ∧ IsInteger (t*k) ∧ IsInteger (3*(u^2+w^2)*y*k) ∧
      IsInteger (2*(u^2+w^2)*(2*x+y)*k)) ∧
    IsInteger (s*l+(u^2+w^2)*(2*x+y)*k) ∧
    IsInteger (s*k+(u^2+w^2)*(2*x+y)*l) := by
  rw [full_pair_lattice_iff]
  have h1 : 2*(-l*s) = -(2*s*l) := by ring
  have h2 : 2*(-k*s) = -(2*s*k) := by ring
  have h3 : 3*(-k*(u^2+w^2)*y) = -(3*(u^2+w^2)*y*k) := by ring
  have h4 : 3*(-l*(u^2+w^2)*y) = -(3*(u^2+w^2)*y*l) := by ring
  have h5 : 2*k*(u^2+w^2)*x-(-l*s)-(-k*(u^2+w^2)*y) =
      s*l+(u^2+w^2)*(2*x+y)*k := by ring
  have h6 : 2*l*(u^2+w^2)*x-(-k*s)-(-l*(u^2+w^2)*y) =
      s*k+(u^2+w^2)*(2*x+y)*l := by ring
  rw [h1,h2,h3,h4,h5,h6]
  simp only [integer_neg_iff,neg_mul]
  constructor
  · rintro ⟨⟨hl1,hl2,hk3,hm1⟩,hk1,hk2,hl3,hm2⟩
    have hl4 := gi_sub (integer_mul 2 _ ⟨2,rfl⟩ hm2) hk1
    have hk4 := gi_sub (integer_mul 2 _ ⟨2,rfl⟩ hm1) hl1
    refine ⟨⟨hl1,?_,hl3,?_⟩,⟨hk1,?_,hk3,?_⟩,hm1,hm2⟩
    · simpa only [mul_comm] using hl2
    · convert hl4 using 1; ring
    · simpa only [integer_neg_iff,mul_comm] using hk2
    · convert hk4 using 1; ring
  · rintro ⟨⟨hl1,hl2,hl3,_⟩,⟨hk1,hk2,hk3,_⟩,hm1,hm2⟩
    refine ⟨⟨hl1,?_,hk3,hm1⟩,hk1,?_,hl3,hm2⟩
    · simpa only [mul_comm] using hl2
    · simpa only [integer_neg_iff,mul_comm] using hk2

/-- Once the actual unit arithmetic makes the mixed coefficients integral,
the complete paired original lattice is a square grid in the exact represented
parameters. The content equivalence is supplied by rational normalization. -/
theorem generic_square_lattice_iff (s u t w x y g l k : ℝ) (hg : g ≠ 0)
    (hc : ∀ z : ℝ,
      (IsInteger (2*s*z) ∧ IsInteger (t*z) ∧ IsInteger (3*(u^2+w^2)*y*z) ∧
        IsInteger (2*(u^2+w^2)*(2*x+y)*z)) ↔ IsInteger (g*z))
    (hS : IsInteger (s/g)) (hD : IsInteger ((u^2+w^2)*(2*x+y)/g)) :
    (InOriginalLattice (fullIn s u t w x y l k) ∧
      InOriginalLattice (fullOut s u t w x y l k)) ↔
      IsInteger (g*l) ∧ IsInteger (g*k) := by
  rw [generic_pair_integer_tests,hc l,hc k]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨hl,hk⟩
    refine ⟨hl,hk,?_,?_⟩
    · have hh := gi_add (integer_mul _ _ hS hl) (integer_mul _ _ hD hk)
      convert hh using 1; field_simp
    · have hh := gi_add (integer_mul _ _ hS hk) (integer_mul _ _ hD hl)
      convert hh using 1; field_simp

/-- All real parameters returning to the original lattice are integer labels
on the exact reciprocal-content mesh. Both signs remain unrestricted. -/
theorem generic_square_mesh_iff (s u t w x y g l k : ℝ) (hg : g ≠ 0)
    (hc : ∀ z : ℝ,
      (IsInteger (2*s*z) ∧ IsInteger (t*z) ∧ IsInteger (3*(u^2+w^2)*y*z) ∧
        IsInteger (2*(u^2+w^2)*(2*x+y)*z)) ↔ IsInteger (g*z))
    (hS : IsInteger (s/g)) (hD : IsInteger ((u^2+w^2)*(2*x+y)/g)) :
    (InOriginalLattice (fullIn s u t w x y l k) ∧
      InOriginalLattice (fullOut s u t w x y l k)) ↔
      ∃ m n : ℤ, l=(m:ℝ)/g ∧ k=(n:ℝ)/g := by
  rw [generic_square_lattice_iff s u t w x y g l k hg hc hS hD]
  constructor
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
    refine ⟨m,n,?_,?_⟩ <;> apply (eq_div_iff hg).mpr <;> nlinarith
  · rintro ⟨m,n,rfl,rfl⟩
    constructor
    · exact ⟨m,by field_simp⟩
    · exact ⟨n,by field_simp⟩

end DesertOctavian.V141
