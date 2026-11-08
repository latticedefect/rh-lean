import BoundaryCoordinates

namespace DesertOctavian.V141
open V135 V139

/-- Four rational coordinates with a nonzero first coordinate have an integer
primitive direction and a nonzero rational content.  Neither the content nor
the integer labels are required to be positive. -/
theorem rational_primitive_four (a b c e : ℚ) (ha : a ≠ 0) :
    ∃ g : ℚ, g ≠ 0 ∧ ∃ A B C E p q r v : ℤ,
      a = g*A ∧ b = g*B ∧ c = g*C ∧ e = g*E ∧
      p*A+q*B+r*C+v*E = 1 := by
  obtain ⟨A₀,B₀,hAB,s,hs,ha',hb⟩ := rational_primitive_pair a b (Or.inl ha)
  obtain ⟨P,C₀,hPC,t,ht,hs',hc⟩ := rational_primitive_pair s c (Or.inl hs)
  obtain ⟨Q,E,hQE,g,hg,ht',he⟩ := rational_primitive_pair t e (Or.inl ht)
  obtain ⟨α,β,hαβ⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hAB
  obtain ⟨γ,δ,hγδ⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hPC
  obtain ⟨ε,ζ,hεζ⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hQE
  refine ⟨g,hg,Q*P*A₀,Q*P*B₀,Q*C₀,E,ε*γ*α,ε*γ*β,ε*δ,ζ,?_,?_,?_,he,?_⟩
  · rw [ha',hs',ht']
    push_cast
    ring
  · rw [hb,hs',ht']
    push_cast
    ring
  · rw [hc,ht']
    push_cast
    ring
  · calc
      ε*γ*α*(Q*P*A₀)+ε*γ*β*(Q*P*B₀)+ε*δ*(Q*C₀)+ζ*E =
          ε*Q*(γ*P*(α*A₀+β*B₀)+δ*C₀)+ζ*E := by ring
      _ = 1 := by rw [hαβ,mul_one,hγδ,mul_one,hεζ]

/-- A displayed integer Bézout certificate makes simultaneous integrality of
four integer-coordinate scalar multiples equivalent to integrality of the
scalar itself, for every real scalar. -/
theorem bezout_four_integrality_iff (A B C E p q r v : ℤ)
    (hbez : p*A+q*B+r*C+v*E = 1) (z : ℝ) :
    (IsInteger (z*A) ∧ IsInteger (z*B) ∧
      IsInteger (z*C) ∧ IsInteger (z*E)) ↔ IsInteger z := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨e,he⟩⟩
    have hbezR : (p:ℝ)*A+q*B+r*C+v*E = 1 := by exact_mod_cast hbez
    refine ⟨p*a+q*b+r*c+v*e,?_⟩
    push_cast
    rw [ha,hb,hc,he]
    calc
      (p:ℝ)*(z*A)+q*(z*B)+r*(z*C)+v*(z*E) =
          z*((p:ℝ)*A+q*B+r*C+v*E) := by ring
      _ = z := by rw [hbezR,mul_one]
  · intro hz
    exact ⟨integer_mul _ _ hz ⟨A,rfl⟩,integer_mul _ _ hz ⟨B,rfl⟩,
      integer_mul _ _ hz ⟨C,rfl⟩,integer_mul _ _ hz ⟨E,rfl⟩⟩

/-- The rational-content normal form gives an exact integrality test for
arbitrary real parameters, with the original four coefficients retained. -/
theorem rational_four_integrality_iff (a b c e g : ℚ) (A B C E p q r v : ℤ)
    (ha : a = g*A) (hb : b = g*B) (hc : c = g*C) (he : e = g*E)
    (hbez : p*A+q*B+r*C+v*E = 1) (l : ℝ) :
    (IsInteger ((a:ℝ)*l) ∧ IsInteger ((b:ℝ)*l) ∧
      IsInteger ((c:ℝ)*l) ∧ IsInteger ((e:ℝ)*l)) ↔ IsInteger ((g:ℝ)*l) := by
  rw [ha,hb,hc,he]
  push_cast
  simpa only [mul_right_comm (g:ℝ) l] using
    bezout_four_integrality_iff A B C E p q r v hbez ((g:ℝ)*l)

/-- Primitive rational normalization and its all-real integrality consequence
are derived together; primitive labels are not an input assumption. -/
theorem rational_four_normalization (a b c e : ℚ) (ha : a ≠ 0) :
    ∃ g : ℚ, g ≠ 0 ∧ ∃ A B C E p q r v : ℤ,
      a = g*A ∧ b = g*B ∧ c = g*C ∧ e = g*E ∧
      p*A+q*B+r*C+v*E = 1 ∧
      ∀ l : ℝ, (IsInteger ((a:ℝ)*l) ∧ IsInteger ((b:ℝ)*l) ∧
        IsInteger ((c:ℝ)*l) ∧ IsInteger ((e:ℝ)*l)) ↔ IsInteger ((g:ℝ)*l) := by
  obtain ⟨g,hg,A,B,C,E,p,q,r,v,ha',hb,hc,he,hbez⟩ := rational_primitive_four a b c e ha
  exact ⟨g,hg,A,B,C,E,p,q,r,v,ha',hb,hc,he,hbez,
    rational_four_integrality_iff a b c e g A B C E p q r v ha' hb hc he hbez⟩

end DesertOctavian.V141
