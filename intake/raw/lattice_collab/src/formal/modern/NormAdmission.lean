import NormObstruction

namespace DesertOctavian.V138

/-- An explicit rational conic point gives a representation by X²+2Y². -/
theorem conic_point_to_binary_norm (U x y : ℚ)
    (hc : 3*U*(2*x^2+y^2)=1) :
    U = (U*(y+2*x))^2+2*(U*(y-x))^2 := by
  calc
    U = U*(3*U*(2*x^2+y^2)) := by rw [hc]; ring
    _ = (U*(y+2*x))^2+2*(U*(y-x))^2 := by ring

/-- The inverse rational construction requires precisely U≠0. -/
theorem binary_norm_to_conic_point (U r z : ℚ) (hU : U ≠ 0)
    (hn : U = r^2+2*z^2) :
    3*U*(2*((r-z)/(3*U))^2+((r+2*z)/(3*U))^2)=1 := by
  field_simp
  nlinarith

/-- Rational admission for the full conjugate conic is exactly representation
    by X²+2Y². This does not assert that U is a rational square, nor that an
    admitted point or its represented factors belong to the original lattice. -/
theorem rational_conic_admission_iff (U : ℚ) (hU : U ≠ 0) :
    (∃ x y : ℚ, 3*U*(2*x^2+y^2)=1) ↔
      ∃ r z : ℚ, U = r^2+2*z^2 := by
  constructor
  · rintro ⟨x,y,hc⟩
    exact ⟨U*(y+2*x),U*(y-x),conic_point_to_binary_norm U x y hc⟩
  · rintro ⟨r,z,hn⟩
    exact ⟨(r-z)/(3*U),(r+2*z)/(3*U),binary_norm_to_conic_point U r z hU hn⟩

/-- The two constructions are inverse on conic coordinates. -/
theorem conic_binary_coordinate_roundtrip (U x y : ℚ) (hU : U ≠ 0) :
    ((U*(y+2*x)-U*(y-x))/(3*U) = x) ∧
      ((U*(y+2*x)+2*(U*(y-x)))/(3*U) = y) := by
  constructor <;> field_simp <;> ring

/-- The constructions also recover the binary-norm coordinates. -/
theorem binary_conic_coordinate_roundtrip (U r z : ℚ) (hU : U ≠ 0) :
    (U*((r+2*z)/(3*U)+2*((r-z)/(3*U))) = r) ∧
      (U*((r+2*z)/(3*U)-(r-z)/(3*U)) = z) := by
  constructor <;> field_simp <;> ring

/-- An admitted nonsquare separates conic admission from the w=0 norm-match
    criterion. This is a diagnostic application of the two universal laws. -/
theorem seventeen_admission_not_square :
    (3*(17 : ℚ)*(2*(1/51)^2+(7/51)^2)=1) ∧
      ((17 : ℚ)=3^2+2*2^2) ∧ ¬IsSquare (17 : ℚ) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  have h : ¬ IsSquare (17 : ℕ) := (by norm_num : Nat.Prime 17).not_isSquare
  exact fun hs => h (Rat.isSquare_natCast_iff.mp hs)

end DesertOctavian.V138
