import V319Frame

/-! V319 U1 audit: exact compiled statement types and named transitive dependency reports. -/
namespace DesertOctavian.V319.Audit
open DesertOctavian DesertOctavian.V319
open scoped BigOperators

/-- `E8Frame` is literally the D₈⁺ predicate of SCOPE.md:146. -/
example (D : VecZ) :
    E8Frame D ↔ ((∀ i, D i % 2 = D 0 % 2) ∧ (∑ i, D i) % 4 = 0) := Iff.rfl

/-- The frame condition is the original reconstruction divisibility of FrameImage.lean. -/
example (D : VecZ) :
    V171.FrameAdmissible D ↔ ∀ t : Fin 8, (4 : ℤ) ∣ ∑ i : Fin 8, D i * frameAxisCoeff i t := Iff.rfl

/-- The shell is the actual finite shell of OctavianLattice.lean. -/
example (n : ℕ) (k : VecZ) :
    k ∈ shell n ↔ IsOctavian k ∧ Generations.normZ k = 144 * (n : ℤ) := mem_shell n k

example : ∀ D : VecZ, V171.FrameAdmissible D ↔ E8Frame D := frameAdmissible_iff_E8Frame

example : ∀ n : ℕ,
    (shell n).card = Set.ncard {D : VecZ | E8Frame D ∧ ∑ i, D i ^ 2 = 8 * (n : ℤ)} :=
  shell_card_eq_frame_ncard

example : (shell 0).card = 1 := shell_card_zero

end DesertOctavian.V319.Audit

#print axioms DesertOctavian.V319.E8Frame
#print axioms DesertOctavian.V319.frameAdmissible_iff_E8Frame
#print axioms DesertOctavian.V319.shell_card_eq_frame_ncard
#print axioms DesertOctavian.V319.shell_card_zero
