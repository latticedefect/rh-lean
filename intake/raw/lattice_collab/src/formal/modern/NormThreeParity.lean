import IntegerFrame
import ProfileCongruence
import NormThreeResidue

/-! The standalone residue restriction closes the outer norm-three parity
condition on actual all-input profiles. It does not prove the mixed trace
identity or the reverse-order transported restrictions. -/
namespace DesertOctavian
open scoped BigOperators
attribute [local irreducible] shell

private def frameThree (c : Vec3) : Vec3 :=
  ![-c 1 + 8 * c 3 + 2 * c 5,
    -2 * c 0 + c 1 - 10 * c 3 - 4 * c 6,
    -c 1 + 2 * c 2 - 2 * c 3 - 2 * c 4 + 2 * c 5 - 4 * c 7,
    -c 1 + 4 * c 2 - 2 * c 3 + 2 * c 4 + 2 * c 5 - 4 * c 7,
    c 1 - 2 * c 2 + 2 * c 3 - 2 * c 5 + 4 * c 7,
    c 1,
    -c 1 + 4 * c 2 - 6 * c 3 - 2 * c 6,
    2 * c 0 + c 1 - 4 * c 2 + 6 * c 3 + 2 * c 6]

private theorem integerFrame_cast_three (c : VecZ) (i : Fin 8) :
    (integerFrame c i : ZMod 3) = frameThree (fun j => (c j : ZMod 3)) i := by
  fin_cases i <;> norm_num [integerFrame, frameThree]

private theorem seven_frameThree_count (c : Vec3) (h : sevenResidues c) :
    5 ≤ (Finset.univ.filter (fun i => frameThree c i = 0)).card := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every integer vector in one of the proved seven residues has five actual
frame coordinates divisible by three. -/
theorem seven_residues_frame_count (c : VecZ)
    (h : sevenResidues (fun i => (c i : ZMod 3))) :
    5 ≤ (Finset.univ.filter (fun i => 3 ∣ integerFrame c i)).card := by
  have he : (Finset.univ.filter (fun i => 3 ∣ integerFrame c i)) =
      Finset.univ.filter (fun i => frameThree (fun j => (c j : ZMod 3)) i = 0) := by
    apply Finset.filter_congr
    intro i _
    rw [← integerFrame_cast_three]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (integerFrame c i) 3).symm
  rw [he]
  exact seven_frameThree_count _ h

/-- The original standalone congruences force the original coefficient c1 even
at norm three. There is no remaining residue or frame premise. -/
theorem norm_three_even_of_basis_congruences (c : VecZ)
    (hc : latticeN c = 3)
    (h : ∀ j : Fin 8,
      3 ∣ latticeQ (latticeProduct c (coefficientBasis j)) ∧
      3 ∣ latticeC (latticeProduct c (coefficientBasis j)) ∧
      3 ∣ latticeE (latticeProduct c (coefficientBasis j))) :
    2 ∣ c 1 := by
  apply norm_three_even_of_five_frame_dvd_three c hc
  apply seven_residues_frame_count
  apply standalone_normThree_residues c (by rw [hc]) h

/-- At norm three, actual single-profile integrality on the entire physical
lattice forces even coefficient c1. -/
theorem norm_three_all_integral_even (c : VecZ) (hc : latticeN c = 3)
    (h : ∀ k : VecZ, IsOctavian k → ∃ a : ℤ,
      9 * fieldNormPoly (leftRotate (physicalVec (latticeVec c))
        (physicalVec k)) = (a : ℝ)) :
    2 ∣ c 1 := by
  apply norm_three_even_of_basis_congruences c hc
  intro j
  exact (norm_three_all_lattice_integral_iff c hc).mp h (coefficientBasis j)

/-- The (2,3) ordered all-input premise now forces even c1 of its outer factor.
This is a completed parity restriction, not integer scalar part of c⋆d. -/
theorem mixed_two_three_integral_outer_even (c d : VecZ)
    (hc : latticeN c = 2) (hd : latticeN d = 3)
    (h : ∀ k : VecZ, IsOctavian k → ∃ a : ℤ,
      9 * orderedVectorProfile (physicalVec (latticeVec c))
        (physicalVec (latticeVec d)) (physicalVec k) = (a : ℝ)) :
    2 ∣ d 1 := by
  apply norm_three_even_of_basis_congruences d hd
  intro j
  exact mixed_integral_norm_three_outer c d hc hd h (coefficientBasis j)

/-- Every actual mixed source with norm-three outer factor and all-input
integrality admits original coefficients with even c1 for that factor. -/
theorem mixed_shell_two_three_outer_even {x z : VecZ}
    (hx : x ∈ shell 2) (hz : z ∈ shell 3)
    (h : ∀ k : VecZ, IsOctavian k → ∃ a : ℤ,
      9 * orderedVectorProfile (physicalVec x) (physicalVec z) (physicalVec k) =
        (a : ℝ)) :
    ∃ d : VecZ, latticeVec d = z ∧ 2 ∣ d 1 := by
  obtain ⟨c, rfl⟩ := ((mem_shell 2 x).mp hx).1
  obtain ⟨d, rfl⟩ := ((mem_shell 3 z).mp hz).1
  refine ⟨d, rfl, ?_⟩
  exact mixed_two_three_integral_outer_even c d
    ((latticeVec_mem_shell_iff c 2).mp hx)
    ((latticeVec_mem_shell_iff d 3).mp hz) h

/-- In the (2,3) order, compatibility with any positive coprime-six return
profile forces the stated actual coefficient parity of the outer factor. -/
theorem coprime_return_norm_three_outer_even {n : ℕ}
    (hn : 1 ≤ n) (hc : Nat.Coprime n 6) {x z a b : VecZ}
    (hx : x ∈ shell 2) (hz : z ∈ shell 3)
    (ha : a ∈ shell n) (hb : b ∈ shell n)
    (h : orderedSphereProfile (physicalVec x) (physicalVec z) =
      orderedSphereProfile (physicalVec a) (physicalVec b)) :
    ∃ d : VecZ, latticeVec d = z ∧ 2 ∣ d 1 := by
  apply mixed_shell_two_three_outer_even hx hz
  intro k hk
  exact ordered_profile_collision_integral (m := 2) (r := 3)
    (by decide) (by decide) hn (by simpa using hc) hx hz ha hb h hk

end DesertOctavian
