import LatticeSlice
import Mathlib.Data.Rat.Lemmas

namespace DesertOctavian.V138

/-- The actual weighted octavian norm on the full balanced quaternion slice. -/
theorem balanced_norm (s u t w : ℚ) (hbal : s^2+t^2=2*(u^2+w^2)) :
    normSq (V134.quaternion s u t w) = 4*(u^2+w^2) := by
  rw [V134.normSq_quaternion, hbal]
  ring

/-- The rational norm calculation is the norm of the same real physical
    coordinates; the weighted norm and its normalization do not change. -/
theorem rational_quaternion_norm_cast (s u t w : ℚ) :
    ((normSq (V134.quaternion s u t w) : ℚ) : ℝ) =
      normSq (V134.quaternion (s : ℝ) (u : ℝ) (t : ℝ) (w : ℝ)) := by
  simp only [V134.normSq_quaternion]
  push_cast
  rfl

/-- Equality of rational norms with some balanced three-coordinate factor is
    exactly a square-class condition. This is only norm matching: it supplies
    no transformation of operators, represented pairs, or the original lattice. -/
theorem rational_balanced_norm_match_iff (s u t w : ℚ)
    (hbal : s^2+t^2=2*(u^2+w^2)) :
    (∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      normSq (V134.quaternion S U T 0) = normSq (V134.quaternion s u t w)) ↔
    IsSquare (u^2+w^2) := by
  constructor
  · rintro ⟨S,U,T,hb,hn⟩
    rw [V134.normSq_quaternion, balanced_norm s u t w hbal] at hn
    refine ⟨U, ?_⟩
    nlinarith
  · rintro ⟨z,hz⟩
    refine ⟨z,z,z,by ring,?_⟩
    rw [V134.normSq_quaternion, balanced_norm s u t w hbal, hz]
    ring

/-- A nonzero rational similarity ratio preserves the same obstruction. -/
theorem rational_balanced_similarity_match_iff (s u t w r : ℚ)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hr : r ≠ 0) :
    (∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      normSq (V134.quaternion S U T 0) = r^2*normSq (V134.quaternion s u t w)) ↔
    IsSquare (u^2+w^2) := by
  constructor
  · rintro ⟨S,U,T,hb,hn⟩
    rw [V134.normSq_quaternion, balanced_norm s u t w hbal] at hn
    have he : U^2 = r^2*(u^2+w^2) := by nlinarith
    refine ⟨U/r, ?_⟩
    field_simp
    nlinarith
  · rintro ⟨z,hz⟩
    refine ⟨r*z,r*z,r*z,by ring,?_⟩
    rw [V134.normSq_quaternion, balanced_norm s u t w hbal, hz]
    ring

/-- The matching criterion holds for the actual real physical norm as well. -/
theorem rational_balanced_physical_norm_match_iff (s u t w : ℚ)
    (hbal : s^2+t^2=2*(u^2+w^2)) :
    (∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      normSq (V134.quaternion (S : ℝ) (U : ℝ) (T : ℝ) 0) =
        normSq (V134.quaternion (s : ℝ) (u : ℝ) (t : ℝ) (w : ℝ))) ↔
    IsSquare (u^2+w^2) := by
  rw [← rational_balanced_norm_match_iff s u t w hbal]
  constructor
  · rintro ⟨S,U,T,hb,hn⟩
    refine ⟨S,U,T,hb,?_⟩
    have he : ((normSq (V134.quaternion S U T 0) : ℚ) : ℝ) =
        ((normSq (V134.quaternion s u t w) : ℚ) : ℝ) := by
      simpa only [rational_quaternion_norm_cast, Rat.cast_zero] using hn
    exact_mod_cast he
  · rintro ⟨S,U,T,hb,hn⟩
    refine ⟨S,U,T,hb,?_⟩
    have he := congrArg (fun q : ℚ => (q : ℝ)) hn
    simpa only [rational_quaternion_norm_cast, Rat.cast_zero] using he

theorem no_rational_balanced_norm_match (s u t w : ℚ)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hns : ¬IsSquare (u^2+w^2)) :
    ¬ ∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      normSq (V134.quaternion S U T 0) = normSq (V134.quaternion s u t w) :=
  fun h => hns ((rational_balanced_norm_match_iff s u t w hbal).mp h)

theorem no_rational_balanced_similarity_match (s u t w r : ℚ)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hr : r ≠ 0)
    (hns : ¬IsSquare (u^2+w^2)) :
    ¬ ∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      normSq (V134.quaternion S U T 0) = r^2*normSq (V134.quaternion s u t w) :=
  fun h => hns ((rational_balanced_similarity_match_iff s u t w r hbal hr).mp h)

/-- Any norm-preserving map, with no linearity assumption needed, cannot send
    a nonsquare balanced rational factor into the balanced w=0 slice. -/
theorem no_norm_preserving_balanced_reduction (s u t w : ℚ)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hns : ¬IsSquare (u^2+w^2))
    (F : (Fin 8 → ℚ) → (Fin 8 → ℚ))
    (hF : ∀ v, normSq (F v) = normSq v) :
    ¬ ∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      F (V134.quaternion s u t w) = V134.quaternion S U T 0 := by
  rintro ⟨S,U,T,hb,he⟩
  apply no_rational_balanced_norm_match s u t w hbal hns
  refine ⟨S,U,T,hb,?_⟩
  rw [← he, hF]

theorem five_not_rational_square : ¬ IsSquare (5 : ℚ) := by
  have h : ¬ IsSquare (5 : ℕ) := (by norm_num : Nat.Prime 5).not_isSquare
  exact fun hs => h (Rat.isSquare_natCast_iff.mp hs)

/-- The obstruction is realized by an actual original-lattice physical vector,
    using the preserved octB/12 lattice, not a replacement coordinate lattice. -/
theorem norm20_original_lattice :
    V135.InOriginalLattice (V134.quaternion (1 : ℝ) 1 3 2) := by
  rw [V135.quaternion_lattice_iff]
  exact ⟨⟨1,by norm_num⟩,⟨3,by norm_num⟩,⟨2,by norm_num⟩,⟨3,by norm_num⟩⟩

theorem norm20_balanced : (1 : ℚ)^2+3^2=2*(1^2+2^2) := by norm_num

theorem norm20_rational_norm :
    normSq (V134.quaternion (1 : ℚ) 1 3 2) = 20 := by
  norm_num [V134.normSq_quaternion]

theorem norm20_physical_norm :
    normSq (V134.quaternion (1 : ℝ) 1 3 2) = 20 := by
  norm_num [V134.normSq_quaternion]

theorem norm20_no_balanced_norm_match :
    ¬ ∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      normSq (V134.quaternion S U T 0) = 20 := by
  rw [← norm20_rational_norm]
  apply no_rational_balanced_norm_match 1 1 3 2 norm20_balanced
  convert five_not_rational_square using 1
  norm_num

theorem norm20_no_balanced_similarity_match (r : ℚ) (hr : r ≠ 0) :
    ¬ ∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      normSq (V134.quaternion S U T 0) = r^2*20 := by
  rw [← norm20_rational_norm]
  apply no_rational_balanced_similarity_match 1 1 3 2 r norm20_balanced hr
  convert five_not_rational_square using 1
  norm_num

theorem norm20_no_balanced_physical_norm_match :
    ¬ ∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      normSq (V134.quaternion (S : ℝ) (U : ℝ) (T : ℝ) 0) = 20 := by
  intro hm
  have he : ∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      normSq (V134.quaternion (S : ℝ) (U : ℝ) (T : ℝ) 0) =
        normSq (V134.quaternion ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ)
          ((3 : ℚ) : ℝ) ((2 : ℚ) : ℝ)) := by
    simpa only [Rat.cast_one, Rat.cast_ofNat, norm20_physical_norm] using hm
  have hs := (rational_balanced_physical_norm_match_iff 1 1 3 2 norm20_balanced).mp he
  apply five_not_rational_square
  convert hs using 1
  norm_num

end DesertOctavian.V138
