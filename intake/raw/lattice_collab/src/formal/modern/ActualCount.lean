import CountCover
import ShellCoordinates

noncomputable section
namespace DesertOctavian.V169
open Classical

/-- Exact ordered matching-pair count, with a constant chosen for the fixed
actual outer before every positive return shell. -/
theorem outerCount_le_quadratic (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (houter : ¬ V159.preservingProfile m hm b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      V158.outerCount n hn m hm b ≤ C * (n : ℝ) ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hb : physicalVec b.val ≠ 0 := by
    intro hz
    have hnorm := physicalVec_norm_shell b.property
    rw [hz] at hnorm
    have hzero : normSq (0 : VecR) = 0 := by norm_num [normSq]
    rw [hzero] at hnorm
    linarith
  have hnot : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear (physicalVec b.val) x) =
        fieldNormPoly x :=
    fun h => houter ((V162.preservingProfile_iff_pb m hm b).mpr h)
  obtain ⟨N, E, axes, hE, haxes, hinj⟩ :=
    V168.collisionEnvelope_finite_original_projection_cover (physicalVec b.val) hb hnot
  refine ⟨(N : ℝ) * (27 : ℝ) ^ 4, by positivity, ?_⟩
  intro n hn
  let A := MatchingPairs n hn m hm b
  let raw : A → V164.PairR := fun a => rawShellPair n a.val
  let z : A → V164.PairCoord → ℤ := fun a => integerShellCoordinates n a.val
  let t : ℝ := 12 * Real.sqrt (n : ℝ)
  have ht : 0 < t := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hnR)
  let piece (r : Fin N) := (fun p : V164.PairR => t • p) '' E r
  have hraw : Function.Injective raw := by
    intro a c hac
    apply Subtype.ext
    exact rawShellPair_injective n hac
  have hz : ∀ a c, V164.pairCoordinates (raw a) c = (z a c : ℝ) := by
    intro a c
    exact rawShellPair_coordinates n a.val c
  have hbound : ∀ a c, |(z a c : ℝ)| ≤ 12 * Real.sqrt (n : ℝ) := by
    intro a c
    exact integerShellCoordinates_bound n hn a.val c
  have hcover : ∀ a : A, ∃ r, raw a ∈ piece r := by
    intro a
    have ha := V164.raw_pair_mem_dilated_envelope n hn m hm b
      a.val.1 a.val.2 a.property
    obtain ⟨p, hp, heq⟩ := ha
    rw [hE] at hp
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hp
    exact ⟨r, p, hr, heq⟩
  have h := finite_cover_card_le n hn N raw z hraw hz hbound piece axes hcover haxes
    (fun r => hinj r t ht)
  rw [outerCount_eq_card n hn m hm b]
  exact h

end DesertOctavian.V169
