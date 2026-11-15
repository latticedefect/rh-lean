import ShellFrame

/-! V319 U1: the frame bridge for the original octavian shells.

`V171.FrameAdmissible` (FrameImage.lean) is the exact divisibility condition
`∀ t, 4 ∣ ∑ i, D i * frameAxisCoeff i t` describing the image of the original
coefficient lattice under `integerFrame` (IntegerFrame.lean). It is shown here to be the
explicit D₈⁺ condition (twice the standard E₈ coordinates): one common parity and
coordinate sum divisible by four. Through the reviewed bijection
`V171.shellFrameEquiv n : ShellIndex n ≃ V171.FrameShell n` (ShellFrame.lean), every whole
actual shell `shell n` (OctavianLattice.lean: `IsOctavian k ∧ normZ k = 144 * n`) has the
cardinality of the explicit frame set at level `∑ D_i ^ 2 = 8 n`. No shell-growth formula,
theta series or external count is used. -/
namespace DesertOctavian.V319
open scoped BigOperators

/-- Twice the standard E₈ = D₈⁺ coordinates: one common parity and coordinate sum ≡ 0 mod 4. -/
def E8Frame (D : VecZ) : Prop := (∀ i, D i % 2 = D 0 % 2) ∧ (∑ i, D i) % 4 = 0

theorem frameAdmissible_iff_E8Frame (D : VecZ) : V171.FrameAdmissible D ↔ E8Frame D := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    simp only [V171.frameNumerator, Fin.sum_univ_eight, frameAxisCoeff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> omega
    · simp only [Fin.sum_univ_eight]
      omega
  · rintro ⟨hpar, hsum⟩
    have p1 := hpar 1
    have p2 := hpar 2
    have p3 := hpar 3
    have p4 := hpar 4
    have p5 := hpar 5
    have p6 := hpar 6
    have p7 := hpar 7
    simp only [Fin.sum_univ_eight] at hsum
    intro t
    fin_cases t <;>
      simp only [V171.frameNumerator, Fin.sum_univ_eight, frameAxisCoeff,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> omega

theorem shell_card_eq_frame_ncard (n : ℕ) :
    (shell n).card = Set.ncard {D : VecZ | E8Frame D ∧ ∑ i, D i ^ 2 = 8 * (n : ℤ)} := by
  have e : V171.FrameShell n ≃ {D : VecZ | E8Frame D ∧ ∑ i, D i ^ 2 = 8 * (n : ℤ)} :=
    Equiv.subtypeEquivRight (fun D => and_congr (frameAdmissible_iff_E8Frame D) Iff.rfl)
  calc (shell n).card = Nat.card (ShellIndex n) := (Nat.card_eq_finsetCard (shell n)).symm
    _ = Nat.card (V171.FrameShell n) := Nat.card_congr (V171.shellFrameEquiv n)
    _ = Nat.card {D : VecZ | E8Frame D ∧ ∑ i, D i ^ 2 = 8 * (n : ℤ)} := Nat.card_congr e
    _ = Set.ncard {D : VecZ | E8Frame D ∧ ∑ i, D i ^ 2 = 8 * (n : ℤ)} :=
      Nat.card_coe_set_eq _

theorem shell_card_zero : (shell 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext k
  rw [mem_shell, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hk⟩
    funext i
    have hi : k i ^ 2 ≤ 0 := by
      have h := coordinate_sq_le_normZ k i
      rw [hk] at h
      simpa using h
    change k i = 0
    nlinarith [sq_nonneg (k i)]
  · rintro rfl
    refine ⟨⟨0, ?_⟩, ?_⟩
    · funext i
      simp [latticeVec]
    · simp [Generations.normZ]

end DesertOctavian.V319
