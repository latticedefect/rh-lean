import RHClose.KreinHeckeTwistedMoment
import RHClose.OctantUniformQuotient

/-!
# OctantDoubleCopyKrein -- the three color swaps on the octant double copy

The complete Hecke wave is copied once per face octant `ω : Fin 3 → Bool`.
The character `chi_i` of color `i` carries the face sign `faceSign ω i` on its
copy, and the Krein swap for color `i` flips face coordinate `i`.  That swap
reverses `chi_i`, preserves the other two colors, and preserves the Hecke
coefficients and trace Gram, so all seven nontrivial color moments vanish
algebraically and the octant moment is exactly one eighth of the complete
copy moment.
-/

namespace RHClose.OctantDoubleCopyKrein

open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.OctantUniformQuotient

noncomputable section

variable {H p : ℕ}

/-! ## The face flips -/

/-- Flip one face coordinate: the Krein swap of one color. -/
def flipFace (i : Fin 3) (ω : Octant) : Octant :=
  Function.update ω i (!(ω i))

theorem flipFace_flipFace (i : Fin 3) (ω : Octant) :
    flipFace i (flipFace i ω) = ω := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flipFace]
  · simp [flipFace, Function.update, h]

theorem faceSign_flipFace_self (i : Fin 3) (ω : Octant) :
    faceSign (flipFace i ω) i = -faceSign ω i := by
  cases hω : ω i <;> simp [faceSign, flipFace, hω]

theorem faceSign_flipFace_ne (i j : Fin 3) (ω : Octant) (h : j ≠ i) :
    faceSign (flipFace i ω) j = faceSign ω j := by
  simp [faceSign, flipFace, Function.update, h]

/-- The swap on the copy carrier. -/
def copySwap (i : Fin 3) (a : ℕ × Octant) : ℕ × Octant :=
  (a.1, flipFace i a.2)

/-! ## The complete moment on the copy carrier -/

/-- Twisted complete Hecke moment on the eight octant copies. -/
def octantCopyMoment (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (c : ℕ → ℝ) (J : ℕ × Octant → ℝ) : ℝ :=
  ∑ a ∈ support ×ˢ (Finset.univ : Finset Octant),
    ∑ b ∈ support ×ˢ (Finset.univ : Finset Octant),
      J a * (c a.1 * c b.1 * waveTraceProduct S a.1 b.1)

/-- The color character on the copy carrier. -/
def colorCharacter (i : Fin 3) (chi : ℕ → ℝ) (a : ℕ × Octant) : ℝ :=
  faceSign a.2 i * chi a.1

theorem sum_comp_involution_type {ι : Type*} {s : Finset ι} {σ : ι → ι}
    (hmem : ∀ x ∈ s, σ x ∈ s) (hinv : ∀ x ∈ s, σ (σ x) = x) (g : ι → ℝ) :
    ∑ x ∈ s, g (σ x) = ∑ x ∈ s, g x :=
  Finset.sum_nbij' σ σ hmem hmem hinv hinv (fun _ _ ↦ rfl)

/-- **Krein cancellation on the double copy.**  A copy character reversed by
the face flip of color `i` has vanishing complete moment. -/
theorem octantCopyMoment_eq_zero_of_flip (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (c : ℕ → ℝ) (J : ℕ × Octant → ℝ) (i : Fin 3)
    (hJ : ∀ a, J (copySwap i a) = -J a) :
    octantCopyMoment S support c J = 0 := by
  let F : ℕ × Octant → ℝ := fun a ↦
    ∑ b ∈ support ×ˢ (Finset.univ : Finset Octant),
      J a * (c a.1 * c b.1 * waveTraceProduct S a.1 b.1)
  have hmem : ∀ a ∈ support ×ˢ (Finset.univ : Finset Octant),
      copySwap i a ∈ support ×ˢ (Finset.univ : Finset Octant) := by
    intro a ha
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp ha).1, Finset.mem_univ _⟩
  have hinv : ∀ a ∈ support ×ˢ (Finset.univ : Finset Octant),
      copySwap i (copySwap i a) = a := by
    intro a _
    simp [copySwap, flipFace_flipFace]
  have hre := sum_comp_involution_type hmem hinv F
  have hflip : ∀ a, F (copySwap i a) = -F a := by
    intro a
    show ∑ b ∈ support ×ˢ (Finset.univ : Finset Octant),
        J (copySwap i a) * (c a.1 * c b.1 * waveTraceProduct S a.1 b.1) =
      -∑ b ∈ support ×ˢ (Finset.univ : Finset Octant),
        J a * (c a.1 * c b.1 * waveTraceProduct S a.1 b.1)
    rw [hJ a, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp only [hflip, Finset.sum_neg_distrib] at hre
  show ∑ a ∈ support ×ˢ (Finset.univ : Finset Octant), F a = 0
  linarith

/-- The octant moment is the untwisted copy moment plus the seven color
moments, all multiplied by `1/8`. -/
theorem octantCopyMoment_expansion (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (c : ℕ → ℝ) (e0 e1 e2 : ℝ) (chi0 chi1 chi2 : ℕ → ℝ) :
    octantCopyMoment S support c (fun a ↦
        (1 + e0 * colorCharacter 0 chi0 a) / 2 *
          ((1 + e1 * colorCharacter 1 chi1 a) / 2) *
          ((1 + e2 * colorCharacter 2 chi2 a) / 2)) =
      (1 / 8 : ℝ) *
        (octantCopyMoment S support c (fun _ ↦ 1) +
          e0 * octantCopyMoment S support c (colorCharacter 0 chi0) +
          e1 * octantCopyMoment S support c (colorCharacter 1 chi1) +
          e2 * octantCopyMoment S support c (colorCharacter 2 chi2) +
          (e0 * e1) * octantCopyMoment S support c (fun a ↦
            colorCharacter 0 chi0 a * colorCharacter 1 chi1 a) +
          (e0 * e2) * octantCopyMoment S support c (fun a ↦
            colorCharacter 0 chi0 a * colorCharacter 2 chi2 a) +
          (e1 * e2) * octantCopyMoment S support c (fun a ↦
            colorCharacter 1 chi1 a * colorCharacter 2 chi2 a) +
          (e0 * e1 * e2) * octantCopyMoment S support c (fun a ↦
            colorCharacter 0 chi0 a * colorCharacter 1 chi1 a *
              colorCharacter 2 chi2 a)) := by
  simp only [octantCopyMoment, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **The exact eighth on the double copy.**  The three face flips kill all
seven nontrivial color moments. -/
theorem octantCopyMoment_eq_eighth (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (c : ℕ → ℝ) (e0 e1 e2 : ℝ) (chi0 chi1 chi2 : ℕ → ℝ) :
    octantCopyMoment S support c (fun a ↦
        (1 + e0 * colorCharacter 0 chi0 a) / 2 *
          ((1 + e1 * colorCharacter 1 chi1 a) / 2) *
          ((1 + e2 * colorCharacter 2 chi2 a) / 2)) =
      (1 / 8 : ℝ) * octantCopyMoment S support c (fun _ ↦ 1) := by
  have h01 : (1 : Fin 3) ≠ 0 := by decide
  have h02 : (2 : Fin 3) ≠ 0 := by decide
  have h12 : (2 : Fin 3) ≠ 1 := by decide
  have z0 := octantCopyMoment_eq_zero_of_flip S support c
    (colorCharacter 0 chi0) 0 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self]
      ring)
  have z1 := octantCopyMoment_eq_zero_of_flip S support c
    (colorCharacter 1 chi1) 1 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self]
      ring)
  have z2 := octantCopyMoment_eq_zero_of_flip S support c
    (colorCharacter 2 chi2) 2 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self]
      ring)
  have z01 := octantCopyMoment_eq_zero_of_flip S support c
    (fun a ↦ colorCharacter 0 chi0 a * colorCharacter 1 chi1 a) 0 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self,
        faceSign_flipFace_ne 0 1 a.2 h01]
      ring)
  have z02 := octantCopyMoment_eq_zero_of_flip S support c
    (fun a ↦ colorCharacter 0 chi0 a * colorCharacter 2 chi2 a) 0 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self,
        faceSign_flipFace_ne 0 2 a.2 h02]
      ring)
  have z12 := octantCopyMoment_eq_zero_of_flip S support c
    (fun a ↦ colorCharacter 1 chi1 a * colorCharacter 2 chi2 a) 1 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self,
        faceSign_flipFace_ne 1 2 a.2 h12]
      ring)
  have z012 := octantCopyMoment_eq_zero_of_flip S support c
    (fun a ↦ colorCharacter 0 chi0 a * colorCharacter 1 chi1 a *
      colorCharacter 2 chi2 a) 0 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self,
        faceSign_flipFace_ne 0 1 a.2 h01, faceSign_flipFace_ne 0 2 a.2 h02]
      ring)
  rw [octantCopyMoment_expansion, z0, z1, z2, z01, z02, z12, z012]
  ring

/-- The untwisted copy moment is sixty-four times the Born trace square of the
complete Hecke operator. -/
theorem octantCopyMoment_one (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (c : ℕ → ℝ) :
    octantCopyMoment S support c (fun _ ↦ 1) =
      64 * Matrix.trace (completeHeckeOperator S support c *
        completeHeckeOperator S support c) := by
  have h8 : ∀ g : ℝ, ∑ _ω : Octant, g = 8 * g := by
    intro g
    norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
  rw [trace_completeHeckeOperator_sq]
  simp only [octantCopyMoment, one_mul, Finset.sum_product, h8,
    ← Finset.mul_sum]
  ring

/-- **The octant moment on the double copy is eight times the Born trace
square of the complete Hecke operator.** -/
theorem octantCopyMoment_eq_eight_trace (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (c : ℕ → ℝ) (e0 e1 e2 : ℝ) (chi0 chi1 chi2 : ℕ → ℝ) :
    octantCopyMoment S support c (fun a ↦
        (1 + e0 * colorCharacter 0 chi0 a) / 2 *
          ((1 + e1 * colorCharacter 1 chi1 a) / 2) *
          ((1 + e2 * colorCharacter 2 chi2 a) / 2)) =
      8 * Matrix.trace (completeHeckeOperator S support c *
        completeHeckeOperator S support c) := by
  rw [octantCopyMoment_eq_eighth, octantCopyMoment_one]
  ring

#print axioms flipFace_flipFace
#print axioms faceSign_flipFace_self
#print axioms faceSign_flipFace_ne
#print axioms octantCopyMoment_eq_zero_of_flip
#print axioms octantCopyMoment_expansion
#print axioms octantCopyMoment_eq_eighth
#print axioms octantCopyMoment_one
#print axioms octantCopyMoment_eq_eight_trace

end

end RHClose.OctantDoubleCopyKrein
