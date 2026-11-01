import Mathlib

/-!
# The golden sector of `B₂(167)` is the Frobenius / Atkin–Lehner minus space (connect_groups, 2026-11-01)
`B = brandt167` (Sage `BrandtModule(167)`, copied verbatim from `GoldenFive`/`Ramanujan167`). Proved here by kernel:
* `frob167 = (4 6)(7 8)` commutes with `B` (as in `Ramanujan167.frob167_comm`);
* `brandt_on_golden`: on the basis `g₁ = e₄ − e₆`, `g₂ = e₇ − e₈`, `B g₁ = −g₂`, `B g₂ = −g₁ − g₂`: the 2×2 block
  `[[0, −1], [−1, −1]]`, with `A² + A − 1 = 0` and `det A = −1` (so `T₂` acts on the golden sector by a *unit* of `ℤ[φ]`);
* `frob_minus_space`: **the `−1` eigenspace of the swap is exactly `span(g₁, g₂)`** (dimension 2 = the number of swapped
  Frobenius pairs, over `ℚ`): the golden sector is not merely inside it, it *is* it;
* `golden_two_inert`/`no_golden_root_167`: `2` and `167` are inert in `ℚ(√5)` (no golden root in `𝔽₂`, `𝔽₁₆₇`).
The Atkin–Lehner link is a **hypothesis** (`CuspidalFrobAL`, quoted below): on the cuspidal part `w₁₆₇ = −Frob`. It is the
statement the sealed `cmfrob`/`LevelInvolution` units are about; it is not proved in this file. Under it the golden span lies
in `w = +1`, the space whose dimension is `genus X₀(167)⁺ = 2`, with Hecke field `ℚ(√5)`.
Mathlib only. Intake (not built).
-/

open Matrix

namespace RH.Connect.BrandtGolden

def brandt167 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0; 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1; 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]

/-- Eichler weights `12/|Aut|`. -/
def mass167 : Fin 15 → ℤ := ![3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6]

def gold1 : Fin 15 → ℤ := ![0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
def gold2 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]

/-- The swap of the two non-`𝔽₁₆₇` Frobenius pairs. -/
def frob167 : Equiv.Perm (Fin 15) := Equiv.swap 4 6 * Equiv.swap 7 8

theorem frob167_comm : brandt167.submatrix frob167 frob167 = brandt167 := by decide +kernel

/-- The photon is fixed by the swap and the golden vectors are mass-orthogonal to it. -/
theorem golden_mass_orthogonal : mass167 ⬝ᵥ gold1 = 0 ∧ mass167 ⬝ᵥ gold2 = 0 := by decide +kernel

/-- `B` on the golden basis. -/
theorem brandt_on_golden : brandt167 *ᵥ gold1 = -gold2 ∧ brandt167 *ᵥ gold2 = -gold1 - gold2 := by decide +kernel

/-- The `2 × 2` block of `B` on `(g₁, g₂)`. -/
def goldBlock : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, -1]

theorem goldBlock_golden : goldBlock * goldBlock + goldBlock - 1 = 0 := by decide +kernel
theorem goldBlock_det : goldBlock.det = -1 := by decide +kernel
theorem goldBlock_trace : goldBlock.trace = -1 := by decide +kernel

theorem brandt_golden_poly_gold1 : (brandt167 * brandt167 + brandt167 - 1) *ᵥ gold1 = 0 := by decide +kernel
theorem brandt_golden_poly_gold2 : (brandt167 * brandt167 + brandt167 - 1) *ᵥ gold2 = 0 := by decide +kernel

/-- **The `−1` eigenspace of the Frobenius swap is exactly the golden span.** -/
theorem frob_minus_space (v : Fin 15 → ℚ) :
    (∀ i, v (frob167 i) = - v i) ↔ ∃ a b : ℚ, v = fun i => a * (gold1 i : ℚ) + b * (gold2 i : ℚ) := by
  constructor
  · intro h
    have f0 : frob167 0 = 0 := by decide
    have h0 := h 0; rw [f0] at h0
    have f1 : frob167 1 = 1 := by decide
    have h1 := h 1; rw [f1] at h1
    have f2 : frob167 2 = 2 := by decide
    have h2 := h 2; rw [f2] at h2
    have f3 : frob167 3 = 3 := by decide
    have h3 := h 3; rw [f3] at h3
    have f4 : frob167 4 = 6 := by decide
    have h4 := h 4; rw [f4] at h4
    have f5 : frob167 5 = 5 := by decide
    have h5 := h 5; rw [f5] at h5
    have f6 : frob167 6 = 4 := by decide
    have h6 := h 6; rw [f6] at h6
    have f7 : frob167 7 = 8 := by decide
    have h7 := h 7; rw [f7] at h7
    have f8 : frob167 8 = 7 := by decide
    have h8 := h 8; rw [f8] at h8
    have f9 : frob167 9 = 9 := by decide
    have h9 := h 9; rw [f9] at h9
    have f10 : frob167 10 = 10 := by decide
    have h10 := h 10; rw [f10] at h10
    have f11 : frob167 11 = 11 := by decide
    have h11 := h 11; rw [f11] at h11
    have f12 : frob167 12 = 12 := by decide
    have h12 := h 12; rw [f12] at h12
    have f13 : frob167 13 = 13 := by decide
    have h13 := h 13; rw [f13] at h13
    have f14 : frob167 14 = 14 := by decide
    have h14 := h 14; rw [f14] at h14
    refine ⟨v 4, v 7, ?_⟩
    funext i
    fin_cases i <;> simp [gold1, gold2] <;> linarith
  · rintro ⟨a, b, rfl⟩ i
    fin_cases i <;> simp [frob167, Equiv.Perm.mul_apply, Equiv.swap_apply_def, gold1, gold2]

theorem two_inert : ¬ ∃ t : ZMod 2, t ^ 2 + t - 1 = 0 := by decide +kernel
theorem no_golden_root_167 : ¬ ∃ t : ZMod 167, t ^ 2 + t - 1 = 0 := by decide +kernel


/-! ## The Atkin–Lehner hypothesis, quoted -/

/-- `(P v) i = v (frob167 i)`. -/
def swapVec (v : Fin 15 → ℚ) : Fin 15 → ℚ := fun i => v (frob167 i)

/-- The mass pairing with the photon (Eisenstein vector). -/
def massDot (v : Fin 15 → ℚ) : ℚ := ∑ i, (mass167 i : ℚ) * v i

/-- **HYPOTHESIS (open in this file; the content of the sealed `cmfrob`/`LevelInvolution` units applied to level 167).**
On the cuspidal part of the Brandt module (mass-orthogonal to the photon) the Atkin–Lehner involution `w₁₆₇` is `−Frob`. -/
def CuspidalFrobAL (W : (Fin 15 → ℚ) →ₗ[ℚ] (Fin 15 → ℚ)) : Prop :=
  ∀ v, massDot v = 0 → W v = - swapVec v

theorem golden_massDot_zero (a b : ℚ) :
    massDot (fun i => a * (gold1 i : ℚ) + b * (gold2 i : ℚ)) = 0 := by
  simp only [massDot, Fin.sum_univ_succ, gold1, gold2, mass167]
  simp

/-- Under the hypothesis the whole golden span is the `w₁₆₇ = +1` space of the cuspidal module (so the golden sector lives on
`X₀(167)⁺`, and, by the functional-equation sign `−w`, has odd sign). -/
theorem golden_in_AL_plus (W : (Fin 15 → ℚ) →ₗ[ℚ] (Fin 15 → ℚ)) (hW : CuspidalFrobAL W) (a b : ℚ) :
    W (fun i => a * (gold1 i : ℚ) + b * (gold2 i : ℚ)) = fun i => a * (gold1 i : ℚ) + b * (gold2 i : ℚ) := by
  have hv := (frob_minus_space (fun i => a * (gold1 i : ℚ) + b * (gold2 i : ℚ))).2 ⟨a, b, rfl⟩
  rw [hW _ (golden_massDot_zero a b)]
  funext i
  simp only [swapVec, Pi.neg_apply]
  rw [hv i]; ring

end RH.Connect.BrandtGolden
