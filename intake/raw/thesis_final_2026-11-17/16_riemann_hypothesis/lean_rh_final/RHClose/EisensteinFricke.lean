/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import SpherePacking.ModularForms.E2.Transform

/-!
# `RHClose.EisensteinFricke` — the level-`N` weight-2 Eisenstein form is Fricke-odd at every level

**Corpus file the work stands on:** `SpherePacking/ModularForms/E2/Transform.lean`,
`E₂_S_transform : E₂ (S • z) = z ^ 2 * (E₂ z + 6 / (π * I * z))`. Searched before writing (terms
`fricke`, `atkin`/`lehner`, `E₂_S_transform`, `E₂_transform`, `E₂ (` over `SpherePacking/`, `RHClose/`,
`RiemannHypothesis/`, `ClassicalRH/`, `PrimeNumberTheoremAnd/`): the corpus has `E₂`'s level-1 anomaly
(`ClassicalRH/Confluence/SplitSquareDictionary.lean` re-exports it) but no level-`N` statement.

## The statement

`E₂` is only quasi-modular: `E₂(−1/z) = z²·E₂(z) + 6z/(πi)`. At level `N` the combination

  `E_N(z) = E₂(z) − N·E₂(Nz)`

is modular for `Γ₀(N)`, and under the Fricke involution `z ↦ −1/(Nz)` the two anomaly terms `6Nz/(πi)`
cancel exactly:

  `E_N(−1/(Nz)) = −N z² · E_N(z)`,  i.e.  `E_N ∣₂ W_N = −E_N`  (`eisN_fricke`, `eisN_fricke_slash`).

This holds for every `N ≥ 1`, prime or not. The mathematics is classical; the formal statement is new
to this tree (Mathlib has no `E₂`; the sphere-packing corpus works at level 1).

## Why it is here

At a prime `p` the Brandt photon (the Eisenstein vector of the Brandt module) has theta series
`Σ_i θ_{I_i} / #O_L(I_i)^× = −(1/24)·E_p` (Eichler mass formula + Siegel–Weil; checked in Sage through
`q¹¹` at `p = 11, 13, 37, 167`, constant term `(p − 1)/24`). So the photon is Fricke-odd at every level,
and its L-function `ζ(s)ζ(s − 1)(1 − p^{1−s})` has root number `+1`. This is the theorem-grade form of
the identification "the `E₂` anomaly is the photon" in `thesis_final/lean/Framework/Cascade/
LeechThetaDescent.lean`: the anomaly is cancelled at level `N`, and the cancellation is what fixes the
photon's Fricke sign. It says nothing about the zeros of `ζ`.

## Tier

Theorem-grade. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

open UpperHalfPlane ModularGroup Complex

noncomputable section

namespace RHClose.EisensteinFricke

/-- The point `N·z` of the upper half-plane, `N ≥ 1`. -/
def scale (N : ℕ) (hN : 0 < N) (z : ℍ) : ℍ :=
  ⟨(N : ℂ) * z, by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simpa [Complex.mul_im] using mul_pos hN' z.im_pos⟩

@[simp] lemma coe_scale (N : ℕ) (hN : 0 < N) (z : ℍ) : (scale N hN z : ℂ) = (N : ℂ) * z := rfl

/-- `N · (−1/(N z)) = −1/z`. -/
lemma scale_S_scale (N : ℕ) (hN : 0 < N) (z : ℍ) :
    scale N hN (S • scale N hN z) = S • z := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  ext1
  simp only [coe_scale, modular_S_smul, coe_mk]
  field_simp

/-- The level-`N` weight-2 Eisenstein form `E₂(z) − N·E₂(Nz)`. -/
def eisN (N : ℕ) (hN : 0 < N) (z : ℍ) : ℂ := E₂ z - (N : ℂ) * E₂ (scale N hN z)

/-- **Fricke-odd at every level.** `E_N(−1/(Nz)) = −N z² · E_N(z)`: the quasi-modular anomaly of
`E₂` cancels between `z` and `Nz`. -/
theorem eisN_fricke (N : ℕ) (hN : 0 < N) (z : ℍ) :
    eisN N hN (S • scale N hN z) = -(N : ℂ) * (z : ℂ) ^ 2 * eisN N hN z := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have h1 := E₂_S_transform (scale N hN z)
  have h2 := E₂_S_transform z
  simp only [coe_scale] at h1
  unfold eisN
  rw [scale_S_scale, h1, h2]
  field_simp
  ring

/-- The same statement in slash form, weight 2: `(E_N ∣ W_N)(z) = N·(Nz)⁻²·E_N(−1/(Nz)) = −E_N(z)`. -/
theorem eisN_fricke_slash (N : ℕ) (hN : 0 < N) (z : ℍ) :
    (N : ℂ) * ((N : ℂ) * z) ^ (-2 : ℤ) * eisN N hN (S • scale N hN z) = -eisN N hN z := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [eisN_fricke, zpow_neg, zpow_two]
  field_simp

end RHClose.EisensteinFricke
