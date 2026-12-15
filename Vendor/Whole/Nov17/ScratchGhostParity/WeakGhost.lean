-- MOVED from intake/raw/plans_2026-11-17/ghost_parity/scratch/WeakGhost.lean@3844aae6e (whole file, raw; scratch-only result).
/-
Quick test (scratch, not a receipt): Turok's weak ghost symmetry (Bateman–Turok, arXiv:2607.00096, eqs. (7)–(8), as read in
`thesis_final/notes/Turok Correspondance/1_their_work/12_2607.00096_hidden_ghost_parity_2026_READ.md`) against the Weil form.

* `coshPart_reflect`, `sinhPart_reflect`: on the zero side of the sealed explicit formula (`RH.EFBridge.offLineSum_eq`: each
  off-line zero pays `coshPart² − sinhPart²`), reflection in the critical line `ρ ↦ 1 − ρ̄` fixes `coshPart` and negates
  `sinhPart`: it is a ghost parity, with `sinhPart` the ghost coordinate.
* `weakGhost_nonneg`: a weakly ghost-symmetric vector has nonnegative Krein square (Turok's (8), vector form).
* `weakGhost_iff`: with two even directions and one ghost, a vector is weakly ghost-symmetric iff its Krein square is ≥ 0.
* `not_weakGhost_one_one`: with one even direction it is not: `(2, 1)` has square `3 > 0` and no decomposition.
-/
import Mathlib
import Vendor.Whole.Nov05.EFBridge

namespace RH.GhostParity.Scratch

open RH.EFBridge

/-- Reflection in the critical line fixes `coshPart`. -/
theorem coshPart_reflect (g : ℝ → ℝ) (ρ : ℂ) : coshPart g (1 - (starRingEnd ℂ) ρ) = coshPart g ρ := by
  unfold coshPart
  congr 1; funext t
  have h1 : (1 - (starRingEnd ℂ) ρ).re - 1 / 2 = -(ρ.re - 1 / 2) := by simp; ring
  have h2 : (1 - (starRingEnd ℂ) ρ).im = ρ.im := by simp
  rw [h1, h2, neg_mul, Real.cosh_neg]

/-- Reflection in the critical line negates `sinhPart`. -/
theorem sinhPart_reflect (g : ℝ → ℝ) (ρ : ℂ) : sinhPart g (1 - (starRingEnd ℂ) ρ) = -sinhPart g ρ := by
  unfold sinhPart
  rw [← MeasureTheory.integral_neg]
  congr 1; funext t
  have h1 : (1 - (starRingEnd ℂ) ρ).re - 1 / 2 = -(ρ.re - 1 / 2) := by simp; ring
  have h2 : (1 - (starRingEnd ℂ) ρ).im = ρ.im := by simp
  rw [h1, h2, neg_mul, Real.sinh_neg]
  ring

/-- **Turok's (8), vector form.** Even part `(p₁, p₂)`, ghost part `β`, Krein square `p₁² + p₂² − β²`. If
`u = b + c` with `b` ghost-even (`b = (b₁, b₂, 0)`) and `c = (c₁, c₂, β)` null and orthogonal to `b`, then
`[u, u] = [b, b] ≥ 0`. -/
theorem weakGhost_nonneg {p₁ p₂ β b₁ b₂ c₁ c₂ : ℝ} (h₁ : p₁ = b₁ + c₁) (h₂ : p₂ = b₂ + c₂)
    (hnull : c₁ ^ 2 + c₂ ^ 2 - β ^ 2 = 0) (horth : b₁ * c₁ + b₂ * c₂ = 0) :
    0 ≤ p₁ ^ 2 + p₂ ^ 2 - β ^ 2 := by
  have : p₁ ^ 2 + p₂ ^ 2 - β ^ 2 = b₁ ^ 2 + b₂ ^ 2 := by subst h₁ h₂; nlinarith
  rw [this]; positivity

/-- **Weak ghost symmetry is nonnegativity** once the even part has two directions. -/
theorem weakGhost_iff (p₁ p₂ β : ℝ) :
    (∃ b₁ b₂ c₁ c₂ : ℝ, p₁ = b₁ + c₁ ∧ p₂ = b₂ + c₂ ∧ c₁ ^ 2 + c₂ ^ 2 - β ^ 2 = 0 ∧ b₁ * c₁ + b₂ * c₂ = 0) ↔
      β ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2 := by
  constructor
  · rintro ⟨b₁, b₂, c₁, c₂, h₁, h₂, hn, ho⟩
    linarith [weakGhost_nonneg h₁ h₂ hn ho]
  · intro h
    set N := p₁ ^ 2 + p₂ ^ 2 with hN
    by_cases hN0 : N = 0
    · have hβ : β = 0 := by nlinarith [sq_nonneg β]
      have hp₁ : p₁ = 0 := by nlinarith [sq_nonneg p₁, sq_nonneg p₂]
      have hp₂ : p₂ = 0 := by nlinarith [sq_nonneg p₁, sq_nonneg p₂]
      exact ⟨0, 0, 0, 0, by simp [hp₁], by simp [hp₂], by simp [hβ], by ring⟩
    · have hNpos : 0 < N := lt_of_le_of_ne (by positivity) (Ne.symm hN0)
      set a := β ^ 2 / N
      set t := |β| * Real.sqrt (N - β ^ 2) / N
      -- c₊ = a p + t p⊥, with p⊥ = (−p₂, p₁)
      refine ⟨p₁ - (a * p₁ - t * p₂), p₂ - (a * p₂ + t * p₁), a * p₁ - t * p₂, a * p₂ + t * p₁,
        by ring, by ring, ?_, ?_⟩
      · have ht : t ^ 2 = β ^ 2 * (N - β ^ 2) / N ^ 2 := by
          simp only [t]; rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (by linarith)]
        have e : (a * p₁ - t * p₂) ^ 2 + (a * p₂ + t * p₁) ^ 2 = (a ^ 2 + t ^ 2) * N := by simp only [hN]; ring
        rw [e, ht]; simp only [a]; field_simp; ring
      · have ht : t ^ 2 = β ^ 2 * (N - β ^ 2) / N ^ 2 := by
          simp only [t]; rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (by linarith)]
        have e : (p₁ - (a * p₁ - t * p₂)) * (a * p₁ - t * p₂) + (p₂ - (a * p₂ + t * p₁)) * (a * p₂ + t * p₁)
            = a * N - (a ^ 2 + t ^ 2) * N := by simp only [hN]; ring
        rw [e, ht]; simp only [a]; field_simp; ring

/-- **With one even direction, weak ghost symmetry is stronger than nonnegativity.** `(2, 1)` (even `2`, ghost `1`) has
Krein square `3 > 0` and is not `b + c` with `b` ghost-even and `c` null and orthogonal to `b`. -/
theorem not_weakGhost_one_one : ¬ ∃ b c : ℝ, (2 : ℝ) = b + c ∧ c ^ 2 - 1 = 0 ∧ b * c = 0 := by
  rintro ⟨b, c, h, hn, ho⟩
  have hc : c ≠ 0 := by rintro rfl; norm_num at hn
  have hb : b = 0 := by rcases mul_eq_zero.mp ho with h' | h'; exact h'; exact absurd h' hc
  subst hb
  nlinarith

end RH.GhostParity.Scratch

#print axioms RH.GhostParity.Scratch.coshPart_reflect
#print axioms RH.GhostParity.Scratch.sinhPart_reflect
#print axioms RH.GhostParity.Scratch.weakGhost_nonneg
#print axioms RH.GhostParity.Scratch.weakGhost_iff
#print axioms RH.GhostParity.Scratch.not_weakGhost_one_one
