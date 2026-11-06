-- VENDORED from intake/raw/plans_2026-11-05/hammer/ResonanceStrip.lean@c7492c41 (whole file; commit c7492c41, zeros at s = rho/2: squeezing toward Re s = 1/2 cannot see RH): the module laid out at Gate A as Plans.Nov05.Hammer.ResonanceStrip, minus the
-- declarations frozen in [], namespaces {'RH.Plans.Hammer': 'RH.Hammer', 'SonnetGrind.SquareWave': 'RH.SquareWave'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit36. Do not edit; regenerate.
import Definitions.Def_RH_LPMargin
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

-- Intake (not built), 2026-11-05: scratch file work_hammer/ResonanceStrip.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Hammer.ResonanceStrip; `#print axioms` lines dropped.

namespace RH.Hammer.ResonanceStrip

/-! # Why squeezing the surface spectrum toward `Re s = ½` cannot see RH

On the modular surface ζ enters only through the scattering matrix `φ(s) = Λ(2s − 1)/Λ(2s)` (`RH.LPMargin.phi`).
A nontrivial zero `ρ` of ζ is a zero of the denominator at `s = ρ/2`, and `0 < Re(ρ/2) < ½` for **every** nontrivial zero,
on the critical line or not.  Conversely the denominator never vanishes on `Re s ≥ ½` (away from `s = ½`): the half-plane
where the self-adjoint spectra of the compact `(2,3,n)` surfaces are squeezed contains no ζ-resonance, whatever the truth
of RH.  An off-line zero `β + iγ` moves its resonance to `Re s = β/2`, still strictly inside `(0, ½)`. -/

open Complex

/-- Λ vanishes at every nontrivial zero of ζ. -/
lemma completedRiemannZeta_eq_zero_vendored {ρ : ℂ} (hρ : RH.Thesis.IsNontrivialZero ρ) : completedRiemannZeta ρ = 0 := by
  obtain ⟨hz, hpos, -⟩ := hρ
  have hne : ρ ≠ 0 := fun h => by simp [h] at hpos
  have hG : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
  have := riemannZeta_def_of_ne_zero hne
  rw [hz, eq_comm, div_eq_zero_iff] at this
  exact this.resolve_right hG

/-- **Every ζ-resonance of the modular surface lies strictly inside `0 < Re s < ½`.**  At `s = ρ/2` the denominator
`Λ(2s)` of the scattering matrix vanishes, and `0 < Re s < ½`, for every nontrivial zero `ρ`, on the line or off it. -/
theorem zeta_resonance_strip_vendored {ρ : ℂ} (hρ : RH.Thesis.IsNontrivialZero ρ) :
    completedRiemannZeta (2 * (ρ / 2)) = 0 ∧ 0 < (ρ / 2).re ∧ (ρ / 2).re < 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_cancel₀ ρ two_ne_zero]; exact completedRiemannZeta_eq_zero_vendored hρ
  · have := hρ.2.1; simp [Complex.div_re]; linarith
  · have := hρ.2.2; simp [Complex.div_re]; linarith

/-- **The squeeze half-plane is resonance-free, unconditionally.** For `Re s ≥ ½` and `s ≠ ½`, the denominator `Λ(2s)` of
`φ` does not vanish: no zero of ζ, on or off the critical line, is ever a resonance in the region the compact spectra are
squeezed into. -/
theorem denom_ne_zero_of_half_le_re_vendored {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : 2 * s ≠ 1) :
    completedRiemannZeta (2 * s) ≠ 0 := by
  have hre : 1 ≤ (2 * s).re := by simp; linarith
  have hpos : 0 < (2 * s).re := by linarith
  have hne : 2 * s ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  have hz : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre
  intro hΛ
  apply hz
  rw [riemannZeta_def_of_ne_zero hne, hΛ, zero_div]

/-- **The obstruction, in one line**: a resonance of `φ` coming from ζ (a zero of its denominator) at a point `s ≠ ½`
has `Re s < ½`.  So no limit of spectra confined to `Re s ≥ ½` can locate, move, or rule out an off-line zero. -/
theorem resonance_left_of_half_vendored {s : ℂ} (hs1 : 2 * s ≠ 1) (h : completedRiemannZeta (2 * s) = 0) : s.re < 1 / 2 := by
  by_contra hc
  exact denom_ne_zero_of_half_le_re_vendored (not_lt.mp hc) hs1 h

/-- **Every ζ-zero Casimir has positive real part**: `Re(ρ(1−ρ)) = β(1−β) + γ² > 0` in the strip, so it can never be the
photon's Casimir `0` (`GraphCasimir.photon_casimir_zero`), on or off the line. -/
theorem casimir_re_pos_vendored {ρ : ℂ} (hρ : RH.Thesis.IsNontrivialZero ρ) : 0 < (ρ * (1 - ρ)).re := by
  obtain ⟨-, h0, h1⟩ := hρ
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith [sq_nonneg ρ.im, mul_pos h0 (by linarith : (0:ℝ) < 1 - ρ.re)]

/-- **The photon is never a ζ-zero**: a zero's Casimir is nonzero. -/
theorem casimir_ne_photon_vendored {ρ : ℂ} (hρ : RH.Thesis.IsNontrivialZero ρ) : ρ * (1 - ρ) ≠ 0 := by
  intro h; have := casimir_re_pos_vendored hρ; rw [h] at this; simp at this

end RH.Hammer.ResonanceStrip
