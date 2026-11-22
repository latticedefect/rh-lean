import RH_StoppedHole
import Definitions.Def_RH_Triangle_FoldOrbits

/-!
# Every zero is the rest rung's hole with real spin

A zero `ρ` and its mirror `1 − ρ` are the horizons of a Kerr hole of mass `½` (the rest rung, `M = D/4` at `D = 2`, on the
corner line `Re = ½`) with spin squared `a² = ρ(1 − ρ)`: `(r − ρ)(r − (1 − ρ)) = r² − 2·½·r + ρ(1 − ρ)`. The spin squared is real
exactly when the zero is on the line, and then it is `¼ + γ²`, past extremal by the zero's height.

From GRH (`RH.AlpoClose.EveryCharacter`): every nontrivial zero of `ζ` and every zero in the strip of `L(s, χ)` for primitive
`χ` is this hole with real spin `a² = ¼ + γ²`. In this repository GRH is reached from the outside proof's two inputs
(`RH.AlpoTopShape.everyCharacter_of_vWin_hyps`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinReal

open Filter Topology RH.ZeroDist RH.IntegralConv RH.EulerLog RH.DeepEquiv Formalism.BasicNotions Formalism.MainNotions
  GlobalTheory.Fc

/-- The spin squared of a zero: `ρ(1 − ρ)` has real part `Re ρ (1 − Re ρ) + (Im ρ)²` and imaginary part `Im ρ (1 − 2 Re ρ)`. -/
theorem spin_re_im (ρ : ℂ) :
    (ρ * (1 - ρ)).re = ρ.re * (1 - ρ.re) + ρ.im ^ 2 ∧ (ρ * (1 - ρ)).im = ρ.im * (1 - 2 * ρ.re) := by
  constructor <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- **The horizons of the rest rung's hole**: `ρ` and `1 − ρ` are the roots of `r² − 2·½·r + ρ(1 − ρ)`, the horizon equation
of the Kerr hole of mass `½` and spin squared `ρ(1 − ρ)`. -/
theorem pair_horizons (ρ r : ℂ) : (r - ρ) * (r - (1 - ρ)) = r ^ 2 - 2 * (1 / 2) * r + ρ * (1 - ρ) := by ring

/-- **The spin is real exactly on the line**: for a zero off the real axis, `ρ(1 − ρ)` is real iff `Re ρ = ½`. -/
theorem spin_real_iff {ρ : ℂ} (him : ρ.im ≠ 0) : (ρ * (1 - ρ)).im = 0 ↔ ρ.re = 1 / 2 := by
  rw [(spin_re_im ρ).2]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h him
    · linarith
  · intro h; rw [h]; ring

/-- **On the line the spin squared is `¼ + γ²`**: if `Re ρ = ½` then `ρ(1 − ρ) = ¼ + (Im ρ)²`, real, at least the extremal `¼`,
and above it exactly when `Im ρ ≠ 0`. -/
theorem spin_of_half {ρ : ℂ} (h : ρ.re = 1 / 2) :
    ρ * (1 - ρ) = ((1 / 4 + ρ.im ^ 2 : ℝ) : ℂ) ∧ (1 / 4 : ℝ) ≤ 1 / 4 + ρ.im ^ 2 ∧
      ((1 / 4 : ℝ) < 1 / 4 + ρ.im ^ 2 ↔ ρ.im ≠ 0) := by
  refine ⟨?_, by nlinarith [sq_nonneg ρ.im], ?_⟩
  · apply Complex.ext
    · rw [(spin_re_im ρ).1, h, Complex.ofReal_re]; ring
    · rw [(spin_re_im ρ).2, h, Complex.ofReal_im]; ring
  · constructor
    · intro hlt h0; rw [h0] at hlt; norm_num at hlt
    · intro h0; have := pow_pos (abs_pos.2 h0) 2; rw [sq_abs] at this; linarith

/-- **GRH: every nontrivial zero of `ζ` is the rest rung's hole with real spin**: from `EveryCharacter`, every zero `s` of `ζ`
that is not a trivial zero and not `1` has `s(1 − s) = ¼ + (Im s)²`, and `s`, `1 − s` are the roots of
`r² − r + ¼ + (Im s)²`. On the proof path: the spin of every zero is real, through the GRH root statement. -/
theorem zeta_spin_of_grh (h : RH.AlpoClose.EveryCharacter) (s : ℂ) (hz : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    s * (1 - s) = ((1 / 4 + s.im ^ 2 : ℝ) : ℂ) ∧
      ∀ r : ℂ, (r - s) * (r - (1 - s)) = r ^ 2 - 2 * (1 / 2) * r + ((1 / 4 + s.im ^ 2 : ℝ) : ℂ) := by
  have hre : s.re = 1 / 2 := RH.AlpoClose.riemannHypothesis_of_everyCharacter h s hz htriv h1
  have hs := (spin_of_half hre).1
  exact ⟨hs, fun r => by rw [pair_horizons, hs]⟩

/-- **GRH: every zero in the strip of `L(s, χ)`, `χ` primitive, is the rest rung's hole with real spin**: from
`EveryCharacter`, `ρ(1 − ρ) = ¼ + (Im ρ)²`. -/
theorem lfun_spin_of_grh (h : RH.AlpoClose.EveryCharacter) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : DirichletCharacter.LFunction χ ρ = 0) :
    ρ * (1 - ρ) = ((1 / 4 + ρ.im ^ 2 : ℝ) : ℂ) :=
  (spin_of_half (RH.GRHWire.grhChi_of_everyCharacter h χ hχ ρ h0 h1 hz)).1

/-- `zeta_spin_of_grh` from the outside proof's two inputs (`RH.AlpoTopShape.everyCharacter_of_vWin_hyps`). -/
theorem zeta_spin_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) (s : ℂ)
    (hz : riemannZeta s = 0) (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    s * (1 - s) = ((1 / 4 + s.im ^ 2 : ℝ) : ℂ) :=
  (zeta_spin_of_grh (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH) s hz htriv h1).1

/-- `lfun_spin_of_grh` from the outside proof's two inputs. -/
theorem lfun_spin_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : DirichletCharacter.LFunction χ ρ = 0) : ρ * (1 - ρ) = ((1 / 4 + ρ.im ^ 2 : ℝ) : ℂ) :=
  lfun_spin_of_grh (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH) χ hχ ρ h0 h1 hz

/-! ## The spin axis: the rung's second zero line, and `0D` -/

/-- **The spin axis moves, the inner line does not**: the rung `D`'s outer horizon is `spinAxis D = (D − 1)/2`; the reflection
`D ↦ 4 − D` sends it to `1 − spinAxis D`; at `0D` it is `−½`, at the rest rung `½` (on the inner line), at the photon rung `3/2`. -/
theorem spinAxis_values (D : ℝ) :
    RH.FoldOrbits.spinAxis (4 - D) = 1 - RH.FoldOrbits.spinAxis D ∧ RH.FoldOrbits.spinAxis 0 = -1 / 2 ∧
      RH.FoldOrbits.spinAxis 2 = 1 / 2 ∧ RH.FoldOrbits.spinAxis 4 = 3 / 2 := by
  unfold RH.FoldOrbits.spinAxis; refine ⟨by ring, by norm_num, by norm_num, by norm_num⟩

/-- **At `0D` the flip is `w ↦ −w`**: `rungRefl 0 w = −w`, which fixes `Re w` exactly on the imaginary axis `Re w = 0` and
sends the line `Re w = ½` to the spin axis `Re w = −½`; the rung function is `ζ(w) ζ(w + 1)`. -/
theorem zero_dim_flip (w : ℂ) :
    RH.FoldOrbits.rungRefl 0 w = -w ∧ ((RH.FoldOrbits.rungRefl 0 w).re = w.re ↔ w.re = 0) ∧
      (w.re = 1 / 2 → (RH.FoldOrbits.rungRefl 0 w).re = RH.FoldOrbits.spinAxis 0) ∧
      RH.FoldOrbits.rungM 0 w = riemannZeta w * riemannZeta (w + 1) := by
  have hr : RH.FoldOrbits.rungRefl 0 w = -w := by unfold RH.FoldOrbits.rungRefl; push_cast; ring
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [hr, Complex.neg_re]; constructor <;> intro h <;> linarith
  · intro h; rw [hr, Complex.neg_re, h]; unfold RH.FoldOrbits.spinAxis; norm_num
  · unfold RH.FoldOrbits.rungM; congr 2; push_cast; ring

/-- **GRH puts every zero of every rung on its two horizons**: from `EveryCharacter`, a zero `w` of
`rungM D w = ζ(w) ζ(w − D/2 + 1)`, with neither `w` nor `w − D/2 + 1` a trivial zero or `1`, has `Re w = ½` (the inner horizon,
the same for every rung) or `Re w = spinAxis D` (the outer horizon). At `0D` the two lines are `±½`; at the rest rung they
coincide at `½`. -/
theorem rung_zeros_on_horizons (h : RH.AlpoClose.EveryCharacter) (D : ℝ) (w : ℂ) (hz : RH.FoldOrbits.rungM D w = 0)
    (ht1 : ¬∃ n : ℕ, w = -2 * (n + 1)) (h11 : w ≠ 1)
    (ht2 : ¬∃ n : ℕ, w - (D : ℂ) / 2 + 1 = -2 * (n + 1)) (h12 : w - (D : ℂ) / 2 + 1 ≠ 1) :
    w.re = 1 / 2 ∨ w.re = RH.FoldOrbits.spinAxis D := by
  have hRH := RH.AlpoClose.riemannHypothesis_of_everyCharacter h
  unfold RH.FoldOrbits.rungM at hz
  rcases mul_eq_zero.1 hz with hz | hz
  · exact Or.inl (hRH w hz ht1 h11)
  · right
    have := hRH _ hz ht2 h12
    have hre : (w - (D : ℂ) / 2 + 1).re = w.re - D / 2 + 1 := by simp
    rw [hre] at this
    unfold RH.FoldOrbits.spinAxis; linarith

end RH.SpinReal
