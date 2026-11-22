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

The left-over half: every rung's spin axis is whole planes plus `spinAxis 2 = ½`, the rest rung's line, and gluing keeps exactly
one half (`leftover_half`, `leftover_is_rest`, `leftover_glue`). `y^s` is a mode of the half-plane with eigenvalue `s(1 − s)`
(`half_plane_mode`); from GRH every zero is such a mode with eigenvalue `¼ + γ²` and amplitude `y^{spinAxis 2} = √y`
(`zeta_mode_of_grh`, `lfun_mode_of_grh`).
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

/-! ## The left-over half: the rest rung inside every rung, and the zero as a mode of the half-plane -/

/-- **The left-over half on every even rung**: the spin axis of the rung `2m + 2` is `m + ½`, `m` rotation planes and one half
left over; `E₈` (`m = 3`) is `3 + ½`. -/
theorem leftover_half (m : ℕ) : RH.FoldOrbits.spinAxis (2 * m + 2) = m + 1 / 2 := by
  unfold RH.FoldOrbits.spinAxis; ring

/-- **The left-over half is the rest rung's line**: every rung's spin axis is its planes `(D − 2)/2` plus `spinAxis 2 = ½`, the
rest rung's horizon, the line `Re = ½`. -/
theorem leftover_is_rest (D : ℝ) :
    RH.FoldOrbits.spinAxis D = (D - 2) / 2 + RH.FoldOrbits.spinAxis 2 ∧ RH.FoldOrbits.spinAxis 2 = 1 / 2 := by
  unfold RH.FoldOrbits.spinAxis; constructor <;> ring

/-- **Gluing keeps exactly one half**: `spinAxis (D₁ + D₂) = spinAxis D₁ + spinAxis D₂ + ½`; in planes, the two pieces' halves
join into one new plane and the glued hole again has one half left over:
`planes(D₁ + D₂) = planes D₁ + planes D₂ + 1` with `planes D = spinAxis D − ½`. -/
theorem leftover_glue (D₁ D₂ : ℝ) :
    RH.FoldOrbits.spinAxis (D₁ + D₂) = RH.FoldOrbits.spinAxis D₁ + RH.FoldOrbits.spinAxis D₂ + 1 / 2 ∧
      RH.FoldOrbits.spinAxis (D₁ + D₂) - 1 / 2 =
        (RH.FoldOrbits.spinAxis D₁ - 1 / 2) + (RH.FoldOrbits.spinAxis D₂ - 1 / 2) + 1 := by
  unfold RH.FoldOrbits.spinAxis; constructor <;> ring

/-- `y ↦ y^s` has derivative `s y^{s−1}` at every `y > 0`. -/
theorem hasDerivAt_cpow_real {s : ℂ} {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ s) (s * (y : ℂ) ^ (s - 1)) y := by
  have h := ((hasDerivAt_id (y : ℂ)).cpow_const (c := s) (Complex.ofReal_mem_slitPlane.2 hy)).comp_ofReal
  simpa using h

/-- **`y^s` is a mode of the half-plane with eigenvalue `s(1 − s)`**: `−y² (y^s)'' = s(1 − s) y^s` at every `y > 0`, the
hyperbolic Laplacian on functions of the height `y` alone. -/
theorem half_plane_mode (s : ℂ) {y : ℝ} (hy : 0 < y) :
    -((y : ℂ) ^ 2) * deriv (deriv fun u : ℝ => (u : ℂ) ^ s) y = s * (1 - s) * (y : ℂ) ^ s := by
  have h1 : deriv (fun u : ℝ => (u : ℂ) ^ s) =ᶠ[𝓝 y] fun u => s * (u : ℂ) ^ (s - 1) := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    exact (hasDerivAt_cpow_real hu).deriv
  rw [h1.deriv_eq, ((hasDerivAt_cpow_real (s := s - 1) hy).const_mul s).deriv]
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  rw [Complex.cpow_sub _ _ hy0, Complex.cpow_sub _ _ hy0, Complex.cpow_one]
  field_simp
  ring

/-- **On the line the mode is the left-over half times imaginary time**: if `Re s = ½` then `‖y^s‖ = y^{spinAxis 2} = √y` and
`y^s = √y · e^{i γ log y}` with `γ = Im s`. -/
theorem mode_on_line {s : ℂ} (h : s.re = 1 / 2) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ s‖ = y ^ RH.FoldOrbits.spinAxis 2 ∧ ‖(y : ℂ) ^ s‖ = Real.sqrt y ∧
      (y : ℂ) ^ s = (Real.sqrt y : ℂ) * Complex.exp (((s.im * Real.log y : ℝ) : ℂ) * Complex.I) := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have hsq : Real.sqrt y = Real.exp (Real.log y / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]; ring_nf
  have hn : ‖(y : ℂ) ^ s‖ = y ^ RH.FoldOrbits.spinAxis 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, h, (leftover_is_rest 2).2]
  refine ⟨hn, by rw [hn, (leftover_is_rest 2).2, Real.sqrt_eq_rpow], ?_⟩
  rw [Complex.cpow_def_of_ne_zero hy0, ← Complex.ofReal_log hy.le, hsq, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← Complex.re_add_im s, h]
  push_cast; ring

/-- **GRH: every nontrivial zero of `ζ` is a mode of the half-plane with eigenvalue `¼ + γ²`**: from `EveryCharacter`, for a
zero `s` of `ζ` that is not trivial and not `1`, `y ↦ y^s` satisfies `−y² f'' = (¼ + (Im s)²) f`, the eigenvalue is the spin
squared `s(1 − s)` of the rest rung's hole (`zeta_spin_of_grh`), its amplitude is `y^{spinAxis 2} = √y` (the left-over half) and
its phase `e^{i γ log y}`. On the proof path: the GRH root statement read as the spectrum of the rest rung. -/
theorem zeta_mode_of_grh (h : RH.AlpoClose.EveryCharacter) (s : ℂ) (hz : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) {y : ℝ} (hy : 0 < y) :
    -((y : ℂ) ^ 2) * deriv (deriv fun u : ℝ => (u : ℂ) ^ s) y = ((1 / 4 + s.im ^ 2 : ℝ) : ℂ) * (y : ℂ) ^ s ∧
      ‖(y : ℂ) ^ s‖ = y ^ RH.FoldOrbits.spinAxis 2 ∧ ‖(y : ℂ) ^ s‖ = Real.sqrt y ∧
      (y : ℂ) ^ s = (Real.sqrt y : ℂ) * Complex.exp (((s.im * Real.log y : ℝ) : ℂ) * Complex.I) := by
  have hre : s.re = 1 / 2 := RH.AlpoClose.riemannHypothesis_of_everyCharacter h s hz htriv h1
  refine ⟨?_, mode_on_line hre hy⟩
  rw [half_plane_mode s hy, (zeta_spin_of_grh h s hz htriv h1).1]

/-- **GRH: every zero in the strip of `L(s, χ)`, `χ` primitive, is a mode of the half-plane with eigenvalue `¼ + γ²`**, amplitude
`√y`. -/
theorem lfun_mode_of_grh (h : RH.AlpoClose.EveryCharacter) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : DirichletCharacter.LFunction χ ρ = 0) {y : ℝ}
    (hy : 0 < y) :
    -((y : ℂ) ^ 2) * deriv (deriv fun u : ℝ => (u : ℂ) ^ ρ) y = ((1 / 4 + ρ.im ^ 2 : ℝ) : ℂ) * (y : ℂ) ^ ρ ∧
      ‖(y : ℂ) ^ ρ‖ = Real.sqrt y := by
  have hre := RH.GRHWire.grhChi_of_everyCharacter h χ hχ ρ h0 h1 hz
  refine ⟨?_, (mode_on_line hre hy).2.1⟩
  rw [half_plane_mode ρ hy, (spin_of_half hre).1]

end RH.SpinReal
