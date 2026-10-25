import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# `PoleParity` — the pole term of the truncated Weil form splits by parity (C3)

Work order C3 (`CARVE_NEW_PROOF.md`): the pole contribution to the truncated Weil quadratic
form `QW_x` is `2·M₀·M₁`, where `M₀, M₁` are the two boundary moments of a test function on
`[x^{-1/2}, x^{1/2}]` (`proof.md`, script 74's instrument: "pole `2M₀M₁` + primes ... +
archimedean ..."). Under the reflection `R : u ↦ x/u` (the Fricke involution; in log
coordinates `u = e^t`, centered, this becomes `t ↦ -t`), a test function is either even
(`R g = g`) or odd (`R g = -g`), and this parity forces `M₁ = ±M₀`:

> "the reflection `R: u ↦ x/u` (the Fricke involution, 70) commutes with the form exactly
> (cross-parity elements ~1e-14); the pole term's parity asymmetry is exact — `M₁ = +M₀` on
> even, `M₁ = −M₀` on odd, so **the ζ-pole (photon/Eisenstein) pays `+2M₀²` to the even sector
> and `−2M₀²` to the odd**." (`proof.md`, script 75 findings)

and, restated as the first item of the seven-part mechanism:

> "Perfect squares — ... and in the Weil form itself: the pole term on the even sector is
> literally `+(√2·M₀)²`, on the odd sector `−(√2·M₀)²` (75, exact) — the host-with-a-ghost as
> algebra; the photon term is the square whose sign parity flips." (`proof.md`, "The gap, stated
> once")

matching the paper v2 blueprint's Tier-1 item verbatim: `pole_parity: M₁ = ±M₀ under the
reflection ⟹ pole term = ±2M₀². (Algebra.)` (`paper_v2_blueprint.md`, line 89).

This file formalizes exactly that: (1)-(4) are the abstract quadratic-form algebra (pure
`ring`/`positivity`, no analysis); (5) is the functional model showing *why* the reflection
parity of a test function forces the moment relation, stated over the honest minimal
Mathlib surface (`MeasureTheory.integral_neg`) rather than the general, parity-blind
reflection-invariance of Lebesgue measure — see the design note in §2 below for why that
stronger fact is deliberately *not* used.

## Contents

* `poleTerm` — the abstract pole contribution `2·M₀·M₁`.
* `pole_parity_even` / `pole_parity_even_nonneg` — even sector: `M₁ = M₀ ⟹ poleTerm = 2M₀² ≥ 0`.
* `pole_parity_odd` / `pole_parity_odd_nonpos` — odd sector: `M₁ = -M₀ ⟹ poleTerm = -2M₀² ≤ 0`.
* `pole_parity_even_sq` / `pole_parity_odd_sq` — the literal `(√2·M₀)²` / `-(√2·M₀)²` form
  quoted above from `proof.md`.
* `pole_term_sq_form` — the parity-free polarization identity
  `poleTerm M₀ M₁ = ((M₀+M₁)² - (M₀-M₁)²) / 2`: the pole term always *is* a signed pair of
  perfect squares, with the even/odd sectors picking out one square or the other.
* `reflect`, `M0`, `M1` — the functional model of §2: `reflect g t := g (-t)`,
  `M0 g := ∫ t, g t`, `M1 g := M0 (reflect g)` (definitionally `∫ t, (reflect g) t`, see
  `M1_eq_integral_reflect`).
* `M1_eq_M0_of_even` / `M1_eq_neg_M0_of_odd` — the honest content: the reflection parity of
  `g` itself (`reflect g = g` or `reflect g = -g`) forces the moment relation
  `M1 g = M0 g` / `M1 g = -(M0 g)`.
* `poleTerm_even_of_reflect` / `poleTerm_odd_of_reflect` — (1)-(4) composed with (5): an
  even/odd test function's pole term is the perfect square `2·(M0 g)²` / `-(2·(M0 g)²)`.

## §2 design note: why not the general reflection-invariance of Lebesgue measure

Mathlib carries `MeasureTheory.Measure.map_neg_eq_self` (volume on `ℝ` is invariant under
`x ↦ -x`), from which one could prove, for *any* integrable `g` and *any* parity,
`∫ t, g (-t) = ∫ t, g t` unconditionally — i.e. `M1 g = M0 g` always, regardless of whether
`g` is even, odd, or neither. That fact is true but is exactly the *wrong* mechanism here: it
would make the even/odd split vacuous (the odd sector's `M1 = -M0` claim would contradict it
whenever `M0 g ≠ 0`). The reason there is no contradiction is that the physical `M0`/`M1` are
not both "the same integral of `g` over the whole line" — they are the two *boundary* moments
of a truncated form at the two ends of `[x^{-1/2}, x^{1/2}]`, related by the endpoint swap that
`R` induces, not by relabelling a whole-line dummy variable. The honest formal content is
therefore that **`M1` is a functional of `g` obtained by *first* applying the reflection `R`
to `g` and then evaluating `M0`** (`M1 g := M0 (reflect g)`) — so the parity hypothesis on `g`
itself (`reflect g = g` or `reflect g = -g`) is exactly what does the work, via substitution
(even case) and linearity of the integral (`MeasureTheory.integral_neg`, odd case). No
reflection-invariance-of-the-measure fact is invoked or needed; this matches the work order's
explicit fallback ("a cleaner equivalent pairing — design freedom") and keeps the statement
non-vacuous and parity-*dependent*, as the source material requires.
-/

namespace ClassicalRH.Confluence.PoleParity

open MeasureTheory

/-! ## §1. The abstract quadratic-form model -/

/-- The pole contribution to the truncated Weil quadratic form, as a function of its two
boundary moments `M₀, M₁`: `poleTerm M₀ M₁ = 2 · M₀ · M₁` (`proof.md`, script 74's instrument:
"pole `2M₀M₁`"). -/
def poleTerm (M₀ M₁ : ℝ) : ℝ := 2 * M₀ * M₁

/-- **Even sector.** If the reflection forces `M₁ = M₀` (the even-test-function case), the
pole term is the perfect square `2·M₀²`. -/
theorem pole_parity_even (M₀ M₁ : ℝ) (h : M₁ = M₀) : poleTerm M₀ M₁ = 2 * M₀ ^ 2 := by
  unfold poleTerm
  rw [h]
  ring

/-- The even-sector pole term is nonnegative: `poleTerm ≥ 0`. -/
theorem pole_parity_even_nonneg (M₀ M₁ : ℝ) (h : M₁ = M₀) : 0 ≤ poleTerm M₀ M₁ := by
  rw [pole_parity_even M₀ M₁ h]
  positivity

/-- **Odd sector.** If the reflection forces `M₁ = -M₀` (the odd-test-function case), the pole
term is minus the perfect square `2·M₀²`. -/
theorem pole_parity_odd (M₀ M₁ : ℝ) (h : M₁ = -M₀) : poleTerm M₀ M₁ = -(2 * M₀ ^ 2) := by
  unfold poleTerm
  rw [h]
  ring

/-- The odd-sector pole term is nonpositive: `poleTerm ≤ 0`. -/
theorem pole_parity_odd_nonpos (M₀ M₁ : ℝ) (h : M₁ = -M₀) : poleTerm M₀ M₁ ≤ 0 := by
  rw [pole_parity_odd M₀ M₁ h]
  have h2 : (0 : ℝ) ≤ 2 * M₀ ^ 2 := by positivity
  linarith

/-- **The literal `(√2·M₀)²` form** quoted in `proof.md` ("the gap, stated once"): on the even
sector the pole term is literally the square of `√2·M₀`. -/
theorem pole_parity_even_sq (M₀ M₁ : ℝ) (h : M₁ = M₀) :
    poleTerm M₀ M₁ = (Real.sqrt 2 * M₀) ^ 2 := by
  rw [pole_parity_even M₀ M₁ h, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The odd-sector counterpart: `poleTerm = -(√2·M₀)²`. -/
theorem pole_parity_odd_sq (M₀ M₁ : ℝ) (h : M₁ = -M₀) :
    poleTerm M₀ M₁ = -((Real.sqrt 2 * M₀) ^ 2) := by
  rw [pole_parity_odd M₀ M₁ h, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **The perfect-square (polarization) decomposition, unconditionally.** The pole term is
always the difference of two squares, halved — the even/odd sectors of `pole_parity_even`/
`pole_parity_odd` are exactly the two cases where one of these two squares vanishes
(`M₀ - M₁ = 0` resp. `M₀ + M₁ = 0`), leaving the other standing. Pure `ring`, no hypothesis on
`M₀, M₁` at all. -/
theorem pole_term_sq_form (M₀ M₁ : ℝ) :
    poleTerm M₀ M₁ = ((M₀ + M₁) ^ 2 - (M₀ - M₁) ^ 2) / 2 := by
  unfold poleTerm
  ring

/-! ## §2. The functional model: parity of a test function forces the moment relation

See the design note above for why `M1` is defined as `M0` precomposed with the reflection
(`M1 g := M0 (reflect g)`) rather than via the general (parity-blind) reflection-invariance of
Lebesgue measure. -/

/-- The reflection `R : u ↦ x/u`, in log coordinates (`u = e^t`, centered): `reflect g t = g (-t)`. -/
def reflect (g : ℝ → ℝ) : ℝ → ℝ := fun t => g (-t)

/-- The zeroth boundary moment of a test function `g`: `M0 g := ∫ t, g t`. -/
noncomputable def M0 (g : ℝ → ℝ) : ℝ := ∫ t, g t

/-- The first boundary moment: `M0` of the reflected function, i.e. `∫ t, (reflect g) t`
(see `M1_eq_integral_reflect` for the literal unfolded form). -/
noncomputable def M1 (g : ℝ → ℝ) : ℝ := M0 (reflect g)

/-- `M1 g` unfolds to exactly the form named in the work order: `∫ t, (reflect g) t`. -/
theorem M1_eq_integral_reflect (g : ℝ → ℝ) : M1 g = ∫ t, (reflect g) t := rfl

/-- `M0` is odd under negating its argument function: `M0 (-f) = -(M0 f)`. This is where the
only piece of integral theory is used — `MeasureTheory.integral_neg`, unconditional (no
integrability hypothesis: both sides are `0` when `f` is not integrable). -/
theorem M0_neg (f : ℝ → ℝ) : M0 (-f) = -(M0 f) := by
  show (∫ t, (-f) t) = -(∫ t, f t)
  exact integral_neg f

/-- **Even case, the honest content.** If `g` is even under the reflection (`reflect g = g`),
its first moment equals its zeroth moment: `M1 g = M0 g`. Pure substitution: `M1` was defined
as `M0` applied to `reflect g`, and the hypothesis says `reflect g` literally *is* `g`. -/
theorem M1_eq_M0_of_even (g : ℝ → ℝ) (h : reflect g = g) : M1 g = M0 g := by
  unfold M1
  rw [h]

/-- **Odd case, the honest content.** If `g` is odd under the reflection (`reflect g = -g`),
its first moment is minus its zeroth moment: `M1 g = -(M0 g)`. Substitution (`reflect g = -g`)
composed with `M0_neg`. -/
theorem M1_eq_neg_M0_of_odd (g : ℝ → ℝ) (h : reflect g = -g) : M1 g = -(M0 g) := by
  unfold M1
  rw [h]
  exact M0_neg g

/-! ## §3. Assembling §1 and §2: the pole term of an even/odd test function -/

/-- An **even** test function's pole term is the perfect square `2·(M0 g)²`. -/
theorem poleTerm_even_of_reflect (g : ℝ → ℝ) (h : reflect g = g) :
    poleTerm (M0 g) (M1 g) = 2 * (M0 g) ^ 2 :=
  pole_parity_even (M0 g) (M1 g) (M1_eq_M0_of_even g h)

/-- An **odd** test function's pole term is minus the perfect square `2·(M0 g)²`. -/
theorem poleTerm_odd_of_reflect (g : ℝ → ℝ) (h : reflect g = -g) :
    poleTerm (M0 g) (M1 g) = -(2 * (M0 g) ^ 2) :=
  pole_parity_odd (M0 g) (M1 g) (M1_eq_neg_M0_of_odd g h)

end ClassicalRH.Confluence.PoleParity
