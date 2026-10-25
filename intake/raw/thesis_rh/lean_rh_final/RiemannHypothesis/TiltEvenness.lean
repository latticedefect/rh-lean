import RiemannHypothesis.WeilForm

/-!
# The σ-tilt, Ward half: τ-evenness of the tilted Weil functional

The tilt `g_τ(w) := g(w)·e^{τw}` (the Rankin / moving-sieve tilt; ledger H-228) is the
σ-motion of the window: in the Mellin coordinate `s = ½ + c + iτ` it slides the line off
`Re s = ½`. Tilting **breaks evenness of the window**, so the tree's even-window form
(`WeilForm.weilForm`, valid because `M₀ = M₁` for even `g`) is no longer the right object:
the pole term must carry the *pair* `M(−½)·M(+½)` and the archimedean term the *full*
transform square `|ĝ_τ|² = C² + S²` rather than `C²` alone.

What is proved here is the **Ward half of the σ-tilt physics**: every ingredient of the
corrected tilted functional, and hence the functional itself, is **even in `τ`** for an even
window. The tilt direction is unoriented — `τ` and `−τ` cost the same — so `τ = 0` is a
critical point of the tilted functional. That is the σ-line's Ward protection, written in
the kernel.

## The five substitutions

Everything is one measure-preserving change of variables on the line, unconditional in
Mathlib's Bochner convention (`MeasureTheory.integral_neg_eq_self`,
`MeasureTheory.integral_sub_right_eq_self` — no integrability hypothesis is needed, and none
is assumed):

* `tiltMoment_neg` — `w ↦ −w` sends `M_{−τ}(c)` to `M_τ(−c)`: the tilt's sign is the
  moment's mirror. (Real twin of `ExplicitFormula.mellinWindow_reflect`.)
* `tiltPole_even` — the two members of the pole pair swap; the product is fixed.
* `tiltCosPart_even` / `tiltSinPart_neg` — `w ↦ −w` fixes `cos`, flips `sin`; hence
  `tiltTransformSq_even` (the square kills the sign — the transform square is the
  τ-even object, the cosine transform alone is not).
* `tiltAutocorr_even` — the composite `w ↦ −w − u` (reflection then translation):
  `e^{−τw}e^{−τ(w+u)} ↦ e^{τ(w+u)}e^{τw}`, with evenness of `g` supplying
  `g(−w−u) = g(w+u)` and `g(−w) = g(w)`.
* `tiltWeilForm_even` — the assembly: pole + arch integral + prime comb, congruence under
  the set integral and under the Finset sum.

## Compatibility with the tree's even-window form

`tiltWeilForm g 0 x = weilForm x g` (`tiltWeilForm_zero`) for even `g`: at `τ = 0` the pole
pair collapses to `2M₀²` (`tiltPole_zero`, i.e. `M₁ = M₀`), the sine part vanishes
(`tiltSinPart_zero` — the `τ = 0` instance of the sign flip), and the tilted autocorrelation
is the plain one. So this file is a strict extension of `WeilForm.lean`, not a competitor.

Provenance: reduction stands on Mathlib `MeasureTheory/Group/Integral.lean`
(`integral_inv_eq_self`, `@[to_additive] → integral_neg_eq_self`) and its
`integral_sub_right_eq_self` sibling; templates `ExplicitFormula.mellinWindow_reflect`
(line 141) and `WeilForm.autocorr_neg` (line 155). Sphere-packing corpus searched
(`integral_comp_neg`, `integral_neg_eq_self`, `measurePreserving_neg`, `neg_eq_self`,
`Laplace`, `Even`): no reflection-invariance reduction there — its `Laplace` files are the
d24 magic function's contour asymptotics. Additive only; nothing existing is touched.
Tier: Theorem-grade (composes Mathlib; standard three axioms).
-/

namespace RiemannHypothesis

open MeasureTheory
open scoped ArithmeticFunction

/-! ## The tilted ingredients -/

/-- `M_τ(c) = ∫ g(w) e^{(τ+c)w} dw` — the **tilted moment** at tilt `τ` and exponent `c`.
The pole *pair* of the tilted functional is `M_τ(−½)`, `M_τ(+½)`; for `τ = 0` and even `g`
they coincide and give back `poleMoment`. -/
noncomputable def tiltMoment (g : ℝ → ℝ) (τ c : ℝ) : ℝ := ∫ w, g w * Real.exp ((τ + c) * w)

/-- `P_τ(g) = 2·M_τ(−½)·M_τ(+½)` — the **tilted pole term**, the pole *pair*. Under the tilt
the two poles of `ζ`'s completed form no longer contribute equal moments, so the even-window
square `2M₀²` must be replaced by this product. -/
noncomputable def tiltPole (g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  2 * tiltMoment g τ (-(1 / 2)) * tiltMoment g τ (1 / 2)

/-- `|ĝ_τ(t)|² = (∫ g e^{τw} cos tw)² + (∫ g e^{τw} sin tw)²` — the **full transform square**
of the tilted window. For an even untilted window the sine part vanishes and this is
`cosTransform g t ^ 2`; under tilt both parts are live. -/
noncomputable def tiltTransformSq (g : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  (∫ w, g w * Real.exp (τ * w) * Real.cos (t * w)) ^ 2
    + (∫ w, g w * Real.exp (τ * w) * Real.sin (t * w)) ^ 2

/-- `A_{g_τ}(u) = ∫ g_τ(w) g_τ(w+u) dw` — the **tilted autocorrelation**, the matter leg's
kernel. -/
noncomputable def tiltAutocorr (g : ℝ → ℝ) (τ u : ℝ) : ℝ :=
  ∫ w, (g w * Real.exp (τ * w)) * (g (w + u) * Real.exp (τ * (w + u)))

/-! ## The reflection lemmas -/

/-- **The tilt's sign is the moment's mirror**: `M_{−τ}(c) = M_τ(−c)` for an even window,
by `w ↦ −w`. The real-exponent twin of `ExplicitFormula.mellinWindow_reflect`. -/
theorem tiltMoment_neg (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (τ c : ℝ) :
    tiltMoment g (-τ) c = tiltMoment g τ (-c) := by
  unfold tiltMoment
  have h := MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => g w * Real.exp ((τ + -c) * w)) MeasureTheory.volume
  simp only at h
  rw [← h]
  congr 1
  funext w
  rw [hg w, show (τ + -c) * -w = (-τ + c) * w from by ring]

/-- **The pole pair is τ-even**: reversing the tilt swaps `M_τ(−½)` and `M_τ(+½)`, and the
product is symmetric. -/
theorem tiltPole_even (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (τ : ℝ) :
    tiltPole g (-τ) = tiltPole g τ := by
  unfold tiltPole
  rw [tiltMoment_neg g hg τ (-(1 / 2)), tiltMoment_neg g hg τ (1 / 2), neg_neg]
  ring

/-- **The cosine part is τ-even**: `w ↦ −w` fixes `cos` and flips the tilt. -/
theorem tiltCosPart_even (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (τ t : ℝ) :
    (∫ w, g w * Real.exp (-τ * w) * Real.cos (t * w))
      = ∫ w, g w * Real.exp (τ * w) * Real.cos (t * w) := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => g w * Real.exp (τ * w) * Real.cos (t * w)) MeasureTheory.volume
  simp only at h
  rw [← h]
  congr 1
  funext w
  rw [hg w, show τ * -w = -τ * w from by ring, show t * -w = -(t * w) from by ring,
    Real.cos_neg]

/-- **The sine part is τ-odd**: `w ↦ −w` flips both the tilt and `sin`. This is the whole
reason the tilted functional must carry the *square modulus* `C² + S²` rather than `C²`. -/
theorem tiltSinPart_neg (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (τ t : ℝ) :
    (∫ w, g w * Real.exp (-τ * w) * Real.sin (t * w))
      = -∫ w, g w * Real.exp (τ * w) * Real.sin (t * w) := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => g w * Real.exp (τ * w) * Real.sin (t * w)) MeasureTheory.volume
  simp only at h
  rw [← h, ← MeasureTheory.integral_neg]
  congr 1
  funext w
  rw [hg w, show τ * -w = -τ * w from by ring, show t * -w = -(t * w) from by ring,
    Real.sin_neg]
  ring

/-- **The transform square is τ-even**: the sign the sine part picks up dies in the square.
The Ward statement for the archimedean leg. -/
theorem tiltTransformSq_even (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (τ t : ℝ) :
    tiltTransformSq g (-τ) t = tiltTransformSq g τ t := by
  unfold tiltTransformSq
  rw [tiltCosPart_even g hg τ t, tiltSinPart_neg g hg τ t, neg_pow]
  simp

/-- **The tilted autocorrelation is τ-even**: the composite substitution `w ↦ −w − u`
(reflection followed by translation) carries `e^{−τw}e^{−τ(w+u)}` to `e^{τ(w+u)}e^{τw}`,
while evenness of `g` supplies `g(−w−u) = g(w+u)` and `g(−w−u+u) = g(w)`. The Ward statement
for the prime leg. -/
theorem tiltAutocorr_even (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (τ u : ℝ) :
    tiltAutocorr g (-τ) u = tiltAutocorr g τ u := by
  unfold tiltAutocorr
  set F : ℝ → ℝ := fun w => g w * Real.exp (τ * w) * (g (w + u) * Real.exp (τ * (w + u)))
    with hF
  have hpt : ∀ w : ℝ,
      g w * Real.exp (-τ * w) * (g (w + u) * Real.exp (-τ * (w + u))) = F (-w - u) := by
    intro w
    have e1 : -w - u = -(w + u) := by ring
    have e2 : -(w + u) + u = -w := by ring
    simp only [hF, e1, e2, hg (w + u), hg w]
    rw [show τ * -(w + u) = -τ * (w + u) from by ring, show τ * -w = -τ * w from by ring]
    ring
  calc (∫ w, g w * Real.exp (-τ * w) * (g (w + u) * Real.exp (-τ * (w + u))))
      = ∫ w, F (-w - u) := by simp only [hpt]
    _ = ∫ w, F (w - u) := by
        simpa using
          MeasureTheory.integral_neg_eq_self (fun w : ℝ => F (w - u)) MeasureTheory.volume
    _ = ∫ w, F w := MeasureTheory.integral_sub_right_eq_self F u

/-- **`M₁ = M₀` for an even window**: at zero tilt the pole pair collapses to the tree's
perfect square `2·poleMoment²`. -/
theorem tiltPole_zero (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) :
    tiltPole g 0 = 2 * poleMoment g ^ 2 := by
  have h0 : tiltMoment g 0 (-(1 / 2)) = poleMoment g := by
    unfold tiltMoment poleMoment
    congr 1
    funext w
    rw [show (0 + -(1 / 2 : ℝ)) * w = -w / 2 from by ring]
  have h1 : tiltMoment g 0 (1 / 2) = poleMoment g := by
    have h := tiltMoment_neg g hg 0 (1 / 2)
    rw [neg_zero] at h
    rw [h, h0]
  unfold tiltPole
  rw [h0, h1]
  ring

/-! ## The tilted functional and its τ-evenness -/

/-- The **tilted prime comb** `Σ_{n≤x} Λ(n) n^{−1/2} A_{g_τ}(log n)` — the same Finset shape
as `primeComb`, with the tilted autocorrelation in place of the plain one. -/
noncomputable def tiltComb (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * tiltAutocorr g τ (Real.log (n : ℝ))

/-- **The tilted Weil form**
`W_x(g_τ) = 2M_τ(−½)M_τ(+½) + (1/π)∫₀^∞ |ĝ_τ(t)|² k(t) dt − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_{g_τ}(log n)`.

The pole *pair* and the *full* transform square are the two corrections forced by the tilt
(the even-window collapse `M₁ = M₀`, `S = 0` is `tiltWeilForm_zero`). Parentheses around the
`Ioi` integral are load-bearing, as in `weilForm` (`WeilForm.lean:99`). -/
noncomputable def tiltWeilForm (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  tiltPole g τ
    + (1 / Real.pi) * (∫ t in Set.Ioi (0 : ℝ), tiltTransformSq g τ t * archKernel t)
    - 2 * tiltComb g τ x

/-- **The tilted comb is τ-even** — termwise from `tiltAutocorr_even`. -/
theorem tiltComb_even (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (τ x : ℝ) :
    tiltComb g (-τ) x = tiltComb g τ x := by
  unfold tiltComb
  exact Finset.sum_congr rfl fun n _ => by rw [tiltAutocorr_even g hg τ]

/-- **THE WARD HALF OF THE σ-TILT**: the tilted Weil functional is even in the tilt,
`W_x(g_{−τ}) = W_x(g_τ)`, for every even window and every level. Leg by leg: the pole pair
swaps (`tiltPole_even`), the transform square eats the sine's sign (`tiltTransformSq_even`),
and the tilted autocorrelation is reflection-invariant (`tiltAutocorr_even`).

The tilt direction is unoriented: moving off `Re s = ½` costs the same either way, so `τ = 0`
is a symmetric point of the functional. No integrability hypothesis is used — the underlying
changes of variables are unconditional in Mathlib's Bochner convention. -/
theorem tiltWeilForm_even (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (τ x : ℝ) :
    tiltWeilForm g (-τ) x = tiltWeilForm g τ x := by
  have hint : (∫ t in Set.Ioi (0 : ℝ), tiltTransformSq g (-τ) t * archKernel t)
      = ∫ t in Set.Ioi (0 : ℝ), tiltTransformSq g τ t * archKernel t := by
    simp only [tiltTransformSq_even g hg τ]
  unfold tiltWeilForm
  rw [tiltPole_even g hg τ, hint, tiltComb_even g hg τ]

/-- The window-class form of the Ward statement: at any level, on any window. -/
theorem tiltWeilForm_even_window (x : ℝ) (g : ℝ → ℝ) (hw : IsWindow x g) (τ : ℝ) :
    tiltWeilForm g (-τ) x = tiltWeilForm g τ x :=
  tiltWeilForm_even g hw.even τ x

/-! ## Compatibility: the tilt at `τ = 0` is the tree's even-window form -/

/-- **The sine part vanishes at zero tilt** — the `τ = 0` instance of the sign flip
(`S = −S`). This is why the even-window `weilForm` can carry `cosTransform²` alone. -/
theorem tiltSinPart_zero (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (t : ℝ) :
    (∫ w, g w * Real.exp ((0 : ℝ) * w) * Real.sin (t * w)) = 0 := by
  have h := tiltSinPart_neg g hg 0 t
  rw [neg_zero] at h
  linarith

/-- At zero tilt the transform square is the even window's `ĝ(t)²`. -/
theorem tiltTransformSq_zero (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (t : ℝ) :
    tiltTransformSq g 0 t = cosTransform g t ^ 2 := by
  unfold tiltTransformSq cosTransform
  rw [tiltSinPart_zero g hg t]
  simp

/-- At zero tilt the tilted autocorrelation is the plain one (no evenness needed). -/
theorem tiltAutocorr_zero (g : ℝ → ℝ) (u : ℝ) : tiltAutocorr g 0 u = autocorr g u := by
  unfold tiltAutocorr autocorr
  simp

/-- At zero tilt the tilted comb is `primeComb`. -/
theorem tiltComb_zero (g : ℝ → ℝ) (x : ℝ) : tiltComb g 0 x = primeComb x g := by
  unfold tiltComb primeComb
  exact Finset.sum_congr rfl fun n _ => by rw [tiltAutocorr_zero]

/-- **The tilt is a strict extension of the even-window form**: `W_x(g_0) = W_x(g)`. Pole
pair collapses to the perfect square, sine part dies, comb is the plain comb. -/
theorem tiltWeilForm_zero (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (x : ℝ) :
    tiltWeilForm g 0 x = weilForm x g := by
  have hint : (∫ t in Set.Ioi (0 : ℝ), tiltTransformSq g 0 t * archKernel t)
      = ∫ t in Set.Ioi (0 : ℝ), cosTransform g t ^ 2 * archKernel t := by
    simp only [tiltTransformSq_zero g hg]
  unfold tiltWeilForm weilForm
  rw [tiltPole_zero g hg, hint, tiltComb_zero]

end RiemannHypothesis
