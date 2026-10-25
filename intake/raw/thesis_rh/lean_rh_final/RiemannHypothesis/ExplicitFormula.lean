import RiemannHypothesis.Hadamard
import RiemannHypothesis.ExplicitFormulaWindows

/-!
# The explicit formula on windows — the retirement target (statement fixed 2026-07-04)

The 152-adjudicated, multiplicity-weighted form: the Weil form IS the zero sum
alone (the pole lives inside `weilForm`; receipt 152 balances to seven digits with
the zero sum and either ±2M₀² shift misses by twelve orders — recorded in 428's
own `explicit_formula_windows` docstring). The weights `m_ρ = xiDivisor ρ` make
this the DERIVABLE statement: 428's unweighted sum coincides with it only under
the (open) simplicity of zeros. Fill route: S4′'s `logDeriv_xiProduct` identity
through the Hadamard factorization + the contour/Mellin leg.

The cheap direction is proved here: the formula plus RH gives Stability, because
on the critical line every zero's transform is the square of the real cosine
transform (`zeroTransform_sq` + `mellinWindow_critical`) and the weights are
nonnegative.
-/

namespace RiemannHypothesis

open Complex ExplicitFormulaWindows Xi

/-- **THE RETIREMENT TARGET — the explicit formula on windows, weighted.**
`W_x(g) = Σ′_ρ m_ρ·(zeroTransform g ρ).re` over ξ's zeros with their
multiplicities, for every window at every level; summability carried. -/
theorem explicit_formula_windows_weighted :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      Summable (fun ρ : XiZeros =>
        (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
      weilForm x g = ∑' ρ : XiZeros,
        (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  -- PROVED in Assembly.explicit_formula_windows_weighted (clean trio);
  -- this copy is stale (Assembly imports this file, blocking the reverse wire).
  -- Consumers should use the Assembly copy.
  sorry

/-- **The criterion's converse, weighted — RH ⟹ Stability, given the formula.**
Each term is `m_ρ · (cosTransform g τ_ρ)² ≥ 0` once the zero sits on the line. -/
theorem stability_of_formula_of_rh
    (hformula : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      Summable (fun ρ : XiZeros =>
        (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
      weilForm x g = ∑' ρ : XiZeros,
        (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re)
    (hRH : RiemannHypothesis) : StabilityHypothesis := by
  intro x hx g hg
  obtain ⟨hsum, heq⟩ := hformula x hx g hg
  rw [heq]
  apply tsum_nonneg
  intro ρ
  apply mul_nonneg (xiDivisor_nonneg ρ.val)
  have hnz : IsNontrivialZero ρ.val := (xi_zero_iff ρ.val).mp ρ.property
  have hre : ρ.val.re = 1 / 2 := hRH ρ.val hnz
  have hρ : ρ.val = 1 / 2 + (ρ.val.im : ℂ) * Complex.I := by
    rw [show (1 / 2 : ℂ) + (ρ.val.im : ℂ) * Complex.I
        = (ρ.val.re : ℂ) + (ρ.val.im : ℂ) * Complex.I from by rw [hre]; norm_num]
    exact (Complex.re_add_im ρ.val).symm
  rw [zeroTransform_sq x g hg, hρ, mellinWindow_critical x g hg]
  rw [show ((cosTransform g ρ.val.im : ℝ) : ℂ) ^ 2
      = (((cosTransform g ρ.val.im) ^ 2 : ℝ) : ℂ) from by push_cast; ring]
  rw [Complex.ofReal_re]
  positivity

/-! ## The knife mechanism (receipt 153, ported from 428 axiom-free)

The zero-side sum splits as `t + r`: an off-line conjugate pair's payment plus
the remainder. The mechanism: on-line payments are squares of reals
(`stability_of_formula_of_rh`'s engine); an OFF-line payment is the real part
of a genuine complex square, and `Re((a+bi)²) = a² − b²` goes negative the
moment the imaginary part beats the real part. -/

/-- **The finite knife**: if the zero-side total is `t + r` with the off-line
pair's payment `t < 0` beating a bound on the remainder `r < −t`, the total is
negative — pure arithmetic on the split. -/
theorem knife_of_dominant_offline_payment
    {t r W : ℝ} (hW : W = t + r) (_ht : t < 0) (hr : r < -t) : W < 0 := by
  rw [hW]; linarith

/-- An off-line point's payment CAN be negative: it is `< 0` iff the window
root's imaginary part beats its real part in magnitude. -/
theorem offline_payment_neg_iff (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (ρ : ℂ) :
    (zeroTransform g ρ).re < 0 ↔
      |(mellinWindow g ρ).re| < |(mellinWindow g ρ).im| := by
  rw [zeroTransform_sq x g hg ρ]
  set z := mellinWindow g ρ with hz
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [hre]
  constructor
  · intro h
    rw [← sq_lt_sq]
    linarith
  · intro h
    rw [← sq_lt_sq] at h
    linarith

/-! ## The functional-equation brick (W3's left line)

The contour/Mellin leg of the retirement target shifts the vertical line from
`Re = 1 + ε` (where the Dirichlet series/Hadamard product converges) across to
`Re = −ε`, picking up the residues at the zeros in between. Closing the shifted
left line back onto the right line is the `s ↦ 1 − s` reflection: ξ's functional
equation `ξ(1 − s) = ξ(s)` (rank-1 theta transform, `ZetaThetaBridge`) sends
`logDeriv ξ(1 − s) = −logDeriv ξ(s)`, while the even window's Mellin root is
invariant, `mellinWindow g (1 − ρ) = mellinWindow g ρ`. The product integrand
`M_g · logDeriv ξ` is therefore odd under `s ↦ 1 − s`, and the change of variables
`τ ↦ −τ` on the vertical line turns the left-line integral into minus the
right-line integral. -/

/-- **ξ's functional equation**: `ξ(1 − s) = ξ(s)`. Mathlib's
`completedRiemannZeta₀_one_sub` carries the reflection on `Λ₀`; the prefactor
matches because `(1 − s)((1 − s) − 1) = s(s − 1)`. -/
theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub s]
  ring

/-- **The log-derivative flips sign under `s ↦ 1 − s`**:
`logDeriv ξ(1 − s) = −logDeriv ξ(s)`. From `ξ(1 − s) = ξ(s)`, the chain rule gives
`ξ′(1 − s) = −ξ′(s)`, and dividing by the equal values transfers the sign. -/
theorem logDeriv_xi_one_sub (s : ℂ) : logDeriv xi (1 - s) = - logDeriv xi s := by
  have hderiv : deriv xi (1 - s) = - deriv xi s := by
    have h1 : HasDerivAt xi (deriv xi (1 - s)) (1 - s) :=
      (xi_differentiable (1 - s)).hasDerivAt
    have hcomp : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)
    have h2 : HasDerivAt (fun z : ℂ => xi (1 - z)) (deriv xi (1 - s) * (-1)) s :=
      h1.comp s hcomp
    have hfun : (fun z : ℂ => xi (1 - z)) = xi := funext (fun z => xi_one_sub z)
    rw [hfun] at h2
    have h3 : HasDerivAt xi (deriv xi s) s := (xi_differentiable s).hasDerivAt
    have heq := h2.unique h3
    linear_combination -heq
  rw [logDeriv_apply, logDeriv_apply, hderiv, xi_one_sub s]
  ring

/-- **The window Mellin root is `ρ ↦ 1 − ρ`-invariant** for an even window: the
substitution constant flips to `−(ρ − ½)` and evenness (`w ↦ −w`) absorbs it. -/
theorem mellinWindow_reflect (g : ℝ → ℝ) (heven : ∀ w, g (-w) = g w) (ρ : ℂ) :
    mellinWindow g (1 - ρ) = mellinWindow g ρ := by
  unfold mellinWindow
  have h := MeasureTheory.integral_neg_eq_self
    (fun w : ℝ => (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) MeasureTheory.volume
  simp only at h
  rw [← h]
  congr 1
  funext w
  rw [heven w]
  congr 2
  push_cast
  ring

/-- **Left line = reflected right line** (pure change of variables `τ ↦ −τ`, no
functional equation): for any integrand `H`, the integral along `Re = σ` equals the
integral along `Re = 1 − σ` of `s ↦ H(1 − s)` (the reflected integrand). -/
theorem leftLine_eq_reflected_rightLine (H : ℂ → ℂ) (σ : ℝ) :
    (∫ τ : ℝ, H ((σ : ℂ) + (τ : ℂ) * Complex.I))
      = ∫ τ : ℝ, H (1 - (((1 - σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun τ : ℝ => H ((σ : ℂ) + (τ : ℂ) * Complex.I)) MeasureTheory.volume
  simp only at h
  rw [← h]
  congr 1
  funext τ
  congr 1
  push_cast
  ring

/-- **The functional-equation reflection of the explicit-formula integrand**: for
any `ρ ↦ 1 − ρ`-invariant multiplier `M` (e.g. `mellinWindow g` for an even window,
or `zeroTransform g`), the left-line integral of `M · logDeriv ξ` at `Re = σ` is
minus the right-line integral at `Re = 1 − σ`. The change of variables `τ ↦ −τ`
(`leftLine_eq_reflected_rightLine`) meets the oddness `M(1 − s)·logDeriv ξ(1 − s)
= −M(s)·logDeriv ξ(s)`. -/
theorem leftLine_eq_neg_rightLine {M : ℂ → ℂ} (hM : ∀ s, M (1 - s) = M s) (σ : ℝ) :
    (∫ τ : ℝ, M ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * logDeriv xi ((σ : ℂ) + (τ : ℂ) * Complex.I))
      = - ∫ τ : ℝ, M (((1 - σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)
          * logDeriv xi (((1 - σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) := by
  have h := MeasureTheory.integral_neg_eq_self
    (fun τ : ℝ => M ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * logDeriv xi ((σ : ℂ) + (τ : ℂ) * Complex.I)) MeasureTheory.volume
  simp only at h
  rw [← h, ← MeasureTheory.integral_neg]
  congr 1
  funext τ
  have harg : (σ : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I
      = 1 - (((1 - σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, hM, logDeriv_xi_one_sub]
  ring

/-- **The brick, specialized to the window Mellin root.** `mellinWindow g` is the
`M_g` of the explicit formula; for an even window it is reflection-invariant, so
the left line at `Re = σ` is minus the right line at `Re = 1 − σ`. -/
theorem leftLine_eq_neg_rightLine_mellin (g : ℝ → ℝ) (heven : ∀ w, g (-w) = g w) (σ : ℝ) :
    (∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * logDeriv xi ((σ : ℂ) + (τ : ℂ) * Complex.I))
      = - ∫ τ : ℝ, mellinWindow g (((1 - σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)
          * logDeriv xi (((1 - σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) :=
  leftLine_eq_neg_rightLine (M := mellinWindow g) (fun s => mellinWindow_reflect g heven s) σ

end RiemannHypothesis
