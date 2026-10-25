import ClassicalRH.Confluence.ExplicitFormulaWindows
import ClassicalRH.Confluence.Transport

/-!
# `ExplicitFormulaAxiom` — the W2 split's smaller cite

The explicit formula on windows: the Weil form equals the zero-side sum of the window's
transform over the nontrivial zeros. With this in hand, `stability_of_rh` derives the
converse half of the Stability criterion (RH ⟹ Stability) as a theorem, from the PROVED
`zeroTransform_sq` / `mellinWindow_critical` of `ExplicitFormulaWindows` alone.
-/

namespace ClassicalRH.Confluence.ExplicitFormulaAxiom

open ClassicalRH.Confluence

/-- **THE EXPLICIT FORMULA ON WINDOWS (axiom — the W2 split's smaller cite).**
The Weil form equals the zero-side sum of the window's transform over the nontrivial
zeros — POLE INSIDE weilForm, no subtraction: the convention was ADJUDICATED
EMPIRICALLY before this statement was written (receipt 152: the bump window balances
to seven digits with the zero-sum alone, and either ±2M₀² shift misses by twelve
orders of magnitude). Summability is carried in the axiom — the zero-density input,
the W3 gap. Classical content: Guinand 1948 / Weil 1952. -/
axiom explicit_formula_windows :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, StabilityTheorem.IsWindow x g →
      Summable (fun ρ : {s : ℂ // Transport.IsNontrivialZero s} =>
        (ExplicitFormulaWindows.zeroTransform g ρ.1).re) ∧
      StabilityTheorem.weilForm x g =
        ∑' ρ : {s : ℂ // Transport.IsNontrivialZero s},
          (ExplicitFormulaWindows.zeroTransform g ρ.1).re

/-- **RH ⟹ Stability — the criterion's converse half, now a THEOREM.** If every
nontrivial zero is on the line, each zero-side term is the square of a real number
(the PROVED `zeroTransform_sq` + `mellinWindow_critical`), hence nonnegative, hence
the Weil form is nonnegative on every window. The forward half (stability ⟹ RH)
remains the cite `weil_criterion_windows`; this half is derived. -/
theorem stability_of_rh
    (hRH : ∀ s : ℂ, Transport.IsNontrivialZero s → s.re = 1 / 2) :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, StabilityTheorem.IsWindow x g →
      0 ≤ StabilityTheorem.weilForm x g := by
  intro x hx g hg
  obtain ⟨_hsum, heq⟩ := explicit_formula_windows x hx g hg
  rw [heq]
  apply tsum_nonneg
  intro ρ
  set τ : ℝ := ρ.1.im with hτ
  have hρeq : ρ.1 = (1 / 2 : ℂ) + (τ : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hRH ρ.1 ρ.2]
    · simp [hτ]
  have hzt : ExplicitFormulaWindows.zeroTransform g ρ.1
      = (ExplicitFormulaWindows.mellinWindow g ρ.1) ^ 2 :=
    ExplicitFormulaWindows.zeroTransform_sq x g hg ρ.1
  have hmw : ExplicitFormulaWindows.mellinWindow g ρ.1 = (StabilityTheorem.cosTransform g τ : ℂ) := by
    rw [hρeq]
    exact ExplicitFormulaWindows.mellinWindow_critical x g hg τ
  rw [hzt, hmw]
  have : ((StabilityTheorem.cosTransform g τ : ℂ) ^ 2).re
      = StabilityTheorem.cosTransform g τ ^ 2 := by
    norm_cast
  rw [this]
  exact sq_nonneg _

/-! ## The finite knife mechanism (receipt 153, formalized)

The zero-side sum splits as `t + r`: `t` the off-line conjugate pair's payment,
`r` the remainder (everything else). If `t` is negative enough to beat a finite
bound on `r`, the total is negative — pure arithmetic on the split, independent
of what `t` and `r` actually are. The substantive content lives in
`offline_payment_neg_iff`: an off-line point's payment `Re(zeroTransform)` CAN be
negative (`Re((a+bi)²) = a² − b²`), unlike on-line payments, which
`ExplicitFormulaAxiom.stability_of_rh` shows are always squares of reals — the
knife's mechanism is exactly the sign this square-vs-nonsquare split forces
open. -/

/-- **The finite knife mechanism** (receipt 153, formalized): under the explicit
formula, if the zero set consists of an off-line conjugate pair whose payment is
negative enough to beat a finite bound on everything else, the Weil form is negative.
Stated as pure arithmetic on the zero-side sum: if the total = t + r with the
off-line pair's payment t < 0 and the remainder r < −t, then the total < 0. -/
theorem knife_of_dominant_offline_payment
    {t r W : ℝ} (hW : W = t + r) (_ht : t < 0) (hr : r < -t) : W < 0 := by
  rw [hW]; linarith

/-- An off-line point's payment is the real part of a genuine complex square —
it CAN be negative (unlike on-line payments, which are squares of reals by
`mellinWindow_critical`). The knife's mechanism: Re((a+bi)²) = a² − b² < 0 iff
|b| > |a|. -/
theorem offline_payment_neg_iff (x : ℝ) (g : ℝ → ℝ) (hg : StabilityTheorem.IsWindow x g)
    (ρ : ℂ) :
    (ExplicitFormulaWindows.zeroTransform g ρ).re < 0 ↔
      |(ExplicitFormulaWindows.mellinWindow g ρ).re| <
        |(ExplicitFormulaWindows.mellinWindow g ρ).im| := by
  rw [ExplicitFormulaWindows.zeroTransform_sq x g hg ρ]
  set z := ExplicitFormulaWindows.mellinWindow g ρ with hz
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

end ClassicalRH.Confluence.ExplicitFormulaAxiom
