/-
# Annihilator — polynomial multipliers on windows: the knife's free dressing

Piece A of the ANNIHILATOR KNIFE (ledger 2026-07-11, design fixed;
main session's hands). Differentiation is a Mellin multiplier:
`M(g', ρ) = −(ρ−½)·M(g, ρ)` (integration by parts, boundaries free by
compact support), so real even polynomials `P((ρ−½)²)` act on windows
as even-order differential operators — parity, smoothness, and support
all preserved. Consequence (pieces B/C, next): the FINITE local danger
set of any off-line zero (`danger_height_bounded`) can be ANNIHILATED
— exact zeros, not domination — while ρ₀'s own term survives (rigidity
forbids accidental root collisions) and on-line terms stay real-squared
harmless (P real on the critical line). The quantifier order that
defeated T8/T9/T10 (select-then-shrink) is replaced by: ρ₀ → finite
locals → FIXED P → a → 0.
Background lane: no root-socket claim.
-/
import RiemannHypothesis.PairGramExpansion
import RiemannHypothesis.ExplicitFormulaWindows

namespace RiemannHypothesis.Annihilator

open MeasureTheory PairGramExpansion
open RiemannHypothesis.ExplicitFormulaWindows

/-- The derivative of a window vanishes outside the support band. -/
theorem deriv_support {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    {w : ℝ} (hw : Real.log x / 2 < |w|) : deriv g w = 0 := by
  have hev : g =ᶠ[nhds w] 0 := by
    have hopen : IsOpen {v : ℝ | Real.log x / 2 < |v|} :=
      isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hw] with v hv
    exact hg.support v hv
  rw [hev.deriv_eq]
  simp

/-- The derivative of a window is smooth with the same support band
(parity flips — hence the even-order discipline downstream). -/
theorem deriv_smooth {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg.smooth).2

/-- **The second derivative of a window is a window** — even-order
derivatives preserve all three fields. -/
theorem isWindow_deriv2 {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IsWindow x (deriv (deriv g)) where
  smooth := (contDiff_infty_iff_deriv.mp (deriv_smooth hg)).2
  even := by
    intro w
    have hodd : ∀ v, deriv g (-v) = -deriv g v := by
      intro v
      have hge : g = fun u => g (-u) := funext fun u => (hg.even u).symm
      have h1 : deriv (fun u => g (-u)) v = -deriv g (-v) :=
        deriv_comp_neg g v
      rw [← hge] at h1
      linarith [h1]
    have h2 : deriv (fun u => deriv g (-u)) w = -deriv (deriv g) (-w) :=
      deriv_comp_neg (deriv g) w
    have h3 : (fun u => deriv g (-u)) = -(deriv g) := funext fun u => by
      simpa using hodd u
    rw [h3, deriv.neg] at h2
    linarith [h2]
  support := by
    intro w hw
    have hev : deriv g =ᶠ[nhds w] 0 := by
      have hopen : IsOpen {v : ℝ | Real.log x / 2 < |v|} :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hw] with v hv
      exact deriv_support hg hv
    rw [hev.deriv_eq]
    simp

/-- **The Mellin multiplier identity** (support-and-smoothness form —
evenness deliberately NOT required, since first derivatives are odd):
differentiation multiplies the window transform by `−(ρ − ½)`.
Integration by parts; boundaries vanish by compact support. -/
theorem mellinWindow_deriv' {L : ℝ} {g : ℝ → ℝ}
    (hsm : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : ∀ w, L < |w| → g w = 0) (ρ : ℂ) :
    mellinWindow (deriv g) ρ = -(ρ - 1 / 2) * mellinWindow g ρ := by
  unfold mellinWindow
  set c : ℂ := ρ - 1 / 2 with hc
  have hgdiff : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hsm).1
  have hu : ∀ w : ℝ, HasDerivAt (fun w : ℝ => (g w : ℂ))
      ((deriv g w : ℝ) : ℂ) w := by
    intro w
    exact HasDerivAt.ofReal_comp (hgdiff w).hasDerivAt
  have hv : ∀ w : ℝ, HasDerivAt (fun w : ℝ => Complex.exp (c * (w : ℂ)))
      (c * Complex.exp (c * w)) w := by
    intro w
    have hz : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
        (Complex.exp (c * (w : ℂ)) * c) (w : ℂ) := by
      exact ((Complex.hasDerivAt_exp (c * (w : ℂ))).comp (w : ℂ)
        ((hasDerivAt_id (w : ℂ)).const_mul c)).congr_deriv (by simp)
    simpa [mul_comm] using hz.comp_ofReal
  have hgcs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) ?_
    intro w hw
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    apply hsupp
    rcases hw with h | h
    · calc L < -w := by linarith
        _ ≤ |w| := neg_le_abs w
    · exact lt_of_lt_of_le h (le_abs_self w)
  have hdcs : HasCompactSupport (deriv g) := hgcs.deriv
  have hsuppuv : ∀ w : ℝ, L < |w| →
      (g w : ℂ) * Complex.exp (c * w) = 0 := by
    intro w hw
    rw [hsupp w hw]
    simp
  have htop : Filter.Tendsto (fun w : ℝ => (g w : ℂ) * Complex.exp (c * w))
      Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop L] with w hw
    exact (hsuppuv w (lt_of_lt_of_le hw (le_abs_self w))).symm
  have hbot : Filter.Tendsto (fun w : ℝ => (g w : ℂ) * Complex.exp (c * w))
      Filter.atBot (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_lt_atBot (-L)] with w hw
    refine (hsuppuv w ?_).symm
    calc L < -w := by linarith
      _ ≤ |w| := neg_le_abs w
  have hint1 : MeasureTheory.Integrable fun w : ℝ =>
      (g w : ℂ) * (c * Complex.exp (c * w)) := by
    have hcont : Continuous fun w : ℝ =>
        (g w : ℂ) * (c * Complex.exp (c * w)) :=
      (Complex.continuous_ofReal.comp hsm.continuous).mul
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))
    have hsupp' : HasCompactSupport fun w : ℝ =>
        (g w : ℂ) * (c * Complex.exp (c * w)) :=
      (hgcs.comp_left (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp'
  have hint2 : MeasureTheory.Integrable fun w : ℝ =>
      ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) := by
    have hdc : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hsm).2.continuous
    have hcont : Continuous fun w : ℝ =>
        ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) :=
      (Complex.continuous_ofReal.comp hdc).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hsupp' : HasCompactSupport fun w : ℝ =>
        ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) :=
      (hdcs.comp_left (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp'
  have hint3 : MeasureTheory.Integrable
      ((fun w : ℝ => (g w : ℂ)) * fun w : ℝ => Complex.exp (c * (w : ℂ))) := by
    have hcont : Continuous fun w : ℝ =>
        (g w : ℂ) * Complex.exp (c * (w : ℂ)) :=
      (Complex.continuous_ofReal.comp hsm.continuous).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hsupp' : HasCompactSupport fun w : ℝ =>
        (g w : ℂ) * Complex.exp (c * (w : ℂ)) :=
      (hgcs.comp_left (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp'
  have hkey : (∫ w : ℝ, (g w : ℂ) * (c * Complex.exp (c * w)))
      = -∫ w : ℝ, ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun w _ => hu w) (fun w _ => hv w) hint1 hint2 hint3
  calc (∫ w : ℝ, ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w))
      = -∫ w : ℝ, (g w : ℂ) * (c * Complex.exp (c * w)) := by
        rw [hkey]; ring
    _ = -c * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
        congr 1; funext w; ring
    _ = -(ρ - 1 / 2) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w) := by
        rw [hc]

/-- The window version of the multiplier identity. -/
theorem mellinWindow_deriv {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (ρ : ℂ) :
    mellinWindow (deriv g) ρ = -(ρ - 1 / 2) * mellinWindow g ρ :=
  mellinWindow_deriv' hg.smooth hg.support ρ

/-- **The even multiplier**: the second derivative multiplies the
window transform by `(ρ − ½)²` — the annihilator's atomic factor.
Two applications of the multiplier identity; the intermediate (odd)
first derivative needs only smoothness and support, which it has. -/
theorem mellinWindow_deriv2 {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (ρ : ℂ) :
    mellinWindow (deriv (deriv g)) ρ
      = (ρ - 1 / 2) ^ 2 * mellinWindow g ρ := by
  rw [mellinWindow_deriv' (contDiff_infty_iff_deriv.mp hg.smooth).2
      (fun w hw => deriv_support hg hw) ρ,
    mellinWindow_deriv hg ρ]
  ring

/-! ## Piece B — the annihilator operator: real quartic factors, list composition -/

/-- Linearity of the window transform over a real-coefficient pencil. -/
theorem mellinWindow_pencil {x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t : ℝ) (ρ : ℂ) :
    mellinWindow (fun w => g₁ w + t * g₂ w) ρ
      = mellinWindow g₁ ρ + t * mellinWindow g₂ ρ := by
  unfold mellinWindow
  have mk : ∀ {g : ℝ → ℝ}, IsWindow x g → MeasureTheory.Integrable
      fun w : ℝ => (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := by
    intro g hg
    have hcont : Continuous fun w : ℝ =>
        (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) :=
      (Complex.continuous_ofReal.comp hg.smooth.continuous).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hsupp : HasCompactSupport fun w : ℝ =>
        (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) :=
      ((isWindow_hasCompactSupport hg).comp_left
        (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  have i₁ := mk h₁
  have i₂ := mk h₂
  rw [show (fun w : ℝ => ((g₁ w + t * g₂ w : ℝ) : ℂ)
        * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
      = fun w : ℝ => (g₁ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
          + (t : ℂ) * ((g₂ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
    from funext fun w => by push_cast; ring]
  rw [MeasureTheory.integral_add i₁ (i₂.const_mul _),
    MeasureTheory.integral_const_mul]

/-- One real quartic annihilator factor: as an operator,
`deriv⁴ − 2·Re r·deriv² + |r|²·id`; as a multiplier,
`((ρ−½)² − r)·((ρ−½)² − conj r)` — real coefficients from the
conjugate pairing. -/
noncomputable def quarticFactor (r : ℂ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun w => (deriv (deriv (deriv (deriv g))) w - 2 * r.re * deriv (deriv g) w)
    + Complex.normSq r * g w

/-- The quartic factor of a window is a window. -/
theorem isWindow_quarticFactor {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (r : ℂ) : IsWindow x (quarticFactor r g) := by
  have h4 : IsWindow x (deriv (deriv (deriv (deriv g)))) :=
    isWindow_deriv2 (isWindow_deriv2 hg)
  have h2 : IsWindow x (deriv (deriv g)) := isWindow_deriv2 hg
  have hstep : IsWindow x (fun w => deriv (deriv (deriv (deriv g))) w
      + (-(2 * r.re)) * deriv (deriv g) w) :=
    PairGramExpansion.isWindow_pencil h4 h2 (-(2 * r.re))
  have e : quarticFactor r g = fun w =>
      (fun v => deriv (deriv (deriv (deriv g))) v
        + (-(2 * r.re)) * deriv (deriv g) v) w
      + Complex.normSq r * g w := by
    funext w; unfold quarticFactor; ring
  rw [e]
  exact PairGramExpansion.isWindow_pencil hstep hg (Complex.normSq r)

/-- The quartic factor's multiplier identity. -/
theorem mellinWindow_quarticFactor {x : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x g) (r : ℂ) (ρ : ℂ) :
    mellinWindow (quarticFactor r g) ρ
      = ((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r)
        * mellinWindow g ρ := by
  have h4 : IsWindow x (deriv (deriv (deriv (deriv g)))) :=
    isWindow_deriv2 (isWindow_deriv2 hg)
  have h2 : IsWindow x (deriv (deriv g)) := isWindow_deriv2 hg
  have hstep : IsWindow x (fun w => deriv (deriv (deriv (deriv g))) w
      + (-(2 * r.re)) * deriv (deriv g) w) :=
    PairGramExpansion.isWindow_pencil h4 h2 (-(2 * r.re))
  have e : quarticFactor r g = fun w =>
      (fun v => deriv (deriv (deriv (deriv g))) v
        + (-(2 * r.re)) * deriv (deriv g) v) w
      + Complex.normSq r * g w := by
    funext w; unfold quarticFactor; ring
  rw [e, mellinWindow_pencil hstep hg (Complex.normSq r) ρ,
    mellinWindow_pencil h4 h2 (-(2 * r.re)) ρ,
    mellinWindow_deriv2 (isWindow_deriv2 hg) ρ,
    mellinWindow_deriv2 hg ρ]
  have hns : ((Complex.normSq r : ℝ) : ℂ) = r * (starRingEnd ℂ) r := by
    rw [← Complex.mul_conj]
  have hre : ((r.re : ℝ) : ℂ) = (r + (starRingEnd ℂ) r) / 2 := by
    rw [Complex.add_conj]; push_cast; ring
  push_cast
  rw [hns, hre]
  ring

/-- The full annihilator operator over a root list. -/
noncomputable def annihilatorOp : List ℂ → (ℝ → ℝ) → ℝ → ℝ
  | [], g => g
  | r :: rs, g => quarticFactor r (annihilatorOp rs g)

/-- The annihilator of a window is a window. -/
theorem isWindow_annihilatorOp {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∀ rs : List ℂ, IsWindow x (annihilatorOp rs g)
  | [] => hg
  | r :: rs => isWindow_quarticFactor (isWindow_annihilatorOp hg rs) r

/-- **THE ANNIHILATOR MULTIPLIER THEOREM**: the operator's transform is
the real even polynomial `Π ((ρ−½)² − r)((ρ−½)² − r̄)` times the
window's — the knife's dressing, kernel-complete. -/
theorem mellinWindow_annihilatorOp {x : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x g) (rs : List ℂ) (ρ : ℂ) :
    mellinWindow (annihilatorOp rs g) ρ
      = (rs.map (fun r => ((ρ - 1 / 2) ^ 2 - r)
          * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod
        * mellinWindow g ρ := by
  induction rs with
  | nil => simp [annihilatorOp]
  | cons r rs ih =>
    rw [show annihilatorOp (r :: rs) g = quarticFactor r (annihilatorOp rs g)
      from rfl]
    rw [mellinWindow_quarticFactor (isWindow_annihilatorOp hg rs) r ρ, ih]
    simp [List.map_cons, List.prod_cons]
    ring

end RiemannHypothesis.Annihilator
