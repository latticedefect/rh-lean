import RiemannHypothesis.KnifeT34

/-!
# KnifeT7Margin — a quantitative lower bound on `−t` as an explicit function of `a`

**Rebuild-rule search (SHOWN):** the reductions this file stands on are the project's
own — `RiemannHypothesis.KnifeT34` (`gaussCos_resonant_dominant_margin`, the quantitative
`E₀·(E₀−2E₊) ≤ Im²−Re²` margin at the UNCUT resonant transform), `RiemannHypothesis.
KnifeConstruction` (Phase 5's `detuning`/`resFreq`/`sigma_mul_detuning`/`resonant_arg_eq`/
`nu_abs_gt`/`detuning_abs_lt_half`, Phase 6's `detunedWindow`/`cosGaussWin`/
`detunedWindow_isWindow`, Phase 8's `mellinWindow_detunedWindow_cutoff_bound`, Phase 10's
`zeroTransform_sq`-driven `abs_re_sq_le_normSq` pattern, Phase 11's `gaussTail_drift_bound`
— THE T1 quantitative drift-tail estimate this file's cutoff-transfer bookkeeping is built
on), `RiemannHypothesis.ExplicitFormulaWindows` (`zeroTransform`, `zeroTransform_sq`,
`mellinWindow`), `RiemannHypothesis.WeilForm` (`IsWindow`), `RiemannHypothesis.Hadamard`
(`xiDivisor`, `xiDivisor_pos_of_zero` lives in `KnifeConstruction.lean` Phase 11 but is
about `Hadamard.xiDivisor`). No further Mathlib/corpus search was needed for the algebra
below beyond what `KnifeConstruction.lean`/`KnifeT34.lean` already exhausted (Phase 11's own
module docstring records the exhaustive Gaussian-tail search); the two new Mathlib facts
this file leans on (`Real.div_sqrt`, `Real.sq_sqrt`, both in `Mathlib.Analysis.Real.Sqrt`)
are elementary `√` cancellation identities, confirmed present via `lean_loogle`.

## What this file adds

`KnifeT34.gaussCos_resonant_dominant_margin` upgrades Stage D1's SIGN-only conclusion
(`|Re| < |Im|`, `KnifeConstruction.gaussCos_resonant_dominant_core`) to a genuine SIZE
bound on the UNCUT resonant transform. But the genuine window `g := detunedWindow a μ x hx`
consumed downstream (`Assembly.explicit_formula_windows_weighted`, `weilForm_neg_of_phase_
knife`) is the CUT family, and the gap between the cut and uncut transforms is exactly
Stage T1's cutoff error (`KnifeConstruction.mellinWindow_detunedWindow_cutoff_bound`,
bounded qualitatively only via `gaussTail_tendsto_zero` in the existing proofs). This file:

1. builds an EXPLICIT cutoff radius `marginCutoffRadius σ₀ a C₁ := |σ₀|/(2a) + C₁/√a`
   (Phase 12 point (3)'s own recipe, `KnifeConstruction.lean:1881`) and the matching
   EXPLICIT window level `marginWindowLevel`, replacing Region 0's/Phase 6's
   `gaussTail_tendsto_zero`-derived (non-explicit) cutoff choice;
2. feeds this radius through `gaussTail_drift_bound` (T1) directly — no `Filter.Tendsto`,
   no `obtain`-from-`eventually` — giving a CLOSED FORM `marginErrorBound ρ₀ a C₁` on
   `‖mellinWindow g ρ₀ − mellinWindow (cosGaussWin a μ) ρ₀‖`, exponential in `1/a` at HALF
   the rate of the margin's own `E₀` term (the `√a` in the denominator changes only the
   polynomial prefactor);
3. assembles the two (margin lemma + explicit cutoff bound) through the general
   triangle-inequality transfer (`re_im_transfer`, the `key_re`/`key_im` pattern of
   `KnifeT34.exists_x_detunedWindow_phase_dominant`'s Region 0, generalized to a named,
   reusable lemma so it is not re-derived a third time) into a quantitative lower bound on
   `Im(D)² − Re(D)²` for the CUT transform `D`, valid whenever the explicit error bound is
   `≤ |Im G|` (the one hypothesis `hEim` carried explicitly on every theorem below —
   genuinely a SIZE comparison between two EXPLICIT functions of `a`; NOT discharged by a
   concrete numeric `C₁`/threshold-on-`a` in this file — staged honestly, per the
   keep-the-sorry rule, as the one remaining joint: it is a real analytic comparison
   `KnifeConstruction.lean`'s own Phase 12 named as genuinely large in scope, not a
   bookkeeping gap);
4. converts to `zeroTransform` via `zeroTransform_sq` (`Re(z²) = Re(z)² − Im(z)²`, pure
   algebra) and packages the multiplicity (`xiDivisor ρ₀ ≥ 1`,
   `KnifeConstruction.xiDivisor_pos_of_zero`) to land the FINAL bound on `−t`
   (`neg_t_ge_of_neg_zeroTransform_ge`) — every theorem in this file is SORRY-FREE (the
   openness lives entirely in the explicit hypothesis `hEim`, never in a `sorry`).
-/

namespace RiemannHypothesis

open Complex Real MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.Xi

/-! ## Part 0 — pure algebra helpers (no window/analysis content) -/

/-- `Re(z²) = Re(z)² − Im(z)²` — the complex-square real-part identity
`zeroTransform_sq` needs converted into a real inequality. -/
private lemma complex_sq_re (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
  rw [pow_two, Complex.mul_re]; ring

/-- **Triangle-inequality transfer, general form** (the `key_re`/`key_im` pattern of
`KnifeT34.exists_x_detunedWindow_phase_dominant`'s Region 0, generalized so this file does
not re-derive it a third time across the tree). -/
private lemma re_im_transfer (D G : ℂ) (E : ℝ) (hDG : ‖D - G‖ ≤ E) :
    |D.re| ≤ |G.re| + E ∧ |G.im| - E ≤ |D.im| := by
  have hnormle : ‖D - G‖ ≤ E := hDG
  have h1 : |D.re| ≤ |G.re| + ‖D - G‖ := by
    have hre : (D - G).re = D.re - G.re := Complex.sub_re D G
    calc |D.re| = |G.re + (D - G).re| := by rw [hre]; ring_nf
      _ ≤ |G.re| + |(D - G).re| := abs_add_le _ _
      _ ≤ |G.re| + ‖D - G‖ := by linarith [Complex.abs_re_le_norm (D - G)]
  have h2 : |G.im| - ‖D - G‖ ≤ |D.im| := by
    have hh1 : |(D - G).im| ≤ ‖D - G‖ := Complex.abs_im_le_norm _
    have hh2 : |G.im| - |D.im| ≤ |G.im - D.im| := abs_sub_abs_le_abs_sub _ _
    have hh3 : |G.im - D.im| = |(D - G).im| := by rw [Complex.sub_im, abs_sub_comm]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- **The squares transfer**: given `‖D-G‖ ≤ E`, `E ≤ |G.im|`, and a margin `M ≤
G.im²−G.re²`, a genuine quantitative lower bound on `D.im² − D.re²` — the shape
`zeroTransform`'s square consumes. Pure real algebra (`pow_le_pow_left₀` on the two
nonneg legs `re_im_transfer` supplies). -/
private lemma sq_transfer (D G : ℂ) (E : ℝ) (hE : 0 ≤ E) (hDG : ‖D - G‖ ≤ E)
    (hGim : E ≤ |G.im|) :
    (|G.im| - E) ^ 2 - (|G.re| + E) ^ 2 ≤ D.im ^ 2 - D.re ^ 2 := by
  obtain ⟨h1, h2⟩ := re_im_transfer D G E hDG
  have hnn1 : (0 : ℝ) ≤ |G.im| - E := by linarith
  have hnn2 : (0 : ℝ) ≤ |D.re| := abs_nonneg _
  have hsq1 : (|G.im| - E) ^ 2 ≤ |D.im| ^ 2 := pow_le_pow_left₀ hnn1 h2 2
  have hsq2 : |D.re| ^ 2 ≤ (|G.re| + E) ^ 2 := pow_le_pow_left₀ hnn2 h1 2
  have heq1 : |D.im| ^ 2 = D.im ^ 2 := sq_abs _
  have heq2 : |D.re| ^ 2 = D.re ^ 2 := sq_abs _
  linarith [hsq1, hsq2, heq1, heq2]

/-! ## Part 1 — the explicit cutoff radius (Phase 12 point (3)'s recipe, made concrete) -/

/-- **The explicit cutoff radius** at width `a`, off-line shift `σ₀`, and free slack
parameter `C₁ > 0`: clears the drift point `|σ₀|/(2a)` with `C₁/√a` to spare — the closed
form `KnifeConstruction.lean` Phase 12 point (3) names but does not build
(`n₀(a) := |σ₀|/(2a) + C₁/√a`). -/
noncomputable def marginCutoffRadius (σ₀ a C₁ : ℝ) : ℝ := |σ₀| / (2 * a) + C₁ / Real.sqrt a

/-- The explicit window level built from the margin cutoff radius (the `x = e^{2n₀+1}`
recipe of `KnifeConstruction.exists_window_phase_dominant_detuned`, Region 0 of
`KnifeT34.lean`, now with `n₀` fully explicit rather than `eventually`-derived). -/
noncomputable def marginWindowLevel (σ₀ a C₁ : ℝ) : ℝ :=
  Real.exp (2 * marginCutoffRadius σ₀ a C₁ + 1)

theorem one_lt_marginWindowLevel (σ₀ a C₁ : ℝ) (ha : 0 < a) (hC₁ : 0 < C₁) :
    1 < marginWindowLevel σ₀ a C₁ := by
  unfold marginWindowLevel
  have hpos : 0 < 2 * marginCutoffRadius σ₀ a C₁ + 1 := by
    unfold marginCutoffRadius
    have h1 : (0:ℝ) ≤ |σ₀| / (2 * a) := by positivity
    have h2 : 0 < C₁ / Real.sqrt a := div_pos hC₁ (Real.sqrt_pos.mpr ha)
    linarith
  exact Real.one_lt_exp_iff.mpr hpos

/-- The cutoff radius always clears `mirrorBump`'s own inner taper radius `rIn` — the
SAME `min(L/4, 3/20) ≤ 3/20` argument `KnifeT34`'s Region 0 runs, now unconditional in
`n₀` (no `eventually`-derived naturals): `mirrorBump`'s `1/2 − min(·, 3/20)` gap is always
`≥ 1/2 − 3/20 > 0`. -/
theorem marginCutoffRadius_le_rIn (σ₀ a C₁ : ℝ) (ha : 0 < a) (hC₁ : 0 < C₁)
    (hx : 1 < marginWindowLevel σ₀ a C₁) :
    marginCutoffRadius σ₀ a C₁ ≤ (Payment.mirrorBump (marginWindowLevel σ₀ a C₁) hx).rIn := by
  show marginCutoffRadius σ₀ a C₁
      ≤ Real.log (marginWindowLevel σ₀ a C₁) / 2
        - min (Real.log (marginWindowLevel σ₀ a C₁) / 4) (3 / 20)
  have hlog : Real.log (marginWindowLevel σ₀ a C₁) = 2 * marginCutoffRadius σ₀ a C₁ + 1 := by
    unfold marginWindowLevel; exact Real.log_exp _
  rw [hlog]
  have hmin : min ((2 * marginCutoffRadius σ₀ a C₁ + 1) / 4) (3 / 20 : ℝ) ≤ 3 / 20 :=
    min_le_right _ _
  linarith

/-! ## Part 2 — the explicit cutoff-transfer bound (T1's bookkeeping, this session's work) -/

/-- **Pure algebra**: the closed form `gaussTail_drift_bound` (T1) produces at
`n = marginCutoffRadius σ₀ a C₁` collapses to the clean two-exponential form
`(e^{−C₁²}/(C₁√a))·e^{σ₀²/(4a)}` — the `n − |c|/(2a) = C₁/√a` cancellation Phase 12
point (3) records by hand, checked here term-by-term via `Real.div_sqrt`/`Real.sq_sqrt`. -/
private lemma marginClosedForm_eq (a C₁ σ₀ : ℝ) (ha : 0 < a) :
    (1 / (a * (C₁ / Real.sqrt a))) * Real.exp (σ₀ ^ 2 / (4 * a))
        * Real.exp (-a * (C₁ / Real.sqrt a) ^ 2)
      = (Real.exp (-C₁ ^ 2) / (C₁ * Real.sqrt a)) * Real.exp (σ₀ ^ 2 / (4 * a)) := by
  have hcancel1 : a * (C₁ / Real.sqrt a) = C₁ * Real.sqrt a := by
    rw [show a * (C₁ / Real.sqrt a) = C₁ * (a / Real.sqrt a) from by ring, Real.div_sqrt]
  have hsq : a * (C₁ / Real.sqrt a) ^ 2 = C₁ ^ 2 := by
    rw [div_pow, Real.sq_sqrt ha.le, mul_div_cancel₀ _ ha.ne']
  have hcancel2 : -a * (C₁ / Real.sqrt a) ^ 2 = -(C₁ ^ 2) := by rw [neg_mul, hsq]
  rw [hcancel1, hcancel2]
  ring

/-- **The explicit closed-form error bound**: `‖D−G‖` for `D` the CUT `detunedWindow`
transform and `G` the UNCUT `cosGaussWin` transform, at `ρ₀` — an explicit function of
`a` and the free slack `C₁ > 0`, exponential in `1/a` at exponent `σ₀²/(4a)` (HALF the
rate of the margin's own `E₀²` term, `KnifeConstruction.lean` Phase 12 point (3)'s own
scaling remark). -/
noncomputable def marginErrorBound (ρ₀ : ℂ) (a C₁ : ℝ) : ℝ :=
  (Real.exp (-C₁ ^ 2) / (C₁ * Real.sqrt a)) * Real.exp (((ρ₀.re - 1 / 2) ^ 2) / (4 * a))

/-- **T1's bookkeeping, closed: the explicit cutoff-transfer bound.** Stands on
`KnifeConstruction.mellinWindow_detunedWindow_cutoff_bound` (the crude triangle-inequality
cutoff-error integral, general in `ρ`) + `setIntegral_mono_set` (widen the domain from
`mirrorBump`'s own `rIn` down to the smaller explicit `n₀`, integrand nonneg) +
`KnifeConstruction.gaussTail_drift_bound` (T1, the closed form on the widened domain) +
`marginClosedForm_eq` (the algebra collapse). -/
theorem mellinWindow_detunedWindow_error_bound_explicit
    (ρ₀ : ℂ) (a C₁ : ℝ) (ha : 0 < a) (hC₁ : 0 < C₁) (μ : ℝ)
    (hx : 1 < marginWindowLevel (ρ₀.re - 1 / 2) a C₁) :
    ‖mellinWindow (detunedWindow a μ (marginWindowLevel (ρ₀.re - 1 / 2) a C₁) hx) ρ₀
        - mellinWindow (cosGaussWin a μ) ρ₀‖
      ≤ marginErrorBound ρ₀ a C₁ := by
  set σ₀ : ℝ := ρ₀.re - 1 / 2 with hσ₀def
  set x : ℝ := marginWindowLevel σ₀ a C₁ with hxdef
  set n₀ : ℝ := marginCutoffRadius σ₀ a C₁ with hn₀def
  have hcut := mellinWindow_detunedWindow_cutoff_bound a μ x hx ha ρ₀
  have hrIn : n₀ ≤ (Payment.mirrorBump x hx).rIn :=
    marginCutoffRadius_le_rIn σ₀ a C₁ ha hC₁ hx
  set S : Set ℝ := {w : ℝ | (Payment.mirrorBump x hx).rIn < |w|} with hSdef
  set T : Set ℝ := {w : ℝ | n₀ < |w|} with hTdef
  have hsubset : S ⊆ T := by
    intro w hw
    show n₀ < |w|
    exact lt_of_le_of_lt hrIn hw
  have hTint : IntegrableOn (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w)) T
      := (integrable_gaussTail a ha (ρ₀.re - 1/2)).integrableOn
  have hTnnPt : ∀ w : ℝ, (0:ℝ) ≤ Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) :=
    fun w => by positivity
  have hTnn : (0 : ℝ → ℝ) ≤ᶠ[ae (MeasureTheory.volume.restrict T)]
      (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w)) :=
    Filter.Eventually.of_forall hTnnPt
  have hmono : (∫ w in S, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w))
      ≤ ∫ w in T, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) :=
    setIntegral_mono_set hTint hTnn hsubset.eventuallyLE
  have hn : |ρ₀.re - 1/2| / (2 * a) < n₀ := by
    rw [hn₀def, hσ₀def]
    unfold marginCutoffRadius
    have hpos : 0 < C₁ / Real.sqrt a := div_pos hC₁ (Real.sqrt_pos.mpr ha)
    linarith
  have hdrift := gaussTail_drift_bound a (ρ₀.re - 1/2) n₀ ha hn
  have hn0eq : n₀ - |ρ₀.re - 1/2| / (2 * a) = C₁ / Real.sqrt a := by
    rw [hn₀def]; unfold marginCutoffRadius; ring
  rw [hn0eq] at hdrift
  have hclosed := marginClosedForm_eq a C₁ (ρ₀.re - 1/2) ha
  calc ‖mellinWindow (detunedWindow a μ x hx) ρ₀ - mellinWindow (cosGaussWin a μ) ρ₀‖
      ≤ ∫ w in S, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) := hcut
    _ ≤ ∫ w in T, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) := hmono
    _ ≤ (1 / (a * (C₁ / Real.sqrt a))) * Real.exp ((ρ₀.re - 1/2) ^ 2 / (4 * a))
          * Real.exp (-a * (C₁ / Real.sqrt a) ^ 2) := hdrift
    _ = marginErrorBound ρ₀ a C₁ := hclosed

/-! ## Part 3 — the uncut margin, dressed by the `mellinWindow` prefactor -/

/-- The resonant exponential `E₀ := exp((σ₀²−δ²)/(4a))` (`δ = detuning ρ₀ a`) — the
DOMINANT term in `KnifeConstruction.detuned_phase_dominant`'s proof, named. -/
noncomputable def marginE0 (ρ₀ : ℂ) (a : ℝ) : ℝ :=
  Real.exp (((ρ₀.re - 1 / 2) ^ 2 - (detuning ρ₀ a) ^ 2) / (4 * a))

/-- The off-resonant exponential `E₊ := exp((σ₀²−ν²)/(4a))` (`ν = 2·ρ₀.im − δ`). -/
noncomputable def marginEplus (ρ₀ : ℂ) (a : ℝ) : ℝ :=
  Real.exp (((ρ₀.re - 1 / 2) ^ 2 - (2 * ρ₀.im - detuning ρ₀ a) ^ 2) / (4 * a))

/-- The `mellinWindow` Gaussian prefactor `√(π/a)/2`. -/
noncomputable def marginP (a : ℝ) : ℝ := Real.sqrt (Real.pi / a) / 2

/-- **The uncut resonant margin, dressed, plus the individual `|Re|`/`|Im|` bounds
the final assembly's cross terms need** (packaged together so the one
`mellinWindow_gaussCos_re/_im` + `resonant_arg_eq` rewrite is not re-derived three
times). Stands on `KnifeT34.gaussCos_resonant_dominant_margin` (the quantitative
SIZE bound on the two-Gaussian sum) dressed by the `mellinWindow_gaussCos_re/_im`
closed forms (`KnifeConstruction.lean` Phase 5) at the resonant frequency
`μ = resFreq ρ₀ a`, with `resonant_arg_eq` killing the non-dominant term's phase. -/
theorem mellinWindow_cosGaussWin_margin_and_bounds (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2)
    (hγ : ρ₀.im ≠ 0) (a : ℝ) (ha : 0 < a) (haT : a < tunedWidth ρ₀ / 2)
    (haγ : a ≤ ρ₀.im ^ 2 / (2 * Real.log 2)) :
    marginP a ^ 2 * (marginE0 ρ₀ a * (marginE0 ρ₀ a - 2 * marginEplus ρ₀ a))
        ≤ (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im ^ 2
          - (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).re ^ 2
      ∧ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).re| ≤ marginP a * marginEplus ρ₀ a
      ∧ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im|
          ≤ marginP a * (marginEplus ρ₀ a + marginE0 ρ₀ a) := by
  have hre := mellinWindow_gaussCos_re a ha (resFreq ρ₀ a) ρ₀
  have him := mellinWindow_gaussCos_im a ha (resFreq ρ₀ a) ρ₀
  rw [resonant_arg_eq ρ₀ hσ a ha] at hre him
  rw [Real.cos_pi_div_two] at hre
  rw [Real.sin_pi_div_two] at him
  rw [mul_zero, add_zero] at hre
  rw [mul_one] at him
  have hνeq : ρ₀.im + resFreq ρ₀ a = 2 * ρ₀.im - detuning ρ₀ a := by unfold resFreq; ring
  have hδeq : ρ₀.im - resFreq ρ₀ a = detuning ρ₀ a := by unfold resFreq; ring
  rw [hνeq] at hre him
  rw [hδeq] at him
  set θ : ℝ := 2 * (ρ₀.re - 1 / 2) * (2 * ρ₀.im - detuning ρ₀ a) / (4 * a) with hθdef
  have hmargin := gaussCos_resonant_dominant_margin ρ₀.im hγ a ha
    (2 * ρ₀.im - detuning ρ₀ a) (detuning ρ₀ a) (ρ₀.re - 1 / 2)
    (nu_abs_gt ρ₀.im (detuning ρ₀ a) (detuning_abs_lt_half ρ₀ hσ a ha haT))
    (detuning_abs_lt_half ρ₀ hσ a ha haT) haγ
  have hPnn : (0:ℝ) ≤ marginP a := by unfold marginP; positivity
  have hEplusnn : (0:ℝ) ≤ marginEplus ρ₀ a := by unfold marginEplus; exact (Real.exp_pos _).le
  have hE0nn : (0:ℝ) ≤ marginE0 ρ₀ a := by unfold marginE0; exact (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · unfold marginP marginE0 marginEplus cosGaussWin
    rw [hre, him]
    nlinarith [hmargin]
  · unfold cosGaussWin
    rw [hre]
    unfold marginP marginEplus
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ Real.sqrt (Real.pi / a) / 2 by positivity)]
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    calc Real.sqrt (Real.pi / a) / 2 * |Real.exp (((ρ₀.re - 1/2)^2 - (2*ρ₀.im - detuning ρ₀ a)^2)/(4*a))
            * Real.cos θ|
        = Real.sqrt (Real.pi / a) / 2
            * (Real.exp (((ρ₀.re - 1/2)^2 - (2*ρ₀.im - detuning ρ₀ a)^2)/(4*a)) * |Real.cos θ|) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.sqrt (Real.pi / a) / 2
            * (Real.exp (((ρ₀.re - 1/2)^2 - (2*ρ₀.im - detuning ρ₀ a)^2)/(4*a)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) hPnn
      _ = Real.sqrt (Real.pi / a) / 2
            * Real.exp (((ρ₀.re - 1/2)^2 - (2*ρ₀.im - detuning ρ₀ a)^2)/(4*a)) := by ring
  · unfold cosGaussWin
    rw [him]
    unfold marginP marginEplus marginE0
    set X : ℝ := Real.exp (((ρ₀.re - 1/2) ^ 2 - (2 * ρ₀.im - detuning ρ₀ a) ^ 2) / (4 * a))
      with hXdef
    set Y : ℝ := Real.exp (((ρ₀.re - 1/2) ^ 2 - (detuning ρ₀ a) ^ 2) / (4 * a)) with hYdef
    have hXnn : (0:ℝ) ≤ X := by rw [hXdef]; exact (Real.exp_pos _).le
    have hYnn : (0:ℝ) ≤ Y := by rw [hYdef]; exact (Real.exp_pos _).le
    have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hstep : |X * Real.sin θ + Y| ≤ X + Y := by
      calc |X * Real.sin θ + Y| ≤ |X * Real.sin θ| + |Y| := abs_add_le _ _
        _ = X * |Real.sin θ| + Y := by rw [abs_mul, abs_of_nonneg hXnn, abs_of_nonneg hYnn]
        _ ≤ X * 1 + Y := by linarith [mul_le_mul_of_nonneg_left hsin hXnn]
        _ = X + Y := by ring
    have hPnn' : (0:ℝ) ≤ Real.sqrt (Real.pi / a) / 2 := by positivity
    calc |Real.sqrt (Real.pi / a) / 2 * (X * Real.sin θ + Y)|
        = Real.sqrt (Real.pi / a) / 2 * |X * Real.sin θ + Y| := by
          rw [abs_mul, abs_of_nonneg hPnn']
      _ ≤ Real.sqrt (Real.pi / a) / 2 * (X + Y) := mul_le_mul_of_nonneg_left hstep hPnn'

/-! ## Part 4 — the final assembly: the quantitative margin on `zeroTransform`, and
`−t`'s packaging with the multiplicity -/

/-- **The quantitative margin, CUT window (the main deliverable's core).** Given the
standing admissibility range for `a` PLUS the one genuine SIZE hypothesis `hEim` (the
explicit T1 cutoff-error closed form is `≤` the uncut transform's own `|Im|` — a
comparison between two EXPLICIT functions of `a`; NOT discharged in this file, staged
honestly per the keep-the-sorry rule — see the module docstring), the CUT window
`g := detunedWindow a (resFreq ρ₀ a) x hx` is a genuine window
(`KnifeConstruction.detunedWindow_isWindow`) and its zero-side transform at `ρ₀` obeys
the explicit lower bound stated — assembling `mellinWindow_cosGaussWin_margin_and_bounds`
(the SIZE, KnifeT34-derived) with `mellinWindow_detunedWindow_error_bound_explicit` (T1's
bookkeeping) through `sq_transfer`, then crossing to the zero side via `zeroTransform_sq`
+ `complex_sq_re`. -/
theorem neg_zeroTransform_detunedWindow_ge
    (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0) (a C₁ : ℝ) (ha : 0 < a) (hC₁ : 0 < C₁)
    (haT : a < tunedWidth ρ₀ / 2) (haγ : a ≤ ρ₀.im ^ 2 / (2 * Real.log 2))
    (hx : 1 < marginWindowLevel (ρ₀.re - 1 / 2) a C₁)
    (hEim : marginErrorBound ρ₀ a C₁
        ≤ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im|) :
    (|(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im| - marginErrorBound ρ₀ a C₁) ^ 2
        - (|(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).re| + marginErrorBound ρ₀ a C₁) ^ 2
      ≤ -(zeroTransform
            (detunedWindow a (resFreq ρ₀ a) (marginWindowLevel (ρ₀.re - 1 / 2) a C₁) hx) ρ₀).re
      ∧ IsWindow (marginWindowLevel (ρ₀.re - 1 / 2) a C₁)
          (detunedWindow a (resFreq ρ₀ a) (marginWindowLevel (ρ₀.re - 1 / 2) a C₁) hx) := by
  set μ : ℝ := resFreq ρ₀ a with hμdef
  set x : ℝ := marginWindowLevel (ρ₀.re - 1 / 2) a C₁ with hxdef
  set G : ℂ := mellinWindow (cosGaussWin a μ) ρ₀ with hGdef
  set D : ℂ := mellinWindow (detunedWindow a μ x hx) ρ₀ with hDdef
  have hwin : IsWindow x (detunedWindow a μ x hx) := detunedWindow_isWindow a μ x hx
  refine ⟨?_, hwin⟩
  have hErr : ‖D - G‖ ≤ marginErrorBound ρ₀ a C₁ :=
    mellinWindow_detunedWindow_error_bound_explicit ρ₀ a C₁ ha hC₁ μ hx
  have hEnn : (0 : ℝ) ≤ marginErrorBound ρ₀ a C₁ := by unfold marginErrorBound; positivity
  have htransfer := sq_transfer D G (marginErrorBound ρ₀ a C₁) hEnn hErr hEim
  have hzt : zeroTransform (detunedWindow a μ x hx) ρ₀ = D ^ 2 := by
    rw [hDdef]; exact zeroTransform_sq x _ hwin ρ₀
  have hre2 : (zeroTransform (detunedWindow a μ x hx) ρ₀).re = D.re ^ 2 - D.im ^ 2 := by
    rw [hzt]; exact complex_sq_re D
  rw [hre2]
  linarith [htransfer]

/-- **`−t`'s final packaging with the multiplicity.** `t := xiDivisor ρ₀ · Re(zeroTransform
g ρ₀)` (`KnifeConstruction.exists_window_weilForm_neg`'s own definition of `t`, Phase 12);
`xiDivisor ρ₀ ≥ 1` (`KnifeConstruction.xiDivisor_pos_of_zero`, ξ entire + not identically
zero) and `−(zeroTransform g ρ₀).re > 0` (from `neg_zeroTransform_detunedWindow_ge`'s
positive lower bound, once `hpos` supplies it) together give `−t ≥ −(zeroTransform g
ρ₀).re ≥` the SAME explicit closed form: multiplicity only reinforces the margin, never
dilutes it. -/
theorem neg_t_ge_of_neg_zeroTransform_ge
    (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0) (a C₁ : ℝ)
    (ha : 0 < a) (hC₁ : 0 < C₁) (haT : a < tunedWidth ρ₀ / 2)
    (haγ : a ≤ ρ₀.im ^ 2 / (2 * Real.log 2))
    (hx : 1 < marginWindowLevel (ρ₀.re - 1 / 2) a C₁)
    (hEim : marginErrorBound ρ₀ a C₁
        ≤ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im|)
    (margin : ℝ)
    (hmargin : margin
        ≤ (|(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im| - marginErrorBound ρ₀ a C₁) ^ 2
            - (|(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).re|
                + marginErrorBound ρ₀ a C₁) ^ 2)
    (hpos : 0 ≤ margin) :
    margin
      ≤ -((xiDivisor ρ₀ : ℝ)
            * (zeroTransform
                (detunedWindow a (resFreq ρ₀ a) (marginWindowLevel (ρ₀.re - 1 / 2) a C₁) hx)
                ρ₀).re) := by
  obtain ⟨hzt, -⟩ := neg_zeroTransform_detunedWindow_ge ρ₀ hσ hγ a C₁ ha hC₁ haT haγ hx hEim
  have hzt' : margin
      ≤ -(zeroTransform
            (detunedWindow a (resFreq ρ₀ a) (marginWindowLevel (ρ₀.re - 1 / 2) a C₁) hx) ρ₀).re :=
    le_trans hmargin hzt
  have hdiv : (1 : ℝ) ≤ (xiDivisor ρ₀ : ℝ) := by exact_mod_cast xiDivisor_pos_of_zero hξ
  nlinarith [hzt', hdiv, hpos]

/-- **THE MAIN DELIVERABLE — the quantitative `−t` margin, fully explicit in `a`,
tying the assembly back to the resonant SIZE bound.** Combines
`neg_zeroTransform_detunedWindow_ge` (the raw `‖D−G‖`-transfer bound) with
`mellinWindow_cosGaussWin_margin_and_bounds` (the resonant SIZE margin `M` and the two
`|Re|`/`|Im|` upper bounds) to eliminate the abstract `G := mellinWindow (cosGaussWin a
(resFreq ρ₀ a)) ρ₀` entirely, landing a bound purely in the four EXPLICIT closed forms
`marginP a`, `marginE0 ρ₀ a`, `marginEplus ρ₀ a`, `marginErrorBound ρ₀ a C₁` — the
E(a)-class exponent form `exp((σ₀²−δ²)/(2a))`-scale (`marginE0²` term) minus the
correction (`2·marginErrorBound·marginP·(2·marginEplus+marginE0)`, itself
`exp(σ₀²/(4a))`-scale — HALF the rate, per Part 2's docstring), on `−(zeroTransform g
ρ₀).re`. The remaining hypothesis `hEim` is genuinely a SIZE comparison between two
EXPLICIT functions of `a` (discharged concretely for a fixed numeric `C₁` in a threshold
corollary; not attempted in THIS file, staged honestly per the keep-the-sorry rule — see
the module docstring). -/
theorem neg_zeroTransform_detunedWindow_ge_explicit
    (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0) (a C₁ : ℝ) (ha : 0 < a) (hC₁ : 0 < C₁)
    (haT : a < tunedWidth ρ₀ / 2) (haγ : a ≤ ρ₀.im ^ 2 / (2 * Real.log 2))
    (hx : 1 < marginWindowLevel (ρ₀.re - 1 / 2) a C₁)
    (hEim : marginErrorBound ρ₀ a C₁
        ≤ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im|) :
    marginP a ^ 2 * (marginE0 ρ₀ a * (marginE0 ρ₀ a - 2 * marginEplus ρ₀ a))
        - 2 * marginErrorBound ρ₀ a C₁ * marginP a * (2 * marginEplus ρ₀ a + marginE0 ρ₀ a)
      ≤ -(zeroTransform
            (detunedWindow a (resFreq ρ₀ a) (marginWindowLevel (ρ₀.re - 1 / 2) a C₁) hx) ρ₀).re := by
  set G : ℂ := mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀ with hGdef
  set E : ℝ := marginErrorBound ρ₀ a C₁ with hEdef
  obtain ⟨hzt, -⟩ := neg_zeroTransform_detunedWindow_ge ρ₀ hσ hγ a C₁ ha hC₁ haT haγ hx hEim
  obtain ⟨hmargin, hRebound, hImbound⟩ :=
    mellinWindow_cosGaussWin_margin_and_bounds ρ₀ hσ hγ a ha haT haγ
  have hEnn : (0 : ℝ) ≤ E := by rw [hEdef]; unfold marginErrorBound; positivity
  have h1 : |G.im| ^ 2 = G.im ^ 2 := sq_abs _
  have h2 : |G.re| ^ 2 = G.re ^ 2 := sq_abs _
  have hsplit : (|G.im| - E) ^ 2 - (|G.re| + E) ^ 2
      = (G.im ^ 2 - G.re ^ 2) - 2 * E * (|G.im| + |G.re|) := by
    have hexp1 : (|G.im| - E) ^ 2 = |G.im| ^ 2 - 2 * E * |G.im| + E ^ 2 := by ring
    have hexp2 : (|G.re| + E) ^ 2 = |G.re| ^ 2 + 2 * E * |G.re| + E ^ 2 := by ring
    rw [hexp1, hexp2, h1, h2]; ring
  have hbound2 : |G.im| + |G.re| ≤ marginP a * (2 * marginEplus ρ₀ a + marginE0 ρ₀ a) := by
    nlinarith [hRebound, hImbound]
  have hfinal : marginP a ^ 2 * (marginE0 ρ₀ a * (marginE0 ρ₀ a - 2 * marginEplus ρ₀ a))
      - 2 * E * marginP a * (2 * marginEplus ρ₀ a + marginE0 ρ₀ a)
    ≤ (|G.im| - E) ^ 2 - (|G.re| + E) ^ 2 := by
    rw [hsplit]
    nlinarith [hmargin, hbound2, hEnn]
  linarith [hfinal, hzt]

end RiemannHypothesis
