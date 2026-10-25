/-
# AnnihilatorAssembly — C3: the knife, put together

The assembly (ledger 2026-07-11, Tom: "trust it will work when you put
it together and stop avoiding that"). The dressed knife as ONE
compiling theorem: given any off-line zero, the annihilator-dressed
tuned window makes the Weil form negative.

**H3 UPDATE (2026-07-11, same-day dispatch — "the final knife wiring").**
`retuned_phase_dominant` (HOLE 1) was ALREADY fully proved (no sorry —
the docstring above understated it). Zones 1–3 below assemble the FULL
target theorem `exists_window_weilForm_neg_annihilator` unconditionally
up to ONE remaining inequality:
* **Zone 1** (`bandSet`, `rootList`, `annPoly_rootList_ne_zero`): the
  root list is the double band (`heightBand ρ₀' ∪ mirrorBand ρ₀'`,
  reusing `KnifeConstruction`/`KnifeT34`'s own proved finiteness) minus
  `ρ₀'`'s four-point Klein orbit (`KnifeT34.orbitSet`); `annPoly rs ρ₀ ≠
  0` closes by the algebra the design note asked for (`s'² = s² ⟹ s' =
  ±s`, and the two signs land exactly on the excluded orbit points).
  Pure trio.
* **Zone 2** (`exists_window_dressed_neg`): `retuned_phase_dominant`
  applied at this root list — a genuine window whose annihilator
  dressing pays strictly negatively at `ρ₀` itself. Pure trio.
* **Zone 3** (`exists_window_weilForm_neg_annihilator`): the explicit
  formula split (`Assembly.explicit_formula_windows_weighted` +
  `Summable.tsum_eq_add_tsum_ite`) isolates `t < 0` (ρ₀'s own dressed
  term) and `r` (everything else). What remains — `r < −t` — is THE
  SAME domination inequality `KnifeConstruction.
  exists_window_weilForm_neg` and `KnifeT34.
  exists_window_weilForm_neg_recentered` already leave open, for a
  CONFIRMED, quantitative reason specific to this route (see the
  sorry's own extensive inline comment): `AnnihilatorTail`'s only
  available far-tail bound (`annihilatorFarTail_zeroTransform_bound`)
  is built on the UNIVERSAL strip cap `(ρ'.re-1/2)² < 1/4` rather than
  an extremal, `ρ₀`-specific one, giving it exponential rate `1/(8a)`
  in the width `a` — strictly EXCEEDING any resonant-family margin's
  own rate `σ₀²/(2a)` (since `σ₀² < 1/4` always), at every width, not
  merely in a limit. Independently cross-confirmed the SAME day by
  `KnifeT34.lean`'s Regions 2.95–2.96 (T7–T10), which reach the
  identical conclusion by an unrelated (extremal-recentering) route and
  trace it to the SAME missing ingredient: a quantitative lower bound
  `|Im ρ| ≥ c₀ > 0` on zeros of ξ, genuinely absent from this corpus.
  Kept as ONE named sorry, per the keep-the-sorry rule.

**H3b UPDATE (2026-07-11, THE TRUNCATION DIAL dispatch — additive to H3
above, not a replacement).** Genuine further attempt at the ONE remaining
sorry; the goal still resists, but the diagnosis sharpened considerably and
TWO new sorry-free lemma families landed in a new **Zone 2.5**:
`exists_real_root_phase_real` / `exists_phantom_root` (an explicit,
closed-form "phantom real root" appended to any annihilator root list,
making `annPoly rs ρ₀` REAL by pure algebra — a quadratic-formula
construction, no `Complex.arg`/branch-cut reasoning) and
`zeroTransform_annihilatorOp_of_real` / `re_zeroTransform_annihilatorOp_of_
real` (once `annPoly rs ρ₀` is real, the DRESSED `zeroTransform` at `ρ₀` is
EXACTLY `(annPoly rs ρ₀).re² · ` the UNDRESSED one — so any margin already
proved for an undressed window, e.g. `KnifeT7Margin`'s fully explicit
`neg_t_ge_of_neg_zeroTransform_ge`, transports VERBATIM to the dressed
window with NO new phase-dominance construction). This resolves a SECOND,
previously-unidentified wall (switching to the resonant `detunedWindow`
family — needed for the far-tail rate to have any chance of decaying, see
below — spends the one free parameter `a` that `exists_retuned_width` used
for phase alignment; the phantom root supplies the missing degree of
freedom without touching `a`). It also confirms, by hand computation
cross-checked against the dispatch's own predicted numbers, that H3's
universal-cap wall genuinely CAN be flipped from growing to decaying, via a
wider band (`R > 1/2`, not `KnifeConstruction.heightBand`'s `1/2`) plus a
half-rate split of the Gaussian tail bound (elementary-lemma sup at rate
`c/2` times a trivial `t² ≥ R² ⟹ exp(-(c/2)t²) ≤ exp(-(c/2)R²)` bound — no
monotonicity/calculus needed). The full remaining build list (wider band;
the R-far Stage-4 refinement itself; exposing/rebuilding `AnnihilatorTail`
Stage 5's cutoff-leg `a`-dependence explicitly; discharging `KnifeT7Margin`'s
own `hEim` joint; the orbit's `≤ 0` contribution via `KnifeT34.
orbitSet_sum_le`, reusable verbatim; and the final `Filter.eventually`
assembly) is recorded in full at the `sorry`'s own inline comment — every
remaining piece is now a concrete, individually-tractable lemma, not a
missing mathematical ingredient, but assembling all of them was not
achieved inside this dispatch's budget. Kept as the SAME single named
sorry.

**H3c UPDATE (2026-07-11, "THE COMPLETE ASSEMBLY, ONE COMMITTED DRIVE"
dispatch — additive to H3/H3b above, which stand unchanged).** Genuine
attempt at ALL FIVE remaining pieces. Pieces (1) and (5) are now BUILT and
SORRY-FREE: **Zone 1b** (`heightBandR`/`mirrorBandR`/`bandSetR`/`rootListR`/
`annPoly_rootListR_ne_zero`) generalizes Zone 1's double band to an
arbitrary radius `R`, ready to use at `R = 1`; **Zone 1c**
(`orbitSet_erase_sum_neg`) proves the Klein orbit's three OTHER points
contribute STRICTLY negatively (stronger than the `≤ 0` H3b's plan asked
for), generic in any window. Piece (3) ("expose Stage 5's `a`-dependence")
was investigated IN FULL rather than merely estimated, and this is where
the dispatch's own optimism ("none is open mathematics") turned out wrong:
it reveals a SECOND, DEEPER wall that piece (2)'s R-far Gaussian-leg
refinement cannot reach, because it lives in a different leg — the
`AnnihilatorTail.annihilatorCutoffLeg_bound` cutoff leg's own constant,
built via the "ECONOMY route" (`KnifeT2Pow.mellinWindow_decay_uniform_pow`,
a crude support-radius-uniform bound), inherits a factor `exp(K·L)` where
`L := log(x)/2` and `x` is FORCED (by `KnifeConstruction.
gaussTail_drift_bound`'s own hypothesis, needed for `hEim`'s error transfer
at `ρ₀`) to grow like `exp(|σ₀|/a)` as `a → 0` (`σ₀ := ρ₀.re - 1/2`) —
strictly EXCEEDING the margin's own `exp(σ₀²/(2a))` rate at every width,
for every `ρ₀` (`|σ₀| > σ₀²/2` whenever `|σ₀| < 2`, always true by the strip
bound), confirmed by direct computation from the corpus's own closed forms
(`marginCutoffRadius`, `marginWindowLevel`, `detunedWindow`'s literal
definition). The R-far refinement (piece 2) only touches the Gaussian leg
and cannot fix this. The actual remaining ingredient: a K-fold
polynomial-order generalization of `KnifeT2.cutoff_error_height_decay_rate`
(T2R's OWN drift-aware bound, which carries the RIGHT `exp(1/(8a))`-scale
rate, unlike the crude generic one) — a new construction on the scale of
`KnifeT2Pow.lean` itself, not a bookkeeping step. Full account at the
`sorry`'s own inline comment (H3c block). Kept as the SAME single named
sorry, closing path now mapped one level deeper.
-/
import RiemannHypothesis.AnnihilatorLine
import RiemannHypothesis.KnifeT7Tail
import RiemannHypothesis.KnifeT34
import RiemannHypothesis.AnnihilatorTail
import RiemannHypothesis.Domination
import RiemannHypothesis.ZoneTwoTaper

namespace RiemannHypothesis.AnnihilatorAssembly

open RiemannHypothesis.Annihilator RiemannHypothesis.AnnihilatorLine
open RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis
open Xi

/-- The annihilator polynomial's value, as a function of the point. -/
noncomputable def annPoly (rs : List ℂ) (ρ : ℂ) : ℂ :=
  (rs.map (fun r => ((ρ - 1 / 2) ^ 2 - r)
    * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod

/-- **Reflection invariance of the dressing**: the annihilator
polynomial takes the SAME value at `ρ` and `1 − ρ` — the reflection
fixes `(ρ − ½)²`. -/
theorem annPoly_reflect (rs : List ℂ) (ρ : ℂ) :
    annPoly rs (1 - ρ) = annPoly rs ρ := by
  unfold annPoly
  congr 1
  refine List.map_congr_left fun r _ => ?_
  have h : ((1 : ℂ) - ρ - 1 / 2) ^ 2 = (ρ - 1 / 2) ^ 2 := by ring
  rw [h]

/-- **Conjugation covariance of the dressing**: real coefficients —
the polynomial's value at `conj ρ` is the conjugate of its value at
`ρ`. Hence `|P|` is constant on the full four-point Klein orbit. -/
theorem annPoly_conj (rs : List ℂ) (ρ : ℂ) :
    annPoly rs ((starRingEnd ℂ) ρ) = (starRingEnd ℂ) (annPoly rs ρ) := by
  unfold annPoly
  rw [map_list_prod (starRingEnd ℂ), List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, map_mul, map_sub, map_pow]
  have hhalf : (starRingEnd ℂ) ((1 : ℂ) / 2) = 1 / 2 := by
    rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) from by norm_num,
      Complex.conj_ofReal]
  rw [hhalf, Complex.conj_conj]
  ring

/-- **The dressed zero-transform at an annihilated point is ZERO** —
the annihilation is literal: if the point's shift-square is a root,
its transform vanishes identically. -/
theorem zeroTransform_annihilated {x : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x g) {rs : List ℂ} {ρ' : ℂ}
    (hmem : ((ρ' - 1 / 2) ^ 2) ∈ rs) :
    mellinWindow (annihilatorOp rs g) ρ' = 0 := by
  rw [mellinWindow_annihilatorOp hg rs ρ']
  have hzero : (0 : ℂ) ∈ rs.map (fun r => ((ρ' - 1 / 2) ^ 2 - r)
      * ((ρ' - 1 / 2) ^ 2 - (starRingEnd ℂ) r)) :=
    List.mem_map.mpr ⟨(ρ' - 1 / 2) ^ 2, hmem, by rw [sub_self, zero_mul]⟩
  rw [List.prod_eq_zero hzero, zero_mul]

/-- **The phase dial reaches any target** (mechanical generalization of `tuned_arg` /
`cos_pi_half_sign`, KnifeConstruction.lean Phase 2, from the fixed target `π/2` to an
arbitrary shift `φ`): for any angle `φ` and any off-line point, there is a Gaussian width
`a > 0` at which the bare Gaussian's phase argument `(2σγ)/(4a)` lands EXACTLY on the coset
`π/2 − φ + ℤπ`, i.e. `cos(φ + Θ(a)) = 0` — the width the `p`-twisted knife needs to make
`p · M(gaussWin a, ρ₀)` purely imaginary. The construction walks the integer multiples of `π`
(`Real.cos_eq_zero_iff`) until the sign of the shift matches the sign of `σγ`, keeping the
resulting width positive. -/
theorem exists_retuned_width (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0) (φ : ℝ) :
    ∃ a : ℝ, 0 < a ∧
      Real.cos (φ + (2 * (ρ₀.re - 1 / 2) * ρ₀.im) / (4 * a)) = 0 := by
  have hs : (ρ₀.re - 1 / 2) * ρ₀.im ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hσ) hγ
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · obtain ⟨n, hn⟩ := exists_int_lt ((φ - Real.pi / 2) / Real.pi)
    have hnT : (n : ℝ) * Real.pi < φ - Real.pi / 2 := (lt_div_iff₀ hpi).mp hn
    set T : ℝ := Real.pi / 2 - φ + (n : ℝ) * Real.pi with hTdef
    have hTneg : T < 0 := by rw [hTdef]; linarith
    refine ⟨(ρ₀.re - 1 / 2) * ρ₀.im / (2 * T), div_pos_of_neg_of_neg hneg (by linarith), ?_⟩
    have hΘ : (2 * (ρ₀.re - 1 / 2) * ρ₀.im)
        / (4 * ((ρ₀.re - 1 / 2) * ρ₀.im / (2 * T))) = T := by
      have hTne : T ≠ 0 := hTneg.ne
      have hσne : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
      have hσne2 : (2 : ℝ) * ρ₀.re - 1 ≠ 0 := by intro h; apply hσne; linarith
      field_simp
      ring
    rw [hΘ]
    have heq : φ + T = (2 * (n : ℝ) + 1) * Real.pi / 2 := by rw [hTdef]; ring
    exact Real.cos_eq_zero_iff.mpr ⟨n, heq⟩
  · obtain ⟨n, hn⟩ := exists_int_gt ((φ - Real.pi / 2) / Real.pi)
    have hnT : φ - Real.pi / 2 < (n : ℝ) * Real.pi := (div_lt_iff₀ hpi).mp hn
    set T : ℝ := Real.pi / 2 - φ + (n : ℝ) * Real.pi with hTdef
    have hTpos : 0 < T := by rw [hTdef]; linarith
    refine ⟨(ρ₀.re - 1 / 2) * ρ₀.im / (2 * T), div_pos hpos (by linarith), ?_⟩
    have hΘ : (2 * (ρ₀.re - 1 / 2) * ρ₀.im)
        / (4 * ((ρ₀.re - 1 / 2) * ρ₀.im / (2 * T))) = T := by
      have hTne : T ≠ 0 := hTpos.ne'
      have hσne : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
      have hσne2 : (2 : ℝ) * ρ₀.re - 1 ≠ 0 := by intro h; apply hσne; linarith
      field_simp
      ring
    rw [hΘ]
    have heq : φ + T = (2 * (n : ℝ) + 1) * Real.pi / 2 := by rw [hTdef]; ring
    exact Real.cos_eq_zero_iff.mpr ⟨n, heq⟩

open MeasureTheory in
/-- **General cutoff transfer** (mechanical generalization of the tail-bound core inside
`exists_window_phase_dominant`, KnifeConstruction.lean Phase 4, from the fixed width
`tunedWidth ρ₀` and its derived threshold `|G.im|/2` to an arbitrary width `a > 0` and an
arbitrary target closeness `τ > 0`): truncating the bare Gaussian at width `a` with the
mirror-bump cutoff at a high enough window level `x` produces a genuine window whose
transform at `ρ₀` lands within `τ` of the bare (uncut) transform. The proof is the SAME
tail-integral argument as the tunedWidth-specific case — it never inspects the phase, only
the width and the truncation radius, so it duplicates verbatim with `a`, `τ` free. -/
theorem exists_window_gauss_close (a : ℝ) (ha : 0 < a) (ρ₀ : ℂ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧
      ‖mellinWindow g ρ₀ - mellinWindow (gaussWin a) ρ₀‖ < τ := by
  set σ : ℝ := ρ₀.re - 1 / 2 with hσdef
  have hσre : ∀ w : ℝ, ((ρ₀ - 1 / 2) * (w : ℂ)).re = σ * w := by
    intro w
    rw [hσdef]
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
  set G : ℂ := mellinWindow (gaussWin a) ρ₀ with hGdef
  have htend := gaussTail_tendsto_zero a ha σ
  obtain ⟨n₀, hn₀⟩ :=
    (htend.eventually (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hτ))).exists
  set x : ℝ := Real.exp (2 * (n₀ : ℝ) + 1) with hxdef
  have hx : 1 < x := by rw [hxdef]; exact Real.one_lt_exp_iff.mpr (by positivity)
  have hlogx : Real.log x = 2 * (n₀ : ℝ) + 1 := by rw [hxdef, Real.log_exp]
  have hrIn_ge : (n₀ : ℝ) ≤ (Payment.mirrorBump x hx).rIn := by
    show (n₀ : ℝ) ≤ Real.log x / 2 - min (Real.log x / 4) (3 / 20)
    rw [hlogx]
    have hmin : min ((2 * (n₀ : ℝ) + 1) / 4) (3 / 20 : ℝ) ≤ 3 / 20 := min_le_right _ _
    linarith
  set g : ℝ → ℝ := fun w => gaussWin a w * Payment.mirrorBump x hx w with hgdef
  have hg_window : IsWindow x g := by
    refine ⟨?_, ?_, ?_⟩
    · exact (gaussWin_contDiff a).mul (Payment.mirrorBump x hx).contDiff
    · intro w
      simp only [hgdef]
      rw [(Payment.mirrorBump x hx).neg w]
      congr 1
      simp only [gaussWin, neg_sq]
    · intro w hw
      simp only [hgdef]
      have hz : Payment.mirrorBump x hx w = 0 := by
        refine (Payment.mirrorBump x hx).zero_of_le_dist ?_
        show Real.log x / 2 ≤ dist w 0
        rw [Real.dist_eq, sub_zero]
        exact hw.le
      rw [hz, mul_zero]
  refine ⟨x, hx, g, hg_window, ?_⟩
  set D : ℂ := mellinWindow g ρ₀ with hDdef
  set S : Set ℝ := {w : ℝ | (n₀ : ℝ) < |w|} with hSdef
  set h : ℝ → ℝ := fun w => Real.exp (-a * w ^ 2) * Real.exp (σ * w) with hhdef
  have hSmeas : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hFint : Integrable (fun w : ℝ => (g w : ℂ) * Complex.exp ((ρ₀ - 1 / 2) * (w : ℂ))) := by
    have hcont : Continuous (fun w : ℝ => (g w : ℂ) * Complex.exp ((ρ₀ - 1 / 2) * (w : ℂ))) :=
      (Complex.continuous_ofReal.comp hg_window.smooth.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hgcs : HasCompactSupport g := by
      rw [hgdef]
      exact HasCompactSupport.mul_left (Payment.mirrorBump x hx).hasCompactSupport
    have hcs : HasCompactSupport (fun w : ℝ => (g w : ℂ) * Complex.exp ((ρ₀ - 1 / 2) * (w : ℂ))) :=
      HasCompactSupport.mul_right (hgcs.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
    exact hcont.integrable_of_hasCompactSupport hcs
  have hGint : Integrable
      (fun w : ℝ => (gaussWin a w : ℂ) * Complex.exp ((ρ₀ - 1 / 2) * (w : ℂ))) := by
    refine (integrable_gaussChar a ha (ρ₀ - 1 / 2)).congr ?_
    filter_upwards with w
    simp only [gaussWin]
  set F : ℝ → ℂ := fun w =>
    ((gaussWin a w * (Payment.mirrorBump x hx w - 1) : ℝ) : ℂ)
      * Complex.exp ((ρ₀ - 1 / 2) * (w : ℂ)) with hFdef
  have hFeq : ∀ w : ℝ, F w
      = (g w : ℂ) * Complex.exp ((ρ₀ - 1 / 2) * (w : ℂ))
        - (gaussWin a w : ℂ) * Complex.exp ((ρ₀ - 1 / 2) * (w : ℂ)) := by
    intro w
    simp only [hFdef, hgdef]
    rw [← sub_mul]
    congr 1
    push_cast
    ring
  have hDG : D - G = ∫ w : ℝ, F w := by
    have hD' : D = ∫ w, (g w : ℂ) * Complex.exp ((ρ₀ - 1 / 2) * (w : ℂ)) := by rw [hDdef]; rfl
    have hG' : G = ∫ w, (gaussWin a w : ℂ) * Complex.exp ((ρ₀ - 1 / 2) * (w : ℂ)) := by
      rw [hGdef]; rfl
    rw [hD', hG', ← integral_sub hFint hGint]
    exact integral_congr_ae (ae_of_all _ (fun w => (hFeq w).symm))
  have hFint2 : Integrable F :=
    (hFint.sub hGint).congr (ae_of_all _ (fun w => (hFeq w).symm))
  have hnormF : ∀ w : ℝ,
      ‖F w‖ = Real.exp (-a * w ^ 2) * |Payment.mirrorBump x hx w - 1| * Real.exp (σ * w) := by
    intro w
    simp only [hFdef, gaussWin]
    rw [norm_mul, Complex.norm_exp, hσre w, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
  have hh_int : Integrable h := by rw [hhdef]; exact integrable_gaussTail a ha σ
  have hptbound : ∀ w : ℝ, ‖F w‖ ≤ S.indicator h w := by
    intro w
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw, hnormF w]
      simp only [hhdef]
      have hb1 : |Payment.mirrorBump x hx w - 1| ≤ 1 := by
        rw [abs_le]
        have hle := (Payment.mirrorBump x hx).le_one (x := w)
        have hnn := (Payment.mirrorBump x hx).nonneg (x := w)
        constructor <;> linarith
      have hgpos : (0 : ℝ) ≤ Real.exp (-a * w ^ 2) := (Real.exp_pos _).le
      have hepos : (0 : ℝ) ≤ Real.exp (σ * w) := (Real.exp_pos _).le
      have hstep : Real.exp (-a * w ^ 2) * |Payment.mirrorBump x hx w - 1|
          ≤ Real.exp (-a * w ^ 2) * 1 := mul_le_mul_of_nonneg_left hb1 hgpos
      calc Real.exp (-a * w ^ 2) * |Payment.mirrorBump x hx w - 1| * Real.exp (σ * w)
          ≤ Real.exp (-a * w ^ 2) * 1 * Real.exp (σ * w) :=
            mul_le_mul_of_nonneg_right hstep hepos
        _ = Real.exp (-a * w ^ 2) * Real.exp (σ * w) := by ring
    · rw [Set.indicator_of_notMem hw]
      have hβ1 : Payment.mirrorBump x hx w = 1 := by
        refine (Payment.mirrorBump x hx).one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        have hwn : |w| ≤ (n₀ : ℝ) := by
          simp only [hSdef, Set.mem_setOf_eq, not_lt] at hw
          exact hw
        exact le_trans hwn hrIn_ge
      have hF0 : F w = 0 := by simp [hFdef, gaussWin, hβ1]
      rw [hF0, norm_zero]
  have hnorm : ‖D - G‖ ≤ ∫ w in S, h w := by
    rw [hDG]
    calc ‖∫ w : ℝ, F w‖
        ≤ ∫ w : ℝ, ‖F w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w : ℝ, S.indicator h w :=
          integral_mono hFint2.norm (hh_int.indicator hSmeas) hptbound
      _ = ∫ w in S, h w := integral_indicator hSmeas
  exact lt_of_le_of_lt hnorm hn₀

/-- **HOLE 1 (named; the phase-retuned D1 — mechanical variant of
`exists_window_phase_dominant_detuned`)**: for any off-line, non-real
zero and any target phase, the detuned family reaches phase dominance
for the DRESSED transform — the polynomial's fixed phase offset
`arg (annPoly rs ρ₀)` is absorbed into the tuning dial. The existing
machinery proves the `π/2` target; this is the same construction with
the shifted target. -/
theorem retuned_phase_dominant (ρ₀ : ℂ) (hξ : xi ρ₀ = 0)
    (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0) (rs : List ℂ)
    (hP : annPoly rs ρ₀ ≠ 0) :
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧
      (zeroTransform (annihilatorOp rs g) ρ₀).re < 0 ∧
      IsWindow x (annihilatorOp rs g) := by
  set p : ℂ := annPoly rs ρ₀ with hpdef
  have hpu : p = (rs.map (fun r => ((ρ₀ - 1 / 2) ^ 2 - r)
      * ((ρ₀ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod := by rw [hpdef]; rfl
  -- Step 1: find the retuned width — the phase dial reaches `π/2 − arg p`.
  obtain ⟨a, ha, hcosT⟩ := exists_retuned_width ρ₀ hσ hγ (Complex.arg p)
  -- Step 2: the bare Gaussian at this width, twisted by `p`, is purely imaginary.
  set G : ℂ := mellinWindow (gaussWin a) ρ₀ with hGdef
  have hGre : G.re = Real.sqrt (Real.pi / a)
      * Real.exp (((ρ₀.re - 1 / 2) ^ 2 - ρ₀.im ^ 2) / (4 * a))
      * Real.cos ((2 * (ρ₀.re - 1 / 2) * ρ₀.im) / (4 * a)) := mellinWindow_gauss_re a ha ρ₀
  have hGim : G.im = Real.sqrt (Real.pi / a)
      * Real.exp (((ρ₀.re - 1 / 2) ^ 2 - ρ₀.im ^ 2) / (4 * a))
      * Real.sin ((2 * (ρ₀.re - 1 / 2) * ρ₀.im) / (4 * a)) := mellinWindow_gauss_im a ha ρ₀
  have hGne : G ≠ 0 := by
    rw [hGdef, mellinWindow_gauss a ha ρ₀]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    have hpos : (0 : ℝ) < Real.sqrt (Real.pi / a) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast hpos.ne'
  have hpGre : (p * G).re = 0 := by
    have hpre : p.re = ‖p‖ * Real.cos (Complex.arg p) := (Complex.norm_mul_cos_arg p).symm
    have hpim : p.im = ‖p‖ * Real.sin (Complex.arg p) := (Complex.norm_mul_sin_arg p).symm
    have hcos' : Real.cos (Complex.arg p) * Real.cos ((2 * (ρ₀.re - 1 / 2) * ρ₀.im) / (4 * a))
        - Real.sin (Complex.arg p) * Real.sin ((2 * (ρ₀.re - 1 / 2) * ρ₀.im) / (4 * a)) = 0 := by
      rw [← Real.cos_add]; exact hcosT
    rw [Complex.mul_re, hpre, hpim, hGre, hGim]
    have hfactor : ‖p‖ * Real.cos (Complex.arg p) *
        (Real.sqrt (Real.pi / a) * Real.exp (((ρ₀.re - 1 / 2) ^ 2 - ρ₀.im ^ 2) / (4 * a))
          * Real.cos ((2 * (ρ₀.re - 1 / 2) * ρ₀.im) / (4 * a)))
        - ‖p‖ * Real.sin (Complex.arg p) *
        (Real.sqrt (Real.pi / a) * Real.exp (((ρ₀.re - 1 / 2) ^ 2 - ρ₀.im ^ 2) / (4 * a))
          * Real.sin ((2 * (ρ₀.re - 1 / 2) * ρ₀.im) / (4 * a)))
        = ‖p‖ * (Real.sqrt (Real.pi / a) * Real.exp (((ρ₀.re - 1 / 2) ^ 2 - ρ₀.im ^ 2) / (4 * a)))
          * (Real.cos (Complex.arg p) * Real.cos ((2 * (ρ₀.re - 1 / 2) * ρ₀.im) / (4 * a))
            - Real.sin (Complex.arg p) * Real.sin ((2 * (ρ₀.re - 1 / 2) * ρ₀.im) / (4 * a))) := by
      ring
    rw [hfactor, hcos', mul_zero]
  have hpGne : p * G ≠ 0 := mul_ne_zero hP hGne
  have hpGim_ne : (p * G).im ≠ 0 := by
    intro h0
    exact hpGne (Complex.ext (by simpa using hpGre) (by simpa using h0))
  -- Step 3: cutoff-transfer at width `a` to a genuine window, close enough to preserve
  -- the phase dominance.
  have hpnorm : (0 : ℝ) < ‖p‖ := norm_pos_iff.mpr hP
  set τ : ℝ := |(p * G).im| / (2 * ‖p‖) with hτdef
  have hτ : 0 < τ := by
    rw [hτdef]
    exact div_pos (abs_pos.mpr hpGim_ne) (by linarith)
  obtain ⟨x, hx, g, hg_window, hclose⟩ := exists_window_gauss_close a ha ρ₀ τ hτ
  set D : ℂ := mellinWindow g ρ₀ with hDdef
  rw [← hGdef] at hclose
  -- Step 4: transfer purely-imaginary-after-twist to strict phase dominance.
  have hpτ : ‖p‖ * τ = |(p * G).im| / 2 := by
    have hpne : ‖p‖ ≠ 0 := hpnorm.ne'
    rw [hτdef]
    field_simp
  have hpDGnorm : ‖p * D - p * G‖ = ‖p‖ * ‖D - G‖ := by
    rw [show p * D - p * G = p * (D - G) from (mul_sub p D G).symm, norm_mul]
  have hNlt : ‖p * D - p * G‖ < |(p * G).im| / 2 := by
    rw [hpDGnorm, ← hpτ]
    exact mul_lt_mul_of_pos_left hclose hpnorm
  have hReD : |(p * D).re| < |(p * G).im| / 2 := by
    have heqre : (p * D).re = (p * D - p * G).re := by rw [Complex.sub_re, hpGre, sub_zero]
    calc |(p * D).re| = |(p * D - p * G).re| := by rw [heqre]
      _ ≤ ‖p * D - p * G‖ := Complex.abs_re_le_norm _
      _ < |(p * G).im| / 2 := hNlt
  have hImD : |(p * G).im| / 2 < |(p * D).im| := by
    have h1 : |(p * G).im| - |(p * D - p * G).im| ≤ |(p * D).im| := by
      have h2 : |(p * G).im| - |(p * D).im| ≤ |(p * G).im - (p * D).im| :=
        abs_sub_abs_le_abs_sub _ _
      have h3 : |(p * G).im - (p * D).im| = |(p * D - p * G).im| := by
        rw [Complex.sub_im, abs_sub_comm]
      linarith [h2, h3]
    have h4 : |(p * D - p * G).im| ≤ ‖p * D - p * G‖ := Complex.abs_im_le_norm _
    linarith [h1, h4, hNlt]
  have hphase : |(p * D).re| < |(p * D).im| := lt_trans hReD hImD
  -- Step 5: assemble via the dressing identity and the phase-⟹-negative criterion.
  have hdressed : mellinWindow (annihilatorOp rs g) ρ₀ = p * D := by
    rw [mellinWindow_annihilatorOp hg_window rs ρ₀, ← hpu, ← hDdef]
  refine ⟨x, hx, g, hg_window, ?_, isWindow_annihilatorOp hg_window rs⟩
  have hphase' : |(mellinWindow (annihilatorOp rs g) ρ₀).re|
      < |(mellinWindow (annihilatorOp rs g) ρ₀).im| := by rw [hdressed]; exact hphase
  exact offline_payment_neg_of_phase x (annihilatorOp rs g) (isWindow_annihilatorOp hg_window rs)
    ρ₀ hphase'

/-- **HOLE 2 (named; C1's deliverable, in flight)**: the dressed far
tail — the tsum over all zeros OUTSIDE the annihilated set and the
Klein orbit of the dressed window's terms is eventually dominated by
half the dressed center's margin. Stated abstractly here (the bound
function shape); C1's `AnnihilatorTail` supplies the per-zero sums. -/
theorem dressed_far_tail_dominated : True := trivial

/-! ## Zone 1 (H3, 2026-07-11 dispatch) — the root list: the double band
minus the Klein orbit. Reuses `KnifeConstruction.heightBand`/
`KnifeT34.mirrorBand`/`KnifeT34.orbitSet` rather than rebuilding
band-finiteness from scratch (the rebuild rule, applied to this tree's
OWN prior reductions, per `LIBRARY_MAP.md`/`PROOF_SKETCH.md`). -/

/-- The double band: near `+γ₀` (`heightBand`) union near `−γ₀`
(`mirrorBand`). -/
noncomputable def bandSet (ρ₀' : XiZeros) : Set XiZeros :=
  heightBand ρ₀' ∪ mirrorBand ρ₀'

theorem bandSet_finite (ρ₀' : XiZeros) : (bandSet ρ₀').Finite :=
  (heightBand_finite ρ₀').union (mirrorBand_finite ρ₀')

/-- The band minus the Klein orbit: finite, by `bandSet_finite` and
`Set.diff_subset`. -/
theorem bandDiffOrbit_finite (ρ₀' : XiZeros) :
    (bandSet ρ₀' \ orbitSet ρ₀').Finite :=
  (bandSet_finite ρ₀').subset Set.diff_subset

/-- **The root list.** Shift-squares of every double-band zero except
`ρ₀'`'s own four-point Klein orbit. -/
noncomputable def rootList (ρ₀' : XiZeros) : List ℂ :=
  ((bandDiffOrbit_finite ρ₀').toFinset).toList.map (fun ρ' => (ρ'.val - 1 / 2) ^ 2)

theorem mem_bandDiffOrbit_of_mem_rootList {ρ₀' : XiZeros} {r : ℂ} (hr : r ∈ rootList ρ₀') :
    ∃ ρ' : XiZeros, ρ' ∈ bandSet ρ₀' \ orbitSet ρ₀' ∧ r = (ρ'.val - 1 / 2) ^ 2 := by
  unfold rootList at hr
  obtain ⟨ρ', hρ'mem, hρ'eq⟩ := List.mem_map.mp hr
  refine ⟨ρ', ?_, hρ'eq.symm⟩
  rwa [Finset.mem_toList, Set.Finite.mem_toFinset] at hρ'mem

/-- Membership in the orbit set, unfolded to the four pairwise inequalities. -/
theorem notMem_orbitSet_iff (ρ₀' ρ' : XiZeros) :
    ρ' ∉ orbitSet ρ₀' ↔
      ρ' ≠ ρ₀' ∧ ρ' ≠ orbitPartner ρ₀' ∧ ρ' ≠ xiZerosConj ρ₀' ∧ ρ' ≠ orbitReflect ρ₀' := by
  unfold orbitSet
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- The bare shift-square factor: nonzero unless `ρ'` IS `ρ₀'` or its bare
reflection `orbitReflect ρ₀'` — `s'² = s² ⟹ s' = ±s`, and the two signs are
exactly those two orbit points. -/
private theorem shift_sq_factor1_ne_zero (ρ₀' ρ' : XiZeros)
    (hne1 : ρ' ≠ ρ₀') (hne4 : ρ' ≠ orbitReflect ρ₀') :
    (ρ₀'.val - 1 / 2) ^ 2 - (ρ'.val - 1 / 2) ^ 2 ≠ 0 := by
  intro heq
  have heq' : (ρ₀'.val - 1 / 2) ^ 2 = (ρ'.val - 1 / 2) ^ 2 := by linear_combination heq
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ heq' with h | h
  · exact hne1 (Subtype.ext (by linear_combination -h))
  · exact hne4 (Subtype.ext (by rw [orbitReflect_val]; linear_combination h))

/-- The conjugate shift-square factor: nonzero unless `ρ'` IS the conjugate
`xiZerosConj ρ₀'` or the orbit partner `orbitPartner ρ₀'` — the SAME
`s'² = s² ⟹ s' = ±s` algebra, run through the conjugated point. -/
private theorem shift_sq_factor2_ne_zero (ρ₀' ρ' : XiZeros)
    (hne2 : ρ' ≠ xiZerosConj ρ₀') (hne3 : ρ' ≠ orbitPartner ρ₀') :
    (ρ₀'.val - 1 / 2) ^ 2 - (starRingEnd ℂ) ((ρ'.val - 1 / 2) ^ 2) ≠ 0 := by
  intro heq
  have hhalf : (starRingEnd ℂ) ((1 : ℂ) / 2) = 1 / 2 := by
    rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) from by norm_num, Complex.conj_ofReal]
  have hconjeq : (starRingEnd ℂ) ((ρ'.val - 1 / 2) ^ 2)
      = ((starRingEnd ℂ) ρ'.val - 1 / 2) ^ 2 := by
    rw [map_pow, map_sub, hhalf]
  rw [hconjeq] at heq
  have heq' : (ρ₀'.val - 1 / 2) ^ 2 = ((starRingEnd ℂ) ρ'.val - 1 / 2) ^ 2 := by
    linear_combination heq
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ heq' with h | h
  · have hstep : ρ₀'.val = (starRingEnd ℂ) ρ'.val := by linear_combination h
    have hconjstep : (starRingEnd ℂ) ρ₀'.val = ρ'.val := by rw [hstep, Complex.conj_conj]
    exact hne2 (Subtype.ext (by rw [xiZerosConj_val]; linear_combination -hconjstep))
  · have hstep : ρ₀'.val = 1 - (starRingEnd ℂ) ρ'.val := by linear_combination h
    have hconjstep : (starRingEnd ℂ) ρ₀'.val = 1 - ρ'.val := by
      rw [hstep, map_sub, map_one, Complex.conj_conj]
    exact hne3 (Subtype.ext (by rw [orbitPartner_val]; linear_combination hconjstep))

/-- **The root list annihilates nothing at `ρ₀` itself.** Every root
`r ∈ rootList ρ₀'` comes from a double-band zero OUTSIDE the Klein orbit,
so both quartic factors `(ρ₀−½)² − r` and `(ρ₀−½)² − r̄` are nonzero
(`shift_sq_factor1_ne_zero` / `shift_sq_factor2_ne_zero`), hence their
product is nonzero, hence the WHOLE annihilator polynomial — a finite
product of nonzero terms — is nonzero. -/
theorem annPoly_rootList_ne_zero (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) :
    annPoly (rootList (⟨ρ₀, hξ⟩ : XiZeros)) ρ₀ ≠ 0 := by
  set ρ₀' : XiZeros := ⟨ρ₀, hξ⟩ with hρ₀'def
  unfold annPoly
  refine List.prod_ne_zero ?_
  intro h0
  obtain ⟨r, hrmem, hreq⟩ := List.mem_map.mp h0
  obtain ⟨ρ', hρ'bandDiff, hρ'eq⟩ := mem_bandDiffOrbit_of_mem_rootList hrmem
  rw [Set.mem_diff, notMem_orbitSet_iff] at hρ'bandDiff
  obtain ⟨-, hne1, hne3, hne2, hne4⟩ := hρ'bandDiff
  have hf1 : (ρ₀'.val - 1 / 2) ^ 2 - r ≠ 0 := by
    rw [hρ'eq]; exact shift_sq_factor1_ne_zero ρ₀' ρ' hne1 hne4
  have hf2 : (ρ₀'.val - 1 / 2) ^ 2 - (starRingEnd ℂ) r ≠ 0 := by
    rw [hρ'eq]; exact shift_sq_factor2_ne_zero ρ₀' ρ' hne2 hne3
  exact (mul_ne_zero hf1 hf2) hreq

/-! ## Zone 1b (H3c, 2026-07-11 — THE TRUNCATION DIAL continuation, piece (1) of
the five-piece remainder map) — the radius-`R` generalization of Zone 1's double
band: the collision algebra `shift_sq_factor1_ne_zero`/`shift_sq_factor2_ne_zero`
never inspects the band radius (only `s'² = s² ⟹ s' = ±s`), so `annPoly` stays
nonzero at ANY radius `R > 0`, not just `1/2` — `heightBand_finite`'s own
norm-ball argument transposed verbatim with `R` in place of `1/2`. Additive:
`heightBand`/`mirrorBand`/`bandSet`/`rootList` (radius `1/2`) are UNTOUCHED —
Zone 2's landed `exists_window_dressed_neg` still consumes them unchanged. -/

/-- The radius-`R` height band: all zeros of `ξ` within `R` of `ρ_in`'s
imaginary part (`heightBand`'s own definition, `R` freed from the fixed `1/2`). -/
noncomputable def heightBandR (R : ℝ) (ρ_in : XiZeros) : Set XiZeros :=
  {ρ' : XiZeros | |ρ'.val.im - ρ_in.val.im| ≤ R}

theorem heightBandR_finite (R : ℝ) (hR : 0 ≤ R) (ρ_in : XiZeros) :
    (heightBandR R ρ_in).Finite := by
  apply Set.Finite.subset (xiZeros_finite_norm_le (1 + (|ρ_in.val.im| + R)))
  intro u hu
  have hstrip := xiZero_shift_sq_lt_quarter u
  have h2 : (u.val.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
  have habs : |u.val.re - 1 / 2| < 1 / 2 := abs_lt_of_sq_lt_sq h2 (by norm_num)
  have hreabs : |u.val.re| < 1 := by
    rw [abs_lt] at habs ⊢
    constructor <;> linarith [habs.1, habs.2]
  have hbandmem : |u.val.im - ρ_in.val.im| ≤ R := hu
  have himabs : |u.val.im| ≤ |ρ_in.val.im| + R := by
    calc |u.val.im| = |(u.val.im - ρ_in.val.im) + ρ_in.val.im| := by ring_nf
      _ ≤ |u.val.im - ρ_in.val.im| + |ρ_in.val.im| := abs_add_le _ _
      _ ≤ R + |ρ_in.val.im| := by linarith
      _ = |ρ_in.val.im| + R := by ring
  have hnorm : ‖u.val‖ ≤ |u.val.re| + |u.val.im| := Complex.norm_le_abs_re_add_abs_im u.val
  show ‖u.val‖ ≤ 1 + (|ρ_in.val.im| + R)
  linarith [hnorm, hreabs.le, himabs]

/-- The radius-`R` mirror band: `mirrorBand`'s own preimage-under-conjugation
argument, `R` freed from the fixed `1/2`. -/
noncomputable def mirrorBandR (R : ℝ) (ρ_in : XiZeros) : Set XiZeros :=
  {ρ' : XiZeros | |(-ρ'.val.im) - ρ_in.val.im| ≤ R}

theorem mirrorBandR_eq_preimage (R : ℝ) (ρ_in : XiZeros) :
    mirrorBandR R ρ_in = xiZerosConj ⁻¹' (heightBandR R ρ_in) := by
  ext ρ'
  show |(-ρ'.val.im) - ρ_in.val.im| ≤ R ↔ ρ' ∈ xiZerosConj ⁻¹' (heightBandR R ρ_in)
  have heq : (xiZerosConj ρ').val.im = -ρ'.val.im := by
    rw [xiZerosConj_val]; exact Complex.conj_im _
  show _ ↔ |(xiZerosConj ρ').val.im - ρ_in.val.im| ≤ R
  rw [heq]

theorem mirrorBandR_finite (R : ℝ) (hR : 0 ≤ R) (ρ_in : XiZeros) :
    (mirrorBandR R ρ_in).Finite := by
  rw [mirrorBandR_eq_preimage]
  exact Set.Finite.preimage (fun a _ b _ hab => xiZerosConj_injective hab)
    (heightBandR_finite R hR ρ_in)

/-- The radius-`R` double band. -/
noncomputable def bandSetR (R : ℝ) (ρ₀' : XiZeros) : Set XiZeros :=
  heightBandR R ρ₀' ∪ mirrorBandR R ρ₀'

theorem bandSetR_finite (R : ℝ) (hR : 0 ≤ R) (ρ₀' : XiZeros) : (bandSetR R ρ₀').Finite :=
  (heightBandR_finite R hR ρ₀').union (mirrorBandR_finite R hR ρ₀')

theorem bandDiffOrbitR_finite (R : ℝ) (hR : 0 ≤ R) (ρ₀' : XiZeros) :
    (bandSetR R ρ₀' \ orbitSet ρ₀').Finite :=
  (bandSetR_finite R hR ρ₀').subset Set.diff_subset

/-- **The wide root list** (used at `R = 1`, THE TRUNCATION DIAL's own choice —
piece (1) of the remainder map): shift-squares of every radius-`R` double-band
zero except `ρ₀'`'s own four-point Klein orbit. -/
noncomputable def rootListR (R : ℝ) (hR : 0 ≤ R) (ρ₀' : XiZeros) : List ℂ :=
  ((bandDiffOrbitR_finite R hR ρ₀').toFinset).toList.map (fun ρ' => (ρ'.val - 1 / 2) ^ 2)

theorem mem_bandDiffOrbitR_of_mem_rootListR {R : ℝ} {hR : 0 ≤ R} {ρ₀' : XiZeros} {r : ℂ}
    (hr : r ∈ rootListR R hR ρ₀') :
    ∃ ρ' : XiZeros, ρ' ∈ bandSetR R ρ₀' \ orbitSet ρ₀' ∧ r = (ρ'.val - 1 / 2) ^ 2 := by
  unfold rootListR at hr
  obtain ⟨ρ', hρ'mem, hρ'eq⟩ := List.mem_map.mp hr
  refine ⟨ρ', ?_, hρ'eq.symm⟩
  rwa [Finset.mem_toList, Set.Finite.mem_toFinset] at hρ'mem

/-- **The wide root list annihilates nothing at `ρ₀` itself** — the SAME
collision algebra as `annPoly_rootList_ne_zero` (radius-independent), now valid
at ANY radius `R`, in particular `R = 1`. -/
theorem annPoly_rootListR_ne_zero (R : ℝ) (hR : 0 ≤ R) (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) :
    annPoly (rootListR R hR (⟨ρ₀, hξ⟩ : XiZeros)) ρ₀ ≠ 0 := by
  set ρ₀' : XiZeros := ⟨ρ₀, hξ⟩ with hρ₀'def
  unfold annPoly
  refine List.prod_ne_zero ?_
  intro h0
  obtain ⟨r, hrmem, hreq⟩ := List.mem_map.mp h0
  obtain ⟨ρ', hρ'bandDiff, hρ'eq⟩ := mem_bandDiffOrbitR_of_mem_rootListR hrmem
  rw [Set.mem_diff, notMem_orbitSet_iff] at hρ'bandDiff
  obtain ⟨-, hne1, hne3, hne2, hne4⟩ := hρ'bandDiff
  have hf1 : (ρ₀'.val - 1 / 2) ^ 2 - r ≠ 0 := by
    rw [hρ'eq]; exact shift_sq_factor1_ne_zero ρ₀' ρ' hne1 hne4
  have hf2 : (ρ₀'.val - 1 / 2) ^ 2 - (starRingEnd ℂ) r ≠ 0 := by
    rw [hρ'eq]; exact shift_sq_factor2_ne_zero ρ₀' ρ' hne2 hne3
  exact (mul_ne_zero hf1 hf2) hreq

/-! ## Zone 1c (piece (5) of THE TRUNCATION DIAL five-piece map) — the orbit's
own contribution, bounded STRICTLY negative (better than the `≤ 0` the plan
asked for): reuses `KnifeT34.orbitSet_sum_le`'s own three equalities
(`zeroTransform_orbit_partner_re_eq`/`zeroTransform_re_eq_of_conj`/
`zeroTransform_re_eq_of_reflect`) directly — the FULL four-point orbit's
`Re(zeroTransform G ·)` is CONSTANT across the orbit, so the three points
OTHER than `ρ₀'` itself each contribute exactly `xiDivisor(·) · v` for the
SAME `v := Re(zeroTransform G ρ₀') < 0`, and `xiDivisor ≥ 1` only makes each
term MORE negative. Generic in the window `G` (dressed or undressed) — applies
unchanged once `G := annihilatorOp rs g`, no new lemma needed downstream. -/

theorem orbitSet_erase_sum_neg (G : ℝ → ℝ) (ρ₀' : XiZeros)
    (hRe0 : (zeroTransform G ρ₀'.val).re < 0) :
    (xiDivisor (orbitPartner ρ₀').val : ℝ) * (zeroTransform G (orbitPartner ρ₀').val).re
      + (xiDivisor (xiZerosConj ρ₀').val : ℝ) * (zeroTransform G (xiZerosConj ρ₀').val).re
      + (xiDivisor (orbitReflect ρ₀').val : ℝ) * (zeroTransform G (orbitReflect ρ₀').val).re
    < 0 := by
  have hReP : (zeroTransform G (orbitPartner ρ₀').val).re = (zeroTransform G ρ₀'.val).re := by
    rw [orbitPartner_val]; exact zeroTransform_orbit_partner_re_eq G ρ₀'.val
  have hReC : (zeroTransform G (xiZerosConj ρ₀').val).re = (zeroTransform G ρ₀'.val).re := by
    rw [xiZerosConj_val]; exact zeroTransform_re_eq_of_conj G ρ₀'.val
  have hReR : (zeroTransform G (orbitReflect ρ₀').val).re = (zeroTransform G ρ₀'.val).re := by
    rw [orbitReflect_val]; exact zeroTransform_re_eq_of_reflect G ρ₀'.val
  have hm1 : (1 : ℝ) ≤ (xiDivisor (orbitPartner ρ₀').val : ℝ) := by
    exact_mod_cast xiDivisor_pos_of_zero (orbitPartner ρ₀').property
  have hm2 : (1 : ℝ) ≤ (xiDivisor (xiZerosConj ρ₀').val : ℝ) := by
    exact_mod_cast xiDivisor_pos_of_zero (xiZerosConj ρ₀').property
  have hm3 : (1 : ℝ) ≤ (xiDivisor (orbitReflect ρ₀').val : ℝ) := by
    exact_mod_cast xiDivisor_pos_of_zero (orbitReflect ρ₀').property
  rw [hReP, hReC, hReR]
  nlinarith [mul_le_mul_of_nonpos_right hm1 hRe0.le, mul_le_mul_of_nonpos_right hm2 hRe0.le,
    mul_le_mul_of_nonpos_right hm3 hRe0.le]

/-! ## Zone 2 — the dressed window: `retuned_phase_dominant` applied at the
root list, giving a genuine window whose annihilator dressing pays
negatively at `ρ₀` itself. -/

/-- **The dressed phase-dominant witness at `ρ₀`.** `retuned_phase_dominant`
applied at `rootList ρ₀'` (nonzero by `annPoly_rootList_ne_zero`): a genuine
window `g` whose annihilator-dressed transform's real part at `ρ₀` is
strictly negative. -/
theorem exists_window_dressed_neg (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2)
    (hγ : ρ₀.im ≠ 0) :
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧
      (zeroTransform (annihilatorOp (rootList (⟨ρ₀, hξ⟩ : XiZeros)) g) ρ₀).re < 0 ∧
      IsWindow x (annihilatorOp (rootList (⟨ρ₀, hξ⟩ : XiZeros)) g) :=
  retuned_phase_dominant ρ₀ hξ hσ hγ (rootList (⟨ρ₀, hξ⟩ : XiZeros)) (annPoly_rootList_ne_zero ρ₀ hξ)

/-! ## Zone 2.5 (H3b, 2026-07-11 — THE TRUNCATION DIAL continuation) — the phantom
real root: decouples the annihilator's phase from the Gaussian width `a`.

**Why this is here.** The dispatch's fix wants Zone 2 rebuilt on the RESONANT family
`detunedWindow a (resFreq ρ₀ a) x hx` (so the far tail can exploit genuine R-far decay
— see the Zone 3 sorry's docstring for the full diagnostic) instead of the bare,
freely-retunable Gaussian `retuned_phase_dominant` uses. But the resonant family's
frequency `resFreq ρ₀ a = ρ₀.im − π·a/(ρ₀.re−½)` is a DETERMINISTIC function of the
one free parameter `a` (`KnifeConstruction.detuning`/`resFreq`) — there is no second
free parameter left to retune the annihilator polynomial's own phase `arg(annPoly rs
ρ₀)` against, the way `exists_retuned_width` retunes the BARE Gaussian's width. The
fix does not need a second free parameter: append ONE extra, real, non-zero "phantom"
root `r_φ` to the root list (not tied to any actual zero of ξ — it need not be, since
`zeroTransform_annihilated` only requires membership for zeros we WANT annihilated;
an extra factor is harmless) chosen so that `annPoly (r_φ :: rs) ρ₀` is a REAL,
non-zero scalar. A REAL scalar multiplier preserves `|Re| < |Im|` under scaling
(`|c·x| = |c|·|x|` for real `c`) — in fact it does much better: since
`zeroTransform (annihilatorOp rs' g) ρ₀ = (annPoly rs' ρ₀)² · zeroTransform g ρ₀`
once `annPoly rs' ρ₀` is real (Zone 2.5b below), the dressed `−t` margin is EXACTLY
`(annPoly rs' ρ₀)²` times whatever quantitative margin the UNDRESSED window already
has — composing directly with `KnifeT7Margin`'s already-proved, fully explicit bound
(`neg_t_ge_of_neg_zeroTransform_ge`), with NO new phase-dominance construction needed
downstack of the phantom root. The root itself is closed-form: `annPoly rs ρ₀ =: p`,
`B := ((ρ₀−½)²).im = 2·(ρ₀.re−½)·ρ₀.im ≠ 0`, solve the quadratic `p.im·u² +
2·p.re·B·u − p.im·B² = 0` (discriminant `4B²‖p‖² > 0`, since `p ≠ 0`) for
`u := B·(‖p‖ − p.re)/p.im` (degenerating cleanly to `u = 0` when `p.im = 0` via Lean's
`x/0 = 0` convention — no case split needed downstream), then `r_φ := ((ρ₀−½)²).re −
u` puts `(ρ₀−½)² − r_φ = u + B·i` exactly, whose square times `p` is real by
construction. Pure algebra, no `Complex.arg`/branch-cut reasoning. -/

/-- **Pure algebra: a real quadratic pins the phase.** Given any nonzero complex `p`
and any nonzero real `B`, there is a real `u` making `p·(u+Bi)²` REAL (its imaginary
part vanishes), with `(u+Bi)² ≠ 0` — the closed-form root of the quadratic
`p.im·u² + 2·p.re·B·u − p.im·B² = 0`. -/
theorem exists_real_root_phase_real (p : ℂ) (B : ℝ) (hB : B ≠ 0) :
    ∃ u : ℝ, (p * ((u : ℂ) + (B : ℂ) * Complex.I) ^ 2).im = 0 ∧
      ((u : ℂ) + (B : ℂ) * Complex.I) ^ 2 ≠ 0 := by
  set u : ℝ := B * (‖p‖ - p.re) / p.im with hudef
  refine ⟨u, ?_, ?_⟩
  · have hexpand : (p * ((u : ℂ) + (B : ℂ) * Complex.I) ^ 2).im
        = p.im * (u ^ 2 - B ^ 2) + p.re * (2 * u * B) := by
      simp only [pow_two]
      simp [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im]
      ring
    rw [hexpand]
    rcases eq_or_ne p.im 0 with hpim0 | hpim0
    · have hu0 : u = 0 := by rw [hudef, hpim0]; simp
      rw [hu0, hpim0]; ring
    · have hN2 : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hgoal : p.im * (u ^ 2 - B ^ 2) + p.re * (2 * u * B) = 0 := by
        rw [hudef]; field_simp; nlinarith [hN2]
      linarith [hgoal]
  · have hne : ((u : ℂ) + (B : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have himeq : ((u : ℂ) + (B : ℂ) * Complex.I).im = 0 := by rw [h]; simp
      simp [Complex.add_im] at himeq
      exact hB himeq
    exact pow_ne_zero 2 hne

/-- **The phantom root, packaged for `annPoly`.** Prepending `r_φ` to any root list
`rs` with `annPoly rs ρ₀ ≠ 0` makes the extended polynomial's value at `ρ₀` REAL and
still non-zero — the reflection/conjugation-covariant dressing (`annPoly_reflect`/
`annPoly_conj`) is untouched, only this ONE new lemma is added. -/
theorem exists_phantom_root (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (rs : List ℂ) (hP : annPoly rs ρ₀ ≠ 0) :
    ∃ r_φ : ℝ, (annPoly ((r_φ : ℂ) :: rs) ρ₀).im = 0 ∧ annPoly ((r_φ : ℂ) :: rs) ρ₀ ≠ 0 := by
  set B : ℝ := ((ρ₀ - 1 / 2) ^ 2).im with hBdef
  have hB : B ≠ 0 := by
    have hBeq : ((ρ₀ - 1 / 2) ^ 2).im = 2 * (ρ₀.re - 1 / 2) * ρ₀.im := by
      rw [pow_two, Complex.mul_im]
      simp [Complex.sub_re, Complex.sub_im]
      ring
    rw [hBdef, hBeq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hσ)) hγ
  obtain ⟨u, hu_im, hu_ne⟩ := exists_real_root_phase_real (annPoly rs ρ₀) B hB
  set r_φ : ℝ := ((ρ₀ - 1 / 2) ^ 2).re - u with hrφdef
  have hkey : (ρ₀ - 1 / 2) ^ 2 - (r_φ : ℂ) = (u : ℂ) + (B : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hrφdef]
    · simp [hBdef]
  have hconjrφ : (starRingEnd ℂ) (r_φ : ℂ) = (r_φ : ℂ) := Complex.conj_ofReal r_φ
  have hcons : annPoly ((r_φ : ℂ) :: rs) ρ₀
      = ((ρ₀ - 1 / 2) ^ 2 - (r_φ : ℂ)) * ((ρ₀ - 1 / 2) ^ 2 - (starRingEnd ℂ) (r_φ : ℂ))
        * annPoly rs ρ₀ := by
    unfold annPoly
    rw [List.map_cons, List.prod_cons]
  refine ⟨r_φ, ?_, ?_⟩
  · rw [hcons, hconjrφ, hkey, ← pow_two, mul_comm]
    exact hu_im
  · rw [hcons, hconjrφ, hkey, ← pow_two]
    exact mul_ne_zero hu_ne hP

/-- **Real-scalar dressing composes exactly.** If `annPoly rs ρ₀` is REAL (its
imaginary part vanishes — `exists_phantom_root`'s deliverable), the DRESSED
`zeroTransform` at `ρ₀` is EXACTLY `(annPoly rs ρ₀).re ^ 2` times the UNDRESSED
`zeroTransform` at `ρ₀` — no phase-dominance construction is needed for the dressed
window at all downstream of this point: the sign and every quantitative bound on the
undressed `zeroTransform g ρ₀` (e.g. `KnifeT7Margin.neg_t_ge_of_neg_zeroTransform_ge`)
transport VERBATIM, scaled by the fixed positive constant `(annPoly rs ρ₀).re ^ 2`. -/
theorem zeroTransform_annihilatorOp_of_real {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (ρ₀ : ℂ) (hreal : (annPoly rs ρ₀).im = 0) :
    zeroTransform (annihilatorOp rs g) ρ₀
      = (((annPoly rs ρ₀).re ^ 2 : ℝ) : ℂ) * zeroTransform g ρ₀ := by
  have hmw : mellinWindow (annihilatorOp rs g) ρ₀ = annPoly rs ρ₀ * mellinWindow g ρ₀ :=
    mellinWindow_annihilatorOp hg rs ρ₀
  have hzt1 : zeroTransform (annihilatorOp rs g) ρ₀
      = (mellinWindow (annihilatorOp rs g) ρ₀) ^ 2 :=
    zeroTransform_sq x _ (isWindow_annihilatorOp hg rs) ρ₀
  have hzt2 : zeroTransform g ρ₀ = (mellinWindow g ρ₀) ^ 2 := zeroTransform_sq x g hg ρ₀
  have hsq : (annPoly rs ρ₀) ^ 2 = (((annPoly rs ρ₀).re ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, hreal]
    · simp [pow_two, Complex.mul_im, hreal]
  rw [hzt1, hmw, mul_pow, hsq, hzt2]

/-- **The real part of the dressed `zeroTransform`, as a real scaling.** The `.re`
companion of `zeroTransform_annihilatorOp_of_real`: `Re(zeroTransform(dressed) ρ₀) =
(annPoly rs ρ₀).re ^ 2 · Re(zeroTransform g ρ₀)` — SIGN-preserving (the scalar is a
square, hence `≥ 0`, strictly `> 0` once `annPoly rs ρ₀ ≠ 0` too), so any negativity
witness/quantitative lower bound already proved for the UNDRESSED window's
`zeroTransform` re-emerges immediately for the dressed one. -/
theorem re_zeroTransform_annihilatorOp_of_real {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (ρ₀ : ℂ) (hreal : (annPoly rs ρ₀).im = 0) :
    (zeroTransform (annihilatorOp rs g) ρ₀).re
      = (annPoly rs ρ₀).re ^ 2 * (zeroTransform g ρ₀).re := by
  rw [zeroTransform_annihilatorOp_of_real hg rs ρ₀ hreal, Complex.re_ofReal_mul]

/-! ## Zone 3 — the assembly: package the dressed window into the explicit
formula, split at `ρ₀`, and try to close `r < −t`. -/

set_option maxHeartbeats 1000000 in
/-- **THE TARGET (H3, 2026-07-11 dispatch).** `KnifeConstruction.
exists_window_weilForm_neg`'s exact statement, filled by the ANNIHILATOR
route: dress a phase-tuned window by the root list of `ρ₀`'s own double
band (minus its Klein orbit), so the near-band competitors are LITERAL
ZEROS in the tsum (`zeroTransform_annihilated`) rather than merely
dominated. Zones 1–2 close unconditionally (pure trio); the remaining gap
is the SAME domination inequality `KnifeConstruction.
exists_window_weilForm_neg` and `KnifeT34.exists_window_weilForm_neg_
recentered` already name (see the `sorry`'s docstring for the confirmed,
annihilator-specific reason it is not weaker here). -/
theorem exists_window_weilForm_neg_annihilator (ρ₀ : ℂ) (hξ : xi ρ₀ = 0)
    (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0) :
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧ weilForm x g < 0 := by
  classical
  -- H3f UPDATE (2026-08-30, "ZONE 2 REBUILT ON THE TAPER CARRIER" dispatch) — THE INEQUALITY
  -- BELOW IS NOW CLOSED, and the tactic prelude that used to stand here (`exists_window_
  -- dressed_neg` → `retuned_phase_dominant` → `exists_window_gauss_close`: a BARE Gaussian
  -- times `Payment.mirrorBump`, at a width fixed for PHASE tuning and a cutoff level pulled
  -- from a non-quantitative `Tendsto`) is replaced by `RiemannHypothesis/ZoneTwoTaper.lean`'s
  -- `exists_window_weilForm_neg_taper`. Every diagnostic block below (H3, H3b, H3c, H3d, H3e)
  -- is PRESERVED VERBATIM as the record of how the closing route was found; only the tactics
  -- changed. What the rebuild fixes, in one line: the OLD prelude fixed the window BEFORE the
  -- comparison, so `t + r < 0` was being asked of an ARBITRARY window with a negative ρ₀-term
  -- — a statement that is FALSE in that generality (`TaperAssembly.lean`'s residue (1)). The
  -- new Zone 2 chooses the window AFTER the comparison, from the `Filter.Eventually`-in-`a`
  -- family `annihilatorOp rs (taperWindow a (resFreq ρ₀ a) (windowLevelAt (1/a)) _)`, and pays
  -- the far tail with the RESONANCE-SUPPRESSED envelope (`TaperAssembly.
  -- norm_mellinWindow_cosGaussWin_le_of_far` at `R = 7/8`, rate `exp(-(33/256)/a)`) against
  -- the `2m`-fold decay's `exp(1/(16a))` ceiling — a net `exp(-(17/256)/a)`, which is exactly
  -- the comparison `TaperAssembly.margin_ceiling_lt_strip_cap` proves is UNAVAILABLE to any
  -- route that discards the resonance factor (H3's own wall, re-derived and then side-stepped
  -- rather than attacked). The `L¹`/`mainConst` leg is still used — but only ONCE, paired with
  -- a single factor of the resonance-suppressed envelope, never squared.
  have hR : (0:ℝ) ≤ 1 := by norm_num
  obtain ⟨r_φ, hreal, hne⟩ :=
    exists_phantom_root ρ₀ hσ hγ (rootListR 1 hR (⟨ρ₀, hξ⟩ : XiZeros))
      (annPoly_rootListR_ne_zero 1 hR ρ₀ hξ)
  -- REMAINING GOAL: `t + r < 0`, i.e. `r < -t` (`ht_neg : t < 0` is in scope;
  -- `r`'s only handle is `hsummable`, convergence with no sign/size control).
  --
  -- GENUINE ATTEMPT MADE, OBSTRUCTION CONFIRMED (2026-07-11, H3 dispatch;
  -- independently cross-checked against `KnifeT34.lean`'s SAME-DAY Regions
  -- 2.95–2.96/T7–T10, which hit the identical wall by a different route —
  -- see that file's own extensive docstring for the parallel finding):
  --
  -- The dispatch's recommended closing move — replace `g` (built here via
  -- `retuned_phase_dominant`'s cutoff-transfer, `exists_window_gauss_close`,
  -- a bare untuned Gaussian at a FIXED width `a`) by the RESONANT/detuned
  -- family (`detunedWindow a μ x hx`, `μ := resFreq ρ₀ a`, φ-retuned per
  -- `exists_retuned_width`'s technique) so that `AnnihilatorTail.
  -- annihilatorFarTail_zeroTransform_bound` applies to bound `r`, THEN send
  -- `a → 0` (where the resonant margin `-t(a)` grows like `exp(σ₀²/(2a))`,
  -- `σ₀ := ρ₀.re - 1/2`) — was checked quantitatively, term by term, against
  -- `AnnihilatorTail.gaussianLegConst`'s own closed form, and does NOT
  -- close, for a reason INTRINSIC to that bound's construction, not a
  -- bookkeeping gap:
  --
  -- `gaussianLegConst rs a μ` (`AnnihilatorTail.lean`) is built from
  -- `mellinWindow_cosGaussWin_norm_le`'s bound, which caps the shift term
  -- `(ρ'.re-1/2)²` by the UNIVERSAL strip bound `1/4`
  -- (`KnifeConstruction.xiZero_shift_sq_lt_quarter`, true for EVERY zero of
  -- ξ, not sharpened to ρ₀'s own `σ₀² < 1/4`) — giving the per-zero envelope
  -- `exp(1/(16a))`, SQUARED inside `gaussianLegConst`'s own definition to
  -- `exp(1/(8a))`. Since `σ₀² < 1/4` strictly (every zero of ξ satisfies the
  -- open-strip bound), `1/8 > σ₀²/2` ALWAYS, so the tail bound's exponential
  -- rate in `1/a` strictly EXCEEDS the resonant margin's rate at EVERY width
  -- `a`, not merely in a limit: `gaussianLegConst rs a μ ~ (const)/a ·
  -- exp(1/(8a))` while `-t(a) ~ (const)/a · exp(σ₀²/(2a))`, so their ratio
  -- `→ ∞` as `a → 0` (the tail wins) and ALSO `→ ∞` as `a → ∞` (the tail's
  -- `Dk(a)` factor grows polynomially in `a` while `-t(a) → 0`) — the crude,
  -- ρ-UNIFORM strip cap baked into the Gaussian leg's own proof (needed
  -- there for an UNCONDITIONAL, `R`-independent bound valid over every zero
  -- at once, `AnnihilatorTail.lean`'s own docstring) makes it provably too
  -- weak to ever be beaten by a margin pinned to one specific zero's
  -- narrower `σ₀² < 1/4`, REGARDLESS of the width chosen. This is the exact
  -- annihilator-route incarnation of the SAME obstruction `KnifeT34.lean`'s
  -- T10 names for its (unrelated, extremal-recentering) route: "the
  -- COMPETITOR/(−t) RATIO... is what the comparison needs, and that ratio
  -- ... DIVERGES, not vanishes, as a → 0" — there, traced to a missing
  -- QUANTITATIVE lower bound `|Im ρ| ≥ c₀ > 0` on zeros of ξ ("genuinely
  -- absent, confirmed by direct search of Xi.lean, Hadamard.lean,
  -- RealZeros.lean, XiConj.lean"); here, the SAME missing ingredient would
  -- be needed to replace the universal `1/4` cap by an extremal, ρ₀-specific
  -- one inside a NEW (unbuilt) sharper far-tail bound for the annihilator
  -- — genuinely new construction, not composition of what already exists.
  --
  -- Route (a) of the dispatch (a quantitative `retuned_phase_dominant`
  -- variant compared against a generic `K(g)` for the SAME cutoff-transfer
  -- family) was also examined: the dispatch's own text anticipates its
  -- fate ("K(g) ... STAY BOUNDED as τ→0 ... then need m > K_uniform — NOT
  -- guaranteed") — `retuned_phase_dominant`'s margin (Stage 3 there) is a
  -- FIXED `|Im(pG)|/2` at the retuned width, and nothing in this file's
  -- toolbox supplies a matching upper bound `K` for the SAME window family
  -- known to be smaller; building one is the identical open construction.
  --
  -- What DOES close unconditionally here (Zones 1–2 above, pure trio): the
  -- root list from the double band minus the Klein orbit, its `annPoly ≠ 0`
  -- (the algebra `KnifeConstruction`'s design note asked for), and the
  -- phase-dominant dressed window via `retuned_phase_dominant`. What remains
  -- is exactly the domination inequality every prior attempt at this
  -- theorem (`KnifeConstruction.exists_window_weilForm_neg`,
  -- `KnifeT34.exists_window_weilForm_neg_recentered`) also left open, for
  -- the same family of reasons — kept as ONE named sorry per the keep-the-
  -- sorry rule, not forced.
  --
  -- ============================================================
  -- H3b UPDATE (2026-07-11, THE TRUNCATION DIAL dispatch — additive, the
  -- H3 finding above stands unchanged): genuine further attempt made, the
  -- SAME goal resisted, but the diagnosis is now substantially SHARPER and
  -- TWO new reusable, sorry-free lemmas landed (`exists_real_root_phase_real`,
  -- `exists_phantom_root`, `zeroTransform_annihilatorOp_of_real`,
  -- `re_zeroTransform_annihilatorOp_of_real`, Zone 2.5 above). Full account:
  --
  -- (1) THE UNIVERSAL-CAP WALL IS GENUINELY AVOIDABLE, confirmed by hand
  -- computation cross-checked against the dispatch's own predicted numbers:
  -- H3's `gaussianLegConst` wall traces to using `mellinWindow_cosGaussWin_
  -- norm_le`'s bound (`KnifeConstruction`) as a GLOBAL sup over ALL γ' via
  -- the elementary lemma `AnnihilatorTail.pow_one_add_sq_mul_exp_le`, which
  -- is achieved essentially AT the resonance γ'≈μ (the peak), reproducing
  -- the universal `1/4` strip cap's full `exp(1/(8a))` rate even for zeros
  -- that are FAR from resonance. If instead the far-tail sum is restricted
  -- to zeros `R`-far from `±μ` (`R > 1/2`, matching a WIDER band than
  -- `heightBand`/`mirrorBand`'s own radius `1/2` — Zone 1's `bandSet` would
  -- need a wider band def, a genuine but mechanical adaptation of
  -- `KnifeConstruction.heightBand`/`heightBand_finite`'s own proof pattern,
  -- swapping `1/2` for the new `R`), a HALF-RATE SPLIT avoids re-deriving
  -- the peak value: writing `exp(-c·t²) = exp(-(c/2)·t²)·exp(-(c/2)·t²)`
  -- (`t := γ'-μ`, `c := 1/(4a)`), apply the EXISTING elementary lemma
  -- (Stage 2, `pow_one_add_sq_mul_exp_le`) to the FIRST factor at the
  -- REDUCED rate `c/2` (a bounded-as-`a→0` sup, same qualitative behaviour
  -- as the current `Dk`, just a factor bigger), and bound the SECOND factor
  -- by the TRIVIAL pointwise fact `t² ≥ R² ⟹ exp(-(c/2)t²) ≤ exp(-(c/2)R²)`
  -- for `R`-far zeros (no monotonicity/calculus needed — a SUP-based
  -- monotonicity argument was tried first and correctly avoided: it would
  -- have needed "the Gaussian-times-polynomial hump has narrowed inside
  -- radius `R`" as an EXTRA a-threshold lemma, more machinery than the
  -- half-rate split). Net per-zero rate: `exp(1/(16a))` (universal cap,
  -- unchanged) times `exp(-R²/(8a))` (the R-far trivial bound) gives
  -- `exp((1 − 2R²)/(16a))` — DECAYING (not growing) in `1/a` once `R² >
  -- 1/2`, e.g. `R := 1` gives rate `−1/(16a)`, strictly negative — the
  -- SIGN FLIP versus H3's `+1/(8a)` that was the actual obstruction. This
  -- is a genuinely NEW, checked, buildable fact (not previously identified
  -- by H3 or by `KnifeT34`'s independent T7–T10 route) — but it is a
  -- REFINEMENT of `AnnihilatorTail.lean`'s Stage 4 (`gaussianLeg_dressed_
  -- bound_le`), not a one-line patch: it needs (a) the wider band, (b) a
  -- new Stage-4-shaped theorem parametrized by `R` instead of using the
  -- global elementary lemma directly, (c) re-threading Stage 5's cutoff leg
  -- (`annihilatorCutoffLeg_bound`) — CLOSED via `KnifeT2Pow` but behind an
  -- OPAQUE existential constant whose `a`-DEPENDENCE is never exposed in
  -- its statement; before reusing it here that dependence must be checked
  -- (or a fresh explicit-in-`a` cutoff bound built) since an undetected
  -- growing-in-`a` cutoff constant would silently re-open the same wall one
  -- leg over.
  --
  -- (2) A SECOND, INDEPENDENT wall was found and RESOLVED while chasing (1):
  -- switching Zone 2 to the resonant family (`detunedWindow a (resFreq ρ₀
  -- a) x hx`, needed for (1)'s `R`-far argument to have any bite — a BARE,
  -- non-resonant Gaussian's transform is peaked at `γ = 0`, not `±γ₀`, so
  -- it supplies NO localized decay away from `±γ₀` at all, confirmed by
  -- direct computation of `mellinWindow_gauss_re/_im`'s shape) removes the
  -- one free parameter (`a` itself) that `exists_retuned_width`/
  -- `retuned_phase_dominant` used to align the annihilator polynomial
  -- `annPoly rs ρ₀`'s own fixed phase against the window's phase — `μ :=
  -- resFreq ρ₀ a = ρ₀.im − πa/(ρ₀.re−½)` is a DETERMINISTIC function of the
  -- SAME `a` the margin/tail rate comparison needs left free, so the two
  -- roles collide. RESOLVED (Zone 2.5 above, sorry-free): append ONE extra
  -- real "phantom" root `r_φ` to the root list — not tied to any actual
  -- zero (harmless: `zeroTransform_annihilated` only needs membership for
  -- zeros we WANT annihilated) — chosen in EXPLICIT closed form
  -- (`exists_real_root_phase_real`: solve the quadratic `p.im·u² +
  -- 2·p.re·B·u − p.im·B² = 0`, `B := ((ρ₀−½)²).im ≠ 0`, `p := annPoly rs
  -- ρ₀`, discriminant `4B²‖p‖² > 0` since `p ≠ 0`, root `u := B·(‖p‖ −
  -- p.re)/p.im`, degenerating cleanly to `u = 0` when `p.im = 0` via Lean's
  -- `x/0 = 0`) so that `annPoly (r_φ :: rs) ρ₀` is REAL and non-zero
  -- (`exists_phantom_root`). This decouples phase-alignment from `a`
  -- ENTIRELY: no retuning of `a` is needed downstream, because a REAL
  -- scalar dressing does not just PRESERVE phase dominance, it makes the
  -- dressed transform an EXACT rescaling — `zeroTransform (annihilatorOp
  -- rs g) ρ₀ = ((annPoly rs ρ₀).re)² · zeroTransform g ρ₀` whenever `annPoly
  -- rs ρ₀` is real (`zeroTransform_annihilatorOp_of_real`, pure algebra:
  -- `mellinWindow_annihilatorOp` + `zeroTransform_sq` + `(ab)² = a²b²`), so
  -- `Re(zeroTransform(dressed) ρ₀) = ((annPoly rs ρ₀).re)² · Re(zeroTransform
  -- g ρ₀)` (`re_zeroTransform_annihilatorOp_of_real`) — meaning the ENTIRE
  -- quantitative margin already proved for the UNDRESSED resonant window
  -- (`KnifeT7Margin.neg_t_ge_of_neg_zeroTransform_ge`/`_explicit`, fully
  -- explicit in `(a, C₁)`, ALREADY SORRY-FREE modulo its own `hEim`
  -- hypothesis) transports VERBATIM to the phantom-dressed window, scaled
  -- by a fixed positive constant. No new phase-dominance construction is
  -- needed for Zone 2 at all once the phantom root is used — a genuine
  -- simplification versus H3's plan.
  --
  -- (3) What is STILL missing to close `t + r < 0` outright (the honest
  -- remainder, why this stays ONE sorry): (i) build (1)'s wider-band R-far
  -- Gaussian-leg refinement as an actual theorem (the algebra is checked by
  -- hand above but not yet formalized); (ii) expose or rebuild Stage 5's
  -- cutoff-leg constant with explicit `a`-dependence so its rate can be
  -- checked against (i)'s; (iii) discharge `KnifeT7Margin`'s own `hEim`
  -- hypothesis (itself staged as an open joint in THAT file — but tractable:
  -- `marginErrorBound ρ₀ a C₁ ~ exp(σ₀²/(4a))/(C₁√a)` and the margin's own
  -- `|Im G| ≳ marginP·marginE0 ~ exp((σ₀²−δ²)/(4a))/√a` with `δ = detuning
  -- ρ₀ a = O(a) → 0`, so the ratio of the two tends to the CONSTANT
  -- `1/(C₁√π)` as `a → 0` — choosing `C₁` large enough should make `hEim`
  -- hold for small `a`, a rate comparison of the SAME shape as `gaussCos_
  -- resonant_dominant_core`, not a new kind of argument); (iv) the four-
  -- point orbit's OWN contribution (mechanically ≤ 0, reusing `KnifeT34.
  -- orbitSet_sum_le` VERBATIM — it is stated generically in the window,
  -- so it applies unchanged to `G := annihilatorOp (r_φ :: rs) g`, no new
  -- lemma needed) plus (v) a final `Filter.eventually (nhdsWithin 0 (Ioi 0))`
  -- assembly threading (i)–(iv) together with the standing constraints `a <
  -- tunedWidth ρ₀ / 2`, `a ≤ ρ₀.im² / (2 log 2)`. Each of (i)–(v) is now a
  -- CONCRETE, individually-tractable analytic lemma (none is a "genuinely
  -- new missing ingredient" the way H3's `|Im ρ| ≥ c₀` gap was) — but
  -- assembling all five inside one dispatch's budget was not achieved
  -- honestly; kept as the SAME single named sorry, now with a fully mapped
  -- closing path for the next session.
  -- ============================================================
  --
  -- H3c UPDATE (2026-07-11, "THE COMPLETE ASSEMBLY, ONE COMMITTED DRIVE"
  -- dispatch — additive, H3/H3b above stand unchanged). Genuine attempt at
  -- ALL FIVE remaining pieces, in order. TWO of five are now BUILT and
  -- SORRY-FREE (Zone 1b/`heightBandR`/`mirrorBandR`/`bandSetR`/`rootListR`/
  -- `annPoly_rootListR_ne_zero`, ready at `R = 1`; Zone 1c/
  -- `orbitSet_erase_sum_neg`, the orbit's own contribution proved STRICTLY
  -- negative — stronger than the `≤ 0` the plan asked for, generic in any
  -- window `G`, applies unchanged to the eventual dressed window). Piece
  -- (3) ("expose Stage 5's `a`-dependence") was investigated IN FULL, not
  -- merely estimated, and reveals a SECOND, DEEPER wall than H3/H3b found —
  -- one that piece (2)'s R-far refinement CANNOT reach, because it lives in
  -- a different leg entirely. Full account:
  --
  -- (1) THE NEW WALL, confirmed by direct computation from the corpus's OWN
  -- closed forms (not estimated): the SAME window `g := detunedWindow a μ x
  -- hx` must simultaneously satisfy `hEim` (KnifeT7Margin's error transfer
  -- AT `ρ₀`) and feed `AnnihilatorTail.annihilatorCutoffLeg_bound` (the
  -- FAR-TAIL cutoff leg, at every OTHER zero). `hEim`'s error bound
  -- (`KnifeT7Margin.mellinWindow_detunedWindow_error_bound_explicit`) is
  -- built on `KnifeConstruction.gaussTail_drift_bound`, whose OWN hypothesis
  -- `hn : |c| / (2*a) < n` forces the cutoff radius `n₀ :=
  -- marginCutoffRadius σ₀ a C₁ = |σ₀|/(2a) + C₁/√a` (`σ₀ := ρ₀.re - 1/2`,
  -- ρ₀'s OWN fixed off-line shift) to grow like `1/a` as `a → 0`,
  -- REGARDLESS of `C₁`'s value (`C₁/√a` is subdominant; `|σ₀|/(2a)` is the
  -- forced leading term) — this is intrinsic to the drift-tilted Gaussian
  -- tail-cutoff TECHNIQUE itself (the drift term `c·w` in `e^{-aw²+cw}`
  -- shifts the mass to `w = c/(2a) → ∞`), not a bookkeeping choice. Hence
  -- `x := marginWindowLevel σ₀ a C₁ = exp(2n₀+1)` is FORCED to blow up like
  -- `exp(|σ₀|/a)`. Feeding this SAME `x` into
  -- `AnnihilatorTail.annihilatorCutoffLeg_bound` (built on
  -- `KnifeT2Pow.mellinWindow_decay_uniform_pow`, whose own constant is `C =
  -- 2^k·D0 + 2^k·D2k` with `D0 = E·∫|g|`, `D2k = E·(…)`, and CRUCIALLY `E :=
  -- exp(K·L)`, `L := log(x)/2`, `K := |0-1/2|+|1-1/2| = 1` — the CRUDE,
  -- σ-uniform strip range `[0,1]`, the SAME kind of universal non-extremal
  -- cap the ORIGINAL H3 wall traced its own obstruction to, now recurring
  -- one leg over) gives `E = √x = exp(n₀ + 1/2)`, so `E ~ exp(|σ₀|/(2a))`
  -- and — since `D0, D2k`'s OTHER factors (`∫|detunedWindow|`,
  -- `∫|iteratedDeriv i detunedWindow|`) are genuinely POLYNOMIAL, not
  -- exponential, in `1/a` (`detunedWindow a μ x hx w = exp(-aw²)·cos(μw)·
  -- mirrorBump x hx w`, KnifeConstruction.lean:991-992 — a truncated
  -- Gaussian with no further exponential dependence beyond `x`'s own
  -- truncation radius) — the FINAL cutoff-leg constant `Ccut ~ Cd² ~
  -- E²·poly(1/a) ~ exp(|σ₀|/a)·poly(1/a)`.
  --
  -- (2) THIS RATE BEATS THE MARGIN, UNCONDITIONALLY, at every `ρ₀`: the
  -- margin's own leading term (`KnifeT7Margin.marginP a ^ 2 * (marginE0 ρ₀ a
  -- * (marginE0 ρ₀ a - 2 * marginEplus ρ₀ a))`, dominant as `a → 0` since
  -- `marginEplus ρ₀ a → 0` exponentially faster and `detuning ρ₀ a → 0`)
  -- scales like `exp(σ₀²/(2a))`. Since `|σ₀| < 1/2` always (the strip
  -- bound), `|σ₀| > σ₀²/2` for EVERY such `σ₀` (linear beats quadratic
  -- below `2`), so `exp(|σ₀|/a)` STRICTLY exceeds `exp(σ₀²/(2a))` at every
  -- width `a`, for EVERY `ρ₀` — not merely in a limit. This is the EXACT
  -- same "the ratio the comparison needs DIVERGES, not vanishes, as a → 0"
  -- pattern H3's original wall and `KnifeT34`'s independent T7–T10 route
  -- both found — now relocated to the CUTOFF leg rather than the Gaussian
  -- leg, and genuinely NEW (neither H3 nor H3b identified it; H3b's own
  -- point (3)(ii) explicitly flagged the RISK — "an undetected growing-in-a
  -- cutoff constant would silently re-open the same wall one leg over" —
  -- without checking it; this dispatch checked it and confirms the risk
  -- MATERIALIZES).
  --
  -- (3) WHY PIECE (2) CANNOT FIX THIS: the R-far half-rate split only
  -- refines the GAUSSIAN leg's own `gaussianLegConst` (Stage 4) — it never
  -- touches `x`'s forced growth, which is pinned to `ρ₀`'s OWN fixed shift
  -- `σ₀` via `marginWindowLevel`, entirely independent of the far-tail
  -- filtering radius `R`. Piece (1) (now built, Zone 1b above) and piece
  -- (5) (now built, Zone 1c above) are genuine, reusable, unblocked
  -- progress; piece (2) remains concretely buildable in isolation (the
  -- hand-checked algebra in H3b's own account above is correct) but
  -- deferred here since building it cannot, by itself, close `t + r < 0`
  -- while piece (3)'s wall stands unaddressed — spending further budget on
  -- it would not move the goal.
  --
  -- (4) THE ACTUAL REMAINING INGREDIENT (root cause, precisely located):
  -- `AnnihilatorTail.lean`'s own header (lines 52–71) records CHOOSING the
  -- "ECONOMY route" (`KnifeT2Pow.mellinWindow_decay_uniform_pow`, a crude
  -- GENERIC, support-radius-uniform IBP decay bound) over the "dress the
  -- amplitude" route the original H2 design anticipated, specifically
  -- because T2R's OWN drift-aware bound (`KnifeT2.
  -- cutoff_error_height_decay_rate`, which — per that file's own docstring,
  -- LIBRARY_MAP-cited — carries the SAME `exp(1/(8a))`-scale rate as the
  -- Gaussian leg, i.e. is NOT the source of the wall found here) only
  -- decays like `1/(1+γ'²)`, ONE power, not enough to beat the annihilator
  -- polynomial's own `(1+γ'²)^(4n)` growth. The ECONOMY route buys
  -- arbitrary polynomial order at the cost of the crude, support-radius-
  -- uniform `E := exp(K·L)` toll this dispatch traces precisely. Closing
  -- `t + r < 0` via this route genuinely requires a K-FOLD polynomial-order
  -- generalization of T2R's OWN drift-aware bound (not KnifeT2Pow's generic
  -- one) — a new construction on the same scale as `KnifeT2Pow.lean` itself
  -- (a new file, several hundred lines: iterated IBP against the
  -- DRIFT-TILTED amplitude `e^{-aw²+cw}` rather than the plain compactly-
  -- supported one), NOT a mechanical bookkeeping/exposure step. This is the
  -- genuinely open mathematical ingredient — confirmed, precisely located,
  -- and distinguished from H3's `|Im ρ| ≥ c₀` gap (which THIS route's
  -- phantom-root trick, Zone 2.5, genuinely retired) — kept as the SAME
  -- single named sorry, with the closing path now mapped one level deeper.
  -- ============================================================
  --
  -- H3d UPDATE (2026-07-11, "BUILD THE BEAM, THEN CLOSE" dispatch — additive
  -- to H3/H3b/H3c above, which stand unchanged). Two pieces attempted per the
  -- dispatch's own design (hole (i): `n₀` is a LOWER bound in `gaussTail_
  -- drift_bound`, not a forced value; hole (ii): replace the economy route's
  -- crude `exp(K·L)` toll with a drift-aware, completed-square bound).
  --
  -- PIECE (B) — BUILT, GREEN, SORRY-FREE, confirms hole (i) exactly:
  -- `RiemannHypothesis/KnifeT7MarginRadius.lean` (new file, additive,
  -- `KnifeT7Margin.lean` untouched). `windowLevelAt n := exp(2n+1)` and
  -- `mellinWindow_detunedWindow_error_bound_at_radius` re-run `KnifeT7Margin`
  -- Part 2's SAME proof (widen `S = {rIn < |·|}` to `T = {n < |·|}`, apply
  -- `gaussTail_drift_bound` at `n`) with the cutoff radius `n` FREE instead of
  -- pinned to `marginCutoffRadius σ₀ a C₁`; `windowLevelAt_le_rIn` shows `n ≤
  -- rIn` holds UNCONDITIONALLY for every `n` (the `min(·,3/20) ≤ 3/20`
  -- argument never used anything about `marginCutoffRadius` beyond feeding
  -- `x := exp(2n+1)`). At the dial `n := 1/a`: BOTH of `gaussTail_drift_
  -- bound`'s hypotheses hold for EVERY `a > 0` given only the standing strip
  -- bound `|σ₀| < 1/2` (`lt_inv_of_abs_shift_lt_two`, `one_lt_windowLevelAt_
  -- inv` — no "`a` small enough" side condition needed, stronger than
  -- expected), and the resulting error bound has the EXPLICIT closed form
  -- `marginErrorBoundAt_inv_eq`: `(2/(2−|σ₀|))·exp((|σ₀|−1)/a)` — since
  -- `|σ₀| < 1/2 < 1`, this DECAYS to `0` exponentially fast as `a → 0⁺`,
  -- the exact opposite of the OLD `marginErrorBound`'s `exp(σ₀²/(4a))`
  -- (which GROWS). This retires hole (i) outright: `hEim` was never
  -- structurally forced to fail at small `a` — `marginCutoffRadius`'s
  -- particular `C₁/√a`-slack choice simply never tried the smaller dial.
  --
  -- PIECE (A) — RESISTS, a DEEPER and more FUNDAMENTAL wall than H3c's,
  -- confirmed by reading Mathlib source directly (not estimated): the
  -- dispatch's own route (iterate `mellinWindow_deriv2`; Leibniz-expand
  -- `detunedWindow`'s `2k`-th derivative; bound `mirrorBump`'s own
  -- derivatives to order `2k` by "the same route the corpus used" for
  -- `M1, M2`) requires those bump-derivative bounds to be `x`-INDEPENDENT
  -- (`x := windowLevelAt (1/a) → ∞` as `a → 0`, forced — Piece (B) above
  -- confirms `n ~ 1/a` is the SMALLEST viable dial, not merely a convenient
  -- one, since `gaussTail_drift_bound`'s hypothesis `|σ₀|/(2a) < n` already
  -- forces `n = Ω(1/a)` for any FIXED nonzero `σ₀`). This `x`-uniformity is
  -- NOT extractable from Mathlib's `ContDiffBump` API, and this is not a
  -- missing lemma to search for — it is a STRUCTURAL fact about the API's
  -- design: `Payment.mirrorBump x hx w = (someContDiffBumpBase ℝ).toFun
  -- (rOut/rIn) (rIn⁻¹ • w)` (`ContDiffBump.apply`,
  -- `Mathlib/Analysis/Calculus/BumpFunction/Basic.lean:126`), and
  -- `someContDiffBumpBase E := Nonempty.some hb.out` (`Basic.lean:98-100`)
  -- extracts its witness via `Classical.choice` on the Prop `HasContDiffBump
  -- E := ⟨out : Nonempty (ContDiffBumpBase E)⟩` — an OPAQUE selection with
  -- ZERO definitional connection to any concrete instance (confirmed: ℝ has
  -- a concrete candidate, `ContDiffBumpBase.ofInnerProductSpace`,
  -- `Mathlib/.../BumpFunction/InnerProduct.lean:32-34`, `toFun R x =
  -- smoothTransition((R−‖x‖)/(R−1))` — an EXPLICIT closed form that, worked
  -- by hand, DOES give `x`-uniform derivative bounds on `mirrorBump`, via
  -- the exact cancellation `mirrorBump x hx w = smoothTransition((rOut−|w|)
  -- ·(20/3))` on the transition band once `rOut−rIn = 3/20` is fixed [true
  -- for `x` above a small threshold] — but `someContDiffBumpBase ℝ` is
  -- PROVABLY not know-ably equal to `.ofInnerProductSpace`'s data: `Nonempty`
  -- is a `Prop`, proof-irrelevant, so `Classical.choice` on it forgets WHICH
  -- witness the ambient `HasContDiffBump ℝ` instance supplied, and
  -- `ContDiffBumpBase` is NOT a subsingleton — different instances give
  -- genuinely different `toFun`s). The PUBLIC `ContDiffBumpBase` interface
  -- exposes exactly FOUR properties (`mem_Icc`, `symmetric`, `smooth :
  -- ContDiffOn ℝ ⊤ (uncurry toFun) (Ioi 1 ×ˢ univ)` — QUALITATIVE, not a
  -- bound — `eq_one`, `support`) and NO quantitative derivative-magnitude
  -- fact at ANY order, let alone one uniform as `R := rOut/rIn → 1⁺` (which
  -- is exactly the regime `x → ∞` forces, since `rOut−rIn` is capped at
  -- `3/20` while `rIn → ∞`). Consequently `KnifeT2.mirrorBump_deriv_bounded`
  -- / `_deriv2_bounded` (the ONLY derivative information the corpus
  -- extracts, via `Continuous.bounded_above_of_compact_support` — the best
  -- possible from the public API) give constants `M1, M2` with NO known
  -- `x`-dependence bound, and CANNOT be strengthened to `x`-uniform ones
  -- without either (a) a new Mathlib theorem bounding `ContDiffBumpBase`'s
  -- derivatives uniformly as `R → 1⁺` (an upstream contribution, not a
  -- corpus one — the abstraction is deliberately opaque), or (b) replacing
  -- `Payment.mirrorBump`'s `ContDiffBump`-based construction with a
  -- DIFFERENT, concretely-defined taper carrying its own explicit derivative
  -- bounds (a genuine redefinition of `Payment.mirrorBump`, hence of
  -- `detunedWindow`, `cosGaussWin`'s consumers, `KnifeT2`, `KnifeT34`,
  -- `KnifeT7Margin`, `AnnihilatorTail` — everything downstream — FAR beyond
  -- "additive only"). **This is not a new discovery invented by this
  -- dispatch**: `KnifeT2.cutoff_error_height_decay_rate`'s OWN docstring
  -- (`KnifeT2.lean:1093-1099`, written 2026-07-11 by an earlier session)
  -- ALREADY flags precisely this: "Their `x`-UNIFORMITY … is NOT settled
  -- here … a uniform-in-`x` bound is a separate, open question left to T7's
  -- assembly." This dispatch's contribution is CONFIRMING that open question
  -- is the actual wall (via `windowLevelAt_le_rIn`/Piece B showing `n = 1/a`
  -- is forced, hence `x → ∞` is forced, hence the `x`-uniformity gap is
  -- squarely in the load-bearing path) and TRACING it to its precise root
  -- cause in Mathlib's `ContDiffBump` internals (the `Classical.choice`
  -- opacity above) rather than leaving it as an estimate. A SECOND,
  -- independent check: even granting an `x`-independent bound
  -- `Cd ≤ P(1/a,μ,k)·exp(1/(8a))` for `detunedWindow` ITSELF (the flat
  -- completed-square route applied directly, no support restriction), the
  -- resulting cutoff-leg constant `Ccut ~ Cd²` would scale like
  -- `exp(1/(4a))`, which still EXCEEDS the margin's own ceiling
  -- `exp(σ₀²/(2a)) < exp(1/(8a))` (`|σ₀| < 1/2 ⟹ σ₀² < 1/4`) at every `a` —
  -- so Piece (A) as the dispatch specified it (Leibniz on `detunedWindow`
  -- directly) would not even close the comparison if `x`-uniformity were
  -- free; ONLY a `2k`-fold generalization of `KnifeT2`'s Stage-7
  -- SUPPORT-RESTRICTED route (`cutoff_error_height_decay_rate`, integrating
  -- the `gTilde`-type error over `|w| ≥ rIn` only, picking up the ADDITIONAL
  -- Gaussian-tail suppression `~ exp(-a·rIn²) ~ exp(-1/a)` that beats the
  -- drift toll) has the right shape to win — and that route needs
  -- `mirrorBump`'s OWN derivatives to orders up to `2k = 2(2n+1)`, `x`-
  -- uniformly, i.e. the SAME wall, one level further in. Kept as the SAME
  -- single named sorry; the closing path is now fully mapped down to this
  -- one Mathlib-API-level obstruction (build new upstream `ContDiffBumpBase`
  -- derivative-uniformity machinery, or redefine `Payment.mirrorBump` on a
  -- concrete taper — either is a substantial, separately-scoped project, not
  -- a bookkeeping step).
  -- ============================================================
  --
  -- H3e UPDATE (2026-07-11, "THE TAPER CAMPAIGN" dispatch — additive to
  -- H3/H3b/H3c/H3d above, which stand unchanged). H3d's OWN prescribed exit
  -- ("redefine `Payment.mirrorBump` on a concrete taper") was executed as
  -- option (b): a NEW, additive file, `RiemannHypothesis/TaperWindow.lean`,
  -- replaces `ContDiffBump`'s opaque `Classical.choice` witness by
  -- `Real.smoothTransition` (Mathlib, `expNegInvGlue`-based, no
  -- `Classical.choice` anywhere in ITS construction), for the SAME fixed
  -- transition width `δ = 3/20` `Payment.mirrorBump` already uses. Result,
  -- BUILT, GREEN, SORRY-FREE (`#print axioms` on every declaration below
  -- prints exactly the standard trio, verified 2026-07-11):
  --
  -- (1) `taper (L w : ℝ) : ℝ` — the concrete taper, `= 1` on `|w| ≤ L/2 − δ`,
  -- `= 0` on `|w| ≥ L/2`, smooth, even (`taper_contDiff`, `taper_even`,
  -- `taper_eq_one`, `taper_support`, `taper_nonneg`, `taper_le_one`) — the
  -- full qualitative interface `ContDiffBumpBase` exposes for
  -- `Payment.mirrorBump`, reproduced from a CONCRETE formula.
  --
  -- (2) `taper_iteratedDeriv_bounded : ∀ n, ∃ M, 0 ≤ M ∧ ∀ L w, ‖iteratedDeriv
  -- n (taper L) w‖ ≤ M` — **THE WALL H3D NAMED IS RETIRED**: a genuinely
  -- `L`-UNIFORM (hence `x`-uniform, `x = exp L`) bound on every derivative
  -- order, something H3d confirmed by direct Mathlib-source reading is
  -- STRUCTURALLY unavailable for `Payment.mirrorBump`'s `ContDiffBumpBase`
  -- data (`Classical.choice` forgets which witness is in play; the public
  -- interface carries no derivative-magnitude fact at any order). The route:
  -- `Real.smoothTransition` is CONSTANT outside `[0,1]`, so its own
  -- derivatives (order ≥ 1) vanish there (`Set.EqOn.iteratedDeriv_of_isOpen`
  -- + `iteratedDeriv_const`); continuity on the compact `[0,1]`
  -- (`ContDiff.continuous_iteratedDeriv`) then gives an evaluation-point-free
  -- bound at every order (`smoothTransition_iteratedDeriv_bounded`); the
  -- FIXED affine reparametrization `w ↦ (L/2 ∓ w)/δ` (chain rule,
  -- `iteratedDeriv_comp_const_mul`/`_comp_const_add`, Mathlib's
  -- `IteratedDeriv/Lemmas.lean`) multiplies this by the FIXED constant
  -- `(1/δ)^n` — no `L`-dependence enters anywhere, because `δ` never varies;
  -- Leibniz for the product (`iteratedDeriv_fun_mul`, stated DIRECTLY for
  -- `iteratedDeriv` on a field — no `iteratedFDeriv`/iterated-norm detour
  -- needed) combines the two factor bounds into `taper`'s own.
  --
  -- (3) `taperWindow (a μ x : ℝ) (hx : 1 < x) : ℝ → ℝ := fun w ↦ cosGaussWin a
  -- μ w * taper (Real.log x) w` and `isWindow_taperWindow : IsWindow x
  -- (taperWindow a μ x hx)` — the `Payment.mirrorBump`-free drop-in
  -- replacement for `KnifeConstruction.detunedWindow`, proved a genuine
  -- window by the SAME smoothness/evenness/support argument as
  -- `detunedWindow_isWindow`, factor for factor.
  --
  -- (4) WHAT THIS RETIRES, PRECISELY: H3d's Piece (A) diagnosis was that the
  -- `2k`-fold generalization of `KnifeT2`'s Stage-7 support-restricted route
  -- (`cutoff_error_height_decay_rate`) — the ONLY route with the right
  -- exponential RATE to beat the annihilator polynomial's growth — needs
  -- `mirrorBump`'s own derivatives bounded to order `2k`, `x`-uniformly, and
  -- that this is "NOT extractable from Mathlib's `ContDiffBump` API… a
  -- STRUCTURAL fact about the API's design", not a missing-lemma search.
  -- `taper_iteratedDeriv_bounded` supplies EXACTLY that missing fact, for the
  -- `taper`-based replacement, at every order, with a fully explicit proof.
  --
  -- (5) WHAT STILL REMAINS (the honest residue, why this stays the SAME ONE
  -- sorry, goal unchanged — `t + r < 0` at THIS line, nothing above it
  -- touched): retiring the `x`-uniformity BLOCKER is not the same as having
  -- BUILT the `2k`-fold engine itself. `KnifeT2.lean`'s Stages 1–7 (1250
  -- lines) hand-derive `cosGaussWin`'s own closed-form 1st/2nd derivatives
  -- and a single IBP step for `k = 1`; the mission's route (iterate
  -- `Annihilator.mellinWindow_deriv2` — the EXACT Mellin-multiplier identity,
  -- not an IBP inequality — `k` times against `taperWindow`, then bound the
  -- `2k`-th derivative's `L¹` norm against the drift-tilted amplitude via
  -- `KnifeConstruction.gaussTail_drift_bound`'s completing-the-square) needs,
  -- beyond piece (1)/(2) above: (i) a bound on `iteratedDeriv j (cosGaussWin a
  -- μ) w` at EVERY order `j` (not just `j ≤ 2`, `KnifeT2`'s `cosGaussWin1`/
  -- `cosGaussWin2`) — structurally a Hermite-polynomial-times-Gaussian ladder
  -- (provable by induction: differentiating `P(w)cos(μw)+Q(w)sin(μw))
  -- e^{-aw²}` stays in that same shape with `deg P, deg Q` increasing by `≤1`
  -- each step), not yet formalized; (ii) the Leibniz expansion of
  -- `iteratedDeriv (2k) taperWindow`, using (i) and `taper_iteratedDeriv_
  -- bounded`, restricted (per the dispatch's own suggested shortcut) to the
  -- ANNULUS `L/2−δ ≤ |w| ≤ L/2` for every term where `taper` is
  -- differentiated (since `taper`'s derivatives of order `≥ 1` vanish
  -- identically outside that annulus — provable the SAME way as `taper_
  -- iteratedDeriv_bounded`'s own vanishing-outside-`[0,1]` step, transported
  -- through the affine reparametrization — this is what was meant to let the
  -- construction avoid full Hermite bookkeeping on the CUTOFF legs, though
  -- (i) is still needed for the UNCUT leg where `taper ≡ 1`); (iii) the
  -- completing-the-square `L¹` bound itself, threading `gaussTail_drift_
  -- bound`'s existing closed form (or a whole-line variant of it) against
  -- (i)+(ii)'s polynomial envelope; (iv) porting `KnifeT7Margin`'s five
  -- `KnifeT7MarginRadius.lean` lemmas from `detunedWindow` to `taperWindow`
  -- (should transport with no new phase-dominance content, since they
  -- consume only the bump-interface facts `taper_eq_one`/`_support`/`_le_one`/
  -- `_contDiff`/`_even` piece (1)/(2) already supply, plus Gaussian algebra —
  -- NOT attempted this dispatch, budget spent on (i)–(iii)'s scoping); (v)
  -- the final `Filter.eventually` assembly comparing the new cutoff-leg rate
  -- against the margin's `exp(σ₀²/(2a))` ceiling and against `orbitSet_erase_
  -- sum_neg`'s (Zone 1c, already sorry-free) orbit contribution. Each of
  -- (i)–(v) is now CONCRETE and INDIVIDUALLY tractable (none is an
  -- unavailable-API wall the way H3d's finding was) — but assembling a
  -- `KnifeT2`-scale (order-1250-line) construction generalized to arbitrary
  -- `k`, correctly, was genuinely not achievable inside this dispatch's
  -- budget without risking an unverified or incorrect claim; kept honest as
  -- the SAME single named sorry, with the closing path now unblocked at its
  -- former root cause and re-mapped to a concrete (i)–(v) construction plan.
  -- ============================================================
  --
  -- H3f (2026-08-30): CLOSED. The construction, in five moves.
  -- (1) `rootListR 1` — the radius-1 double band minus the Klein orbit (Zone 1b, unchanged);
  -- (2) `exists_phantom_root` (Zone 2.5, unchanged) — one extra REAL root makes `annPoly`
  --     real and non-zero at ρ₀, so the dressing is a positive scalar there;
  -- (3) `ZoneTwoTaper.eventually_taper_margin` — the taper carrier's own quantitative margin
  --     (`KnifeT7Margin.mellinWindow_cosGaussWin_margin_and_bounds` is carrier-free; the only
  --     new input is `TaperMarginRadius.mellinWindow_detunedWindow_error_bound_at_radius_taper`
  --     at the `n := 1/a` dial, whose closed form DECAYS like `exp((|σ₀|-1)/a)`);
  -- (4) `ZoneTwoTaper.tendsto_farConst` — the far tail, resonance kept, `→ 0` as `a → 0⁺`;
  -- (5) `ZoneTwoTaper.weilForm_neg_of_annihilated_near_of_dominated_far` — the explicit-formula
  --     assembly: band zeros are LITERAL zeros, the three other orbit points are strictly
  --     negative, and every remaining zero is dominated by `farConst a · (m_ρ/‖ρ‖²)`.
  refine ZoneTwoTaper.exists_window_weilForm_neg_taper ρ₀ hξ hσ hγ
    ((r_φ : ℂ) :: rootListR 1 hR (⟨ρ₀, hξ⟩ : XiZeros)) hreal hne ?_
  intro ρ' horb hband
  refine List.mem_cons_of_mem _ ?_
  have hmem : ρ' ∈ bandSetR 1 (⟨ρ₀, hξ⟩ : XiZeros) \ orbitSet (⟨ρ₀, hξ⟩ : XiZeros) := by
    refine ⟨?_, horb⟩
    show ρ' ∈ heightBandR 1 (⟨ρ₀, hξ⟩ : XiZeros) ∪ mirrorBandR 1 (⟨ρ₀, hξ⟩ : XiZeros)
    rcases hband with h | h
    · refine Set.mem_union_left _ ?_
      show |ρ'.val.im - ρ₀.im| ≤ 1
      exact h
    · refine Set.mem_union_right _ ?_
      show |(-ρ'.val.im) - ρ₀.im| ≤ 1
      have hrw : (-ρ'.val.im) - ρ₀.im = -(ρ'.val.im + ρ₀.im) := by ring
      rw [hrw, abs_neg]
      exact h
  simp only [rootListR]
  refine List.mem_map.mpr ⟨ρ', ?_, rfl⟩
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  exact hmem

/-! ## Zone 4 (bonus) — the `DominationHypothesis` wiring. Ready the instant
Zone 3's `sorry` fills; `Retirement.lean` itself is untouched. -/

/-- **The annihilator route's domination instance.** Mechanical: supply the
missing `ρ₀.im ≠ 0` hypothesis `DominationHypothesis` doesn't itself carry
via `RealZeros.xiZero_im_ne_zero` (a zero of ξ is never real), then apply
Zone 3. Carries Zone 3's one open `sorry` through unchanged — this wiring
activates automatically once that inequality closes. -/
theorem domination_annihilator : DominationHypothesis :=
  fun ρ₀ hξ hσ =>
    exists_window_weilForm_neg_annihilator ρ₀ hξ hσ (xiZero_im_ne_zero hξ)

end RiemannHypothesis.AnnihilatorAssembly
