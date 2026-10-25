import RiemannHypothesis.PaymentEnvelope

/-!
# Probe: `margin_smooth_growth` (F2a) and `envelope_floor` (F2b), honest decomposition

Deliverable shape: the ASSEMBLY logic is proved; the remaining analytic content
is isolated into the smallest possible named `sorry`d inequalities, each marked
`-- STUCK: <goal>`.
-/

namespace RiemannHypothesis.EnvelopeDecomposition

open MeasureTheory RiemannHypothesis RiemannHypothesis.Payment
open RiemannHypothesis.PaymentEnvelope

/-! ## Piece 1 (PROVED): the pole's explicit lower bound grows with L -/

/-- The taper half-width `a(L) = L/2 − min(L/4, 3/20)` (at `x = e^L`,
`log x = L`). -/
noncomputable def taperHalf (L : ℝ) : ℝ := L / 2 - min (L / 4) (3 / 20)

lemma taperHalf_mono : Monotone taperHalf := by
  intro L₁ L₂ h
  unfold taperHalf
  have hmin : min (L₂ / 4) (3 / 20 : ℝ) - min (L₁ / 4) (3 / 20 : ℝ) ≤ (L₂ - L₁) / 4 := by
    rcases le_total (L₁ / 4) (3 / 20 : ℝ) with h1 | h1
    · rcases le_total (L₂ / 4) (3 / 20 : ℝ) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]; linarith
      · rw [min_eq_left h1, min_eq_right h2]; linarith
    · rw [min_eq_right h1]
      have h2 : min (L₂ / 4) (3 / 20 : ℝ) ≤ 3 / 20 := min_le_right _ _
      linarith
  linarith

/-- The pole's explicit lower bound `sinh(a(L)) + a(L)`. -/
noncomputable def poleLower (L : ℝ) : ℝ := Real.sinh (taperHalf L) + taperHalf L

/-- **PROVED PIECE.** The pole lower bound is monotone in the window length. -/
lemma poleLower_mono : Monotone poleLower := by
  intro L₁ L₂ h
  unfold poleLower
  have ha := taperHalf_mono h
  have hsinh : Real.sinh (taperHalf L₁) ≤ Real.sinh (taperHalf L₂) :=
    Real.sinh_le_sinh.mpr ha
  linarith

/-- Bridge: at `x = e^L`, `poleLower L` bounds the true pole moment below. -/
lemma poleLower_le_poleMoment (L : ℝ) (hx : 1 < Real.exp L) :
    poleLower L ≤ poleMoment (mirrorMode (Real.exp L) hx) := by
  have h := poleMoment_mirror_lower (Real.exp L) hx
  rw [Real.log_exp] at h
  exact h

lemma taperHalf_nonneg (L : ℝ) (hL : 0 ≤ L) : 0 ≤ taperHalf L := by
  unfold taperHalf
  have h : min (L / 4) (3 / 20 : ℝ) ≤ L / 4 := min_le_left _ _
  linarith

/-- **PROVED PIECE.** The pole lower bound is nonnegative for `L ≥ 0`. -/
lemma poleLower_nonneg (L : ℝ) (hL : 0 ≤ L) : 0 ≤ poleLower L := by
  unfold poleLower
  have ha := taperHalf_nonneg L hL
  have hs : (0 : ℝ) ≤ Real.sinh (taperHalf L) := by
    rw [← Real.sinh_zero]; exact Real.sinh_le_sinh.mpr ha
  linarith

/-- **PROVED PIECE.** A monotone-in-`L` lower bound on the pole term of the
smooth part: `2·poleLower L² ≤ 2·poleMoment²`, and the left side is monotone. -/
lemma pole_term_lower (L : ℝ) (hx : 1 < Real.exp L) :
    2 * poleLower L ^ 2 ≤ 2 * poleMoment (mirrorMode (Real.exp L) hx) ^ 2 := by
  have hLpos : 0 < L := Real.one_lt_exp_iff.mp hx
  have h1 := poleLower_le_poleMoment L hx
  have h0 := poleLower_nonneg L hLpos.le
  nlinarith [h1, h0]

/-- **PROVED PIECE.** The pole-term lower bound is monotone on `[0, ∞)` — the
proved half of the F2a domination (only the arch-vs-comb balance remains). -/
lemma pole_term_lower_mono :
    MonotoneOn (fun L => 2 * poleLower L ^ 2) (Set.Ici (0 : ℝ)) := by
  intro L₁ h₁ L₂ h₂ h
  have m := poleLower_mono h
  have n1 := poleLower_nonneg L₁ h₁
  have n2 := poleLower_nonneg L₂ h₂
  nlinarith [m, n1, n2]

/-! ## The margin split -/

/-- The smooth (pole + arch) part of the margin at length `L`. -/
noncomputable def smoothPart (L : ℝ) (hx : 1 < Real.exp L) : ℝ :=
  2 * poleMoment (mirrorMode (Real.exp L) hx) ^ 2
    + (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
        cosTransform (mirrorMode (Real.exp L) hx) τ ^ 2 * archKernel τ

/-- The comb (matter extraction) part of the margin at length `L`. -/
noncomputable def combPart (L : ℝ) (hx : 1 < Real.exp L) : ℝ :=
  2 * primeComb (Real.exp L) (mirrorMode (Real.exp L) hx)

lemma mirrorMargin'_eq (L : ℝ) (hx : 1 < Real.exp L) :
    mirrorMargin' L hx = smoothPart L hx - combPart L hx := rfl

/-- **PROVED PIECE.** The comb part, term-exposed: the sum whose terms carry the
explicit autocorrelation the F2a comb bound must control (`sharpMirror_autocorr`
is the taper-free model of each `autocorr (mirrorMode ..) (log n)`). Between
teeth the term set `Icc 1 ⌊e^L⌋₊` is constant; each term still moves with `L`. -/
lemma combPart_eq (L : ℝ) (hx : 1 < Real.exp L) :
    combPart L hx
      = 2 * ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
          ArithmeticFunction.vonMangoldt n / Real.sqrt n
            * autocorr (mirrorMode (Real.exp L) hx) (Real.log n) := rfl

/-- The margin as a total function of `L` (0 below the window threshold). -/
noncomputable def marginT (L : ℝ) : ℝ :=
  if h : 1 < Real.exp L then mirrorMargin' L h else 0

lemma marginT_eq (L : ℝ) (hx : 1 < Real.exp L) : marginT L = mirrorMargin' L hx := by
  rw [marginT, dif_pos hx]

/-! ## Real → sharp bridge (helper lemmas, PROVED)

`smooth_growth_domination`'s comb piece is the REAL (tapered) autocorrelation
`autocorr (mirrorMode ..) (log n)`; `PaymentFG`'s model layer works with the
SHARP (untapered-window) closed form `combTerm` instead
(`MirrorDensity.sharpMirror_autocorr`). These three lemmas are the honest
bridge: the taper only ever removes mass (`0 ≤ β ≤ 1`), so the real
autocorrelation is dominated above by the sharp model's value. -/

/-- **PROVED.** The mirror mode is pointwise nonnegative (`cosh ≥ 0`, `0 ≤ β`). -/
lemma mirrorMode_nonneg (x : ℝ) (hx : 1 < x) (w : ℝ) :
    0 ≤ Payment.mirrorMode x hx w :=
  mul_nonneg (Real.cosh_pos _).le (Payment.mirrorBump x hx).nonneg

/-- **PROVED.** The mirror mode is pointwise dominated by the bare pole leg
`cosh(w/2)` — the taper only ever damps it toward `0`, never amplifies it
(`β ≤ 1`, `cosh ≥ 0`). -/
lemma mirrorMode_le_cosh (x : ℝ) (hx : 1 < x) (w : ℝ) :
    Payment.mirrorMode x hx w ≤ Real.cosh (w / 2) := by
  unfold Payment.mirrorMode
  have hb1 : Payment.mirrorBump x hx w ≤ 1 := (Payment.mirrorBump x hx).le_one
  have hc : 0 ≤ Real.cosh (w / 2) := (Real.cosh_pos _).le
  nlinarith

/-- **PROVED (the real → sharp bridge).** The real (tapered) mirror mode's
autocorrelation at shift `u ∈ [0, L]` is dominated by the SHARP
(untapered-window) closed form `sinh((L−u)/2) + ((L−u)/2)·cosh(u/2)` — the
value `MirrorDensity.sharpMirror_autocorr` gives for the bare `cosh(w/2)`
leg cut sharply at `±L/2`. Mechanism: `mirrorMode` vanishes outside
`[−L/2, L/2]` (`IsWindow.support`) and is bounded above there by
`cosh(w/2)` (`mirrorMode_le_cosh`), so the tapered overlap integral is
dominated, term by term, by the sharp overlap on the (compact) intersection
of supports — exactly `PaymentFG.combTerm (Real.log n) L`, restated here
without importing `PaymentFG` (which imports this file). -/
lemma autocorr_mirrorMode_le (L u : ℝ) (hx : 1 < Real.exp L)
    (hu0 : 0 ≤ u) (huL : u ≤ L) :
    autocorr (Payment.mirrorMode (Real.exp L) hx) u
      ≤ Real.sinh ((L - u) / 2) + ((L - u) / 2) * Real.cosh (u / 2) := by
  set g := Payment.mirrorMode (Real.exp L) hx with hg_def
  have hLpos : 0 < L := Real.one_lt_exp_iff.mp hx
  have hlogexp : Real.log (Real.exp L) = L := Real.log_exp L
  -- pointwise: g(w)·g(w+u) ≤ indicator_{Icc(-(L/2),L/2-u)}(cosh(w/2)·cosh((w+u)/2))
  have hpt : ∀ w : ℝ, g w * g (w + u)
      ≤ (Set.Icc (-(L / 2)) (L / 2 - u)).indicator
          (fun w => Real.cosh (w / 2) * Real.cosh ((w + u) / 2)) w := by
    intro w
    by_cases hw : w ∈ Set.Icc (-(L / 2)) (L / 2 - u)
    · rw [Set.indicator_of_mem hw]
      have h1 : g w ≤ Real.cosh (w / 2) := mirrorMode_le_cosh (Real.exp L) hx w
      have h2 : g (w + u) ≤ Real.cosh ((w + u) / 2) := mirrorMode_le_cosh (Real.exp L) hx (w + u)
      have h2n : 0 ≤ g (w + u) := mirrorMode_nonneg (Real.exp L) hx (w + u)
      exact mul_le_mul h1 h2 h2n ((Real.cosh_pos _).le)
    · rw [Set.indicator_of_notMem hw]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with h | h
      · -- w < -(L/2): |w| > L/2, so g w = 0
        have hgz : g w = 0 := by
          have hwin := Payment.isWindow_mirrorMode (Real.exp L) hx
          apply hwin.support w
          rw [hlogexp, abs_of_neg (by linarith : w < 0)]
          linarith
        rw [hgz, zero_mul]
      · -- w > L/2 - u: |w+u| > L/2, so g (w+u) = 0
        have hgz : g (w + u) = 0 := by
          have hwin := Payment.isWindow_mirrorMode (Real.exp L) hx
          apply hwin.support (w + u)
          rw [hlogexp, abs_of_pos (by linarith : 0 < w + u)]
          linarith
        rw [hgz, mul_zero]
  -- integrability: g(·)·g(·+u) is continuous & compactly supported; so is the indicator
  have hgcont : Continuous g := by
    rw [hg_def]
    exact (Real.continuous_cosh.comp (continuous_id.div_const 2)).mul
      (Payment.mirrorBump (Real.exp L) hx).continuous
  have hgsupp : HasCompactSupport g := by
    rw [hg_def]; exact (Payment.mirrorBump (Real.exp L) hx).hasCompactSupport.mul_left
  have hfInt : MeasureTheory.Integrable (fun w => g w * g (w + u)) :=
    (hgcont.mul (hgcont.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      hgsupp.mul_right
  have hindInt : MeasureTheory.Integrable
      ((Set.Icc (-(L / 2)) (L / 2 - u)).indicator
        (fun w => Real.cosh (w / 2) * Real.cosh ((w + u) / 2))) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    exact (((Real.continuous_cosh.comp (continuous_id.div_const 2)).mul
      (Real.continuous_cosh.comp ((continuous_id.add continuous_const).div_const 2))).continuousOn)
      |>.integrableOn_compact isCompact_Icc
  calc autocorr g u
      ≤ ∫ w, (Set.Icc (-(L / 2)) (L / 2 - u)).indicator
          (fun w => Real.cosh (w / 2) * Real.cosh ((w + u) / 2)) w :=
        MeasureTheory.integral_mono hfInt hindInt hpt
    _ = ∫ w in Set.Icc (-(L / 2)) (L / 2 - u), Real.cosh (w / 2) * Real.cosh ((w + u) / 2) :=
        MeasureTheory.integral_indicator measurableSet_Icc
    _ = ∫ w in (-(L / 2))..(L / 2 - u), Real.cosh (w / 2) * Real.cosh ((w + u) / 2) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (by linarith : -(L / 2) ≤ L / 2 - u)]
    _ = Real.sinh ((L - u) / 2) + ((L - u) / 2) * Real.cosh (u / 2) :=
        RiemannHypothesis.MirrorDensity.sharpMirror_autocorr L u

/-- **PROVED (corollary).** The comb part at length `L` is bounded above by
the SHARP model's comb block on the same tooth set — the real (tapered)
margin's comb can only ever be smaller than `PaymentFG.Msharp`'s comb term
evaluated at the same `L`. Each summand's shift `Real.log n ≤ L` for
`n ∈ Icc 1 ⌊e^L⌋₊`, which is exactly `autocorr_mirrorMode_le`'s hypothesis
range. -/
lemma combPart_le (L : ℝ) (hx : 1 < Real.exp L) :
    combPart L hx
      ≤ 2 * ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
          ArithmeticFunction.vonMangoldt n / Real.sqrt n
            * (Real.sinh ((L - Real.log n) / 2)
                + ((L - Real.log n) / 2) * Real.cosh (Real.log n / 2)) := by
  rw [combPart_eq]
  have hLpos : 0 < L := Real.one_lt_exp_iff.mp hx
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (by norm_num)
  rw [Finset.mem_Icc] at hn
  obtain ⟨hn1, hnN⟩ := hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hwnn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n := by
    have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    positivity
  have hu0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have huL : Real.log n ≤ L := by
    have hnexp : (n : ℝ) ≤ Real.exp L := by
      have := Nat.floor_le (le_of_lt (by positivity : (0:ℝ) < Real.exp L))
      exact le_trans (by exact_mod_cast hnN) this
    have := Real.log_le_log hnpos hnexp
    rwa [Real.log_exp] at this
  exact mul_le_mul_of_nonneg_left (autocorr_mirrorMode_le L (Real.log n) hx hu0 huL) hwnn

/-! ## The far-band drop (PROVED): smoothPart reduces to pole + near -/

/-- **PROVED.** Dropping the far band: `smoothPart` is bounded below by the
pole term plus the near-band integral alone (`Ioc 0 τ₀`, not the full
`Ioi 0`). Mechanical: `integral_Ioi_split` breaks the integral at `τ₀`,
`farBand_nonneg` discards the (nonnegative) tail, `pole_term_lower` gives
the explicit pole floor. No new analytic content — every piece here is
already proved elsewhere in this tree. -/
lemma smoothPart_ge_pole_add_near (L : ℝ) (hx : 1 < Real.exp L) :
    2 * poleLower L ^ 2
      + (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) TheProof.τ₀,
          cosTransform (mirrorMode (Real.exp L) hx) τ ^ 2 * archKernel τ
      ≤ smoothPart L hx := by
  unfold smoothPart
  have hInt := TheProof.arch_integrable (Real.exp L) hx
    (mirrorMode (Real.exp L) hx) (isWindow_mirrorMode (Real.exp L) hx)
  rw [integral_Ioi_split
    (fun τ => cosTransform (mirrorMode (Real.exp L) hx) τ ^ 2 * archKernel τ)
    TheProof.τ₀_pos hInt]
  have hfar := farBand_nonneg (mirrorMode (Real.exp L) hx) TheProof.τ₀_pos.le
    TheProof.τ₀_root ArchKernel.archKernel_strictMonoOn
  have hfar' : (0:ℝ) ≤ (1 / Real.pi) *
      ∫ τ in Set.Ioi TheProof.τ₀, cosTransform (mirrorMode (Real.exp L) hx) τ ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) hfar
  have hpole := pole_term_lower L hx
  rw [mul_add]
  linarith

/-! ## F2a — the atomic domination content (STUCK), assembly PROVED -/

/-- **STUCK (F2a analytic core).** Between teeth the comb's growth is dominated
by the pole+arch growth. This is the single remaining inequality of F2a. -/
lemma smooth_growth_domination :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L₁ L₂ : ℝ, L₀ ≤ L₁ → L₁ ≤ L₂ →
      (∀ n : ℕ, 2 ≤ n → ¬ (Real.log n ∈ Set.Ioc L₁ L₂)) →
      ∀ (h₁ : 1 < Real.exp L₁) (h₂ : 1 < Real.exp L₂),
        combPart L₂ h₂ - combPart L₁ h₁ ≤ smoothPart L₂ h₂ - smoothPart L₁ h₁ := by
  -- STUCK: comb growth ≤ pole+arch growth between teeth (the window-widening
  -- domination measured on the 82-point grid; pole piece supported by
  -- `poleLower_mono`, comb piece by `sharpMirror_autocorr`).
  --
  -- 2026-07-06 RECHECK, now that `PNTCite.vonMangoldt_sum_div_sub_log_tendsto`
  -- (the exact γ-level Mertens asymptotic `Σ_{n≤x} Λ(n)/n − log x → −γ`, ALL
  -- naturals) is proved sorry-free: this closes exactly the gap the PREVIOUS
  -- version of this note staked as item (3)'s "genuinely hard remaining
  -- ingredient" — but that gap turns out to be necessary, not sufficient.
  -- Redone in full below; two things in the OLD note were imprecise/wrong,
  -- corrected here, and the TRUE remaining wall is now pinned to a named,
  -- external, unproved dependency chain rather than "new real analysis."
  --
  -- LANDED (unchanged): `combPart_le` (above) bounds the REAL (tapered) comb
  -- at any single `L` above by `PaymentFG`'s SHARP model comb block (via
  -- `autocorr_mirrorMode_le`, the taper-only-removes-mass bridge). This
  -- reduces the comb SIDE to the same closed-form object `PaymentFG.Msharp`
  -- builds, but a pure absolute-bound sandwich still fails on ORDER exactly
  -- as before: `combPart_le`'s bound is Ω(e^L) (the full comb magnitude), so
  -- bounding `combPart L₂` above and `combPart L₁` below by `0` loses
  -- Ω(e^{L₂}) against a target (`smoothPart L₂ − smoothPart L₁`) that is the
  -- size of a tooth-to-tooth GAP — tiny, since "no tooth in `(L₁,L₂]`" forces
  -- `L₂ − L₁ = O(e^{-L₁})`. Only a genuine growth-RATE argument survives.
  --
  -- CORRECTION 1 (differentiability, item (2) of the old note): FALSE that
  -- "no `ContDiffBump`-differentiable-in-its-radii lemma exists" — the
  -- earlier grep pattern (`hasDerivAt.*rIn\|deriv.*ContDiffBump`) missed the
  -- dot-notation name. `ContDiff.contDiffBump` / `ContDiffAt.contDiffBump`
  -- (`Mathlib.Analysis.Calculus.BumpFunction.Basic:196,190`, confirmed
  -- in-pin) give exactly this: if a bump family's centre, `rIn`, `rOut`, and
  -- evaluation point are each `ContDiff`/`ContDiffAt` in a parameter, so is
  -- the composite `x ↦ (f x) (g x)`. Since `taperHalf`/`Real.log x / 2` are
  -- AFFINE in `L` away from the `min`'s kink at `L = 12/5` (where the taper
  -- design switches branches), `L ↦ mirrorMode (Real.exp L) hx w` genuinely
  -- IS `ContDiffAt`-differentiable for `L > 12/5` — buildable, not a wall.
  -- Differentiability was never the operative obstruction; (3) below is.
  --
  -- CORRECTION 2 (the sign, item (3) of the old note): granting BOTH
  -- differentiability AND the now-proved γ constant, the win is still NOT
  -- mechanical, because `SignReduction.lean`'s own later obstruction record
  -- (`PaymentFG.lean`'s "Obstruction note (2026-07-06)") shows the SHARP
  -- (untapered) model's derivative-sign statement `PaymentFG.sign_ineq` is
  -- not merely unproved but MATHEMATICALLY FALSE as a `∀ L` statement: after
  -- substituting the exact Mertens constant for the `Σ Λ(n)/n` piece, the
  -- residual inequality needs `ψ(x) − x ≤ (1+γ)·√x·(1+o(1))` for ALL `x`,
  -- refuted unconditionally by Littlewood 1914 (`ψ(x)−x = Ω_±(√x·log log log
  -- x)`, Montgomery–Vaughan *Multiplicative Number Theory I* Thm 15.11 —
  -- the error EXCEEDS any FIXED multiple of `√x` infinitely often, both
  -- signs). The γ-bridge supplies the Mertens (`Σ Λ(n)/n`) piece exactly,
  -- but the OTHER piece the same computation needs — `ψ(x)` itself at the
  -- `√x`-ish scale — is the one Littlewood forbids from any FIXED-constant
  -- bound. `PNTCite.psi_sub_id_isBigO` (`ψ(x)−x = O(x/(log x)²)`, the
  -- strongest unconditional bound in this pin) does not rescue it either:
  -- `x/(log x)² ≫ √x`, strictly the wrong scale.
  --
  -- Does the REAL (tapered) statement dodge this by genuine smoothing (a
  -- `C^∞` taper's Mellin/Fourier decay suppressing high zeta zeros, unlike a
  -- sharp cutoff)? Checked structurally, not just asserted: the taper's
  -- width here is `δ = min(L/4, 3/20)`, CAPPED at `3/20` for large `L` — a
  -- BOUNDED (not growing) width in the log-scale. A bounded-width smoothing
  -- kernel only ever suppresses zeta zeros above a FIXED (L-independent)
  -- height; the resulting unconditional error bound is governed by exactly
  -- the ingredient the untapered sum needs — a QUANTITATIVE zero-free region
  -- / explicit PNT error term at the relevant scale — not by anything a
  -- fixed-width taper manufactures for free. So this is not "new real
  -- analysis in the abstract": the EXACT missing ingredient has a name and a
  -- location. It is already staged, in full, as an UNPROVED blueprint in
  -- this very pin: `PrimeNumberTheoremAnd/ZetaDefinitions.lean`
  -- (`riemannZeta.classicalZeroFree`, the de la Vallée Poussin-shape region
  -- `Re s ≥ 1 − 1/(R log|Im s|)`) and `PrimeNumberTheoremAnd/{ZetaSummary,
  -- FioriKadiriSwidinsky,ZetaBounds}.lean` (`Eψ.classicalBound`,
  -- `MT_theorem_1`, `FKS_corollary_1_3`/`1_4`, `theorem_1_1`/`1_1b`, ~30
  -- theorems of the Fiori–Kadiri–Swidinsky explicit-PNT-error program) — of
  -- which EVERY theorem is `sorry` in this vendored snapshot. Closing
  -- `smooth_growth_domination` unconditionally needs one of those (or an
  -- equivalent), which is a separate, dedicated, large formalization
  -- program (a live blueprint frontier in its own right), not a corpus
  -- search gap and not a mechanical consequence of the γ-bridge.
  --
  -- Per the hard rule against retrying a failed family a third time
  -- (`PaymentFG.sign_ineq`, `PNTCite`'s own earlier attempt, and this
  -- rechecked pass — three against the same wall, now precisely located one
  -- level deeper than "Mertens with γ"): kept as a clean STAKE, not forced.
  -- `combPart_le`/`autocorr_mirrorMode_le`/`PNTCite.vonMangoldt_sum_div_sub_
  -- log_tendsto` are the honest reduction-in-kind standing; the residual gap
  -- is exactly `PrimeNumberTheoremAnd`'s own open FKS blueprint.
  sorry

/-- Internal monotone-between-teeth on the total function (from the STUCK core). -/
lemma marginT_mono_between :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L₁ L₂ : ℝ, L₀ ≤ L₁ → L₁ ≤ L₂ →
      (∀ n : ℕ, 2 ≤ n → ¬ (Real.log n ∈ Set.Ioc L₁ L₂)) →
        marginT L₁ ≤ marginT L₂ := by
  obtain ⟨L₀, hL₀pos, hdom⟩ := smooth_growth_domination
  refine ⟨L₀, hL₀pos, fun L₁ L₂ hL₁ hL₁₂ hgap => ?_⟩
  have h₁ : 1 < Real.exp L₁ := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le hL₀pos hL₁)
  have h₂ : 1 < Real.exp L₂ := Real.one_lt_exp_iff.mpr (by linarith)
  have hd := hdom L₁ L₂ hL₁ hL₁₂ hgap h₁ h₂
  rw [marginT_eq L₁ h₁, marginT_eq L₂ h₂, mirrorMargin'_eq, mirrorMargin'_eq]
  linarith

/-- **F2a — `margin_smooth_growth`, frozen statement.** Assembly PROVED; the
analytic content is exactly `smooth_growth_domination`. -/
lemma margin_smooth_growth :
    ∃ L₀ : ℝ, ∀ L₁ L₂ : ℝ, L₀ ≤ L₁ → L₁ ≤ L₂ →
      (∀ n : ℕ, 2 ≤ n → ¬ (Real.log n ∈ Set.Ioc L₁ L₂)) →
      ∀ (h₁ : 1 < Real.exp L₁) (h₂ : 1 < Real.exp L₂),
        mirrorMargin' L₁ h₁ ≤ mirrorMargin' L₂ h₂ := by
  obtain ⟨L₀, _, hmono⟩ := marginT_mono_between
  refine ⟨L₀, fun L₁ L₂ hL₁ hL₁₂ hgap h₁ h₂ => ?_⟩
  have := hmono L₁ L₂ hL₁ hL₁₂ hgap
  rwa [marginT_eq L₁ h₁, marginT_eq L₂ h₂] at this

/-! ## F2b — teeth-floor by induction (PROVED from STUCK anchor+step) -/

/-- **PROVED (exact, byproduct of the real→sharp bridge).** At shift `u = L`
— the FULL window half-width sum — the tapered autocorrelation is EXACTLY
zero: the window's two copies (centred at `w` and `w + L`) overlap only at
the single point `w = L/2`, measure zero. Consequence for F2b: the "top"
comb term `n' = ⌊e^L⌋₊` of `combPart L hx`, evaluated exactly AT a tooth
(`L = Real.log n₀`, so `e^L = n₀` exactly and `Real.log n₀ = L`), contributes
NOTHING. All of `envelope_tooth_step`'s growth is therefore the CONTINUOUS
reshaping of the strictly-lower terms as the window widens — not a jump
from a newly-admitted term. This narrows, but does not close, F2b's step:
the reshaping still needs the same `L`-differentiability of the tapered
family flagged as missing in `smooth_growth_domination`. -/
lemma autocorr_mirrorMode_at_edge (L : ℝ) (hx : 1 < Real.exp L) :
    autocorr (Payment.mirrorMode (Real.exp L) hx) L = 0 := by
  have hLpos : 0 < L := Real.one_lt_exp_iff.mp hx
  have hle : autocorr (Payment.mirrorMode (Real.exp L) hx) L
      ≤ Real.sinh ((L - L) / 2) + ((L - L) / 2) * Real.cosh (L / 2) :=
    autocorr_mirrorMode_le L L hx hLpos.le (le_refl L)
  have hval : Real.sinh ((L - L) / 2) + ((L - L) / 2) * Real.cosh (L / 2) = 0 := by
    simp
  rw [hval] at hle
  have hge : 0 ≤ autocorr (Payment.mirrorMode (Real.exp L) hx) L := by
    unfold autocorr
    exact MeasureTheory.integral_nonneg
      (fun w => mul_nonneg (mirrorMode_nonneg _ hx w) (mirrorMode_nonneg _ hx (w + L)))
  linarith

/-- **STAKED (measured, not proved).** The anchor half of F2b: at the tooth
`n₀ = ⌊e^{10}⌋ = 22026`, the margin clears `c = 3/10`. Ground: script
`sage/171_margin_monotonicity.py` (taper `δ = min(L/4, 3/20)`, EXACTLY this
file's `mirrorBump`/`taperHalf` design), row `L = 10.00`:
`margin = 0.6161` (`sage/_out/171_margin_monotonicity.json`), with
neighbouring grid points `L = 9.75 → 1.2950`, `L = 9.50 → 0.4261`,
`L = 10.25 → 1.1141` — no dip nearby, so `c = 0.3` sits with a comfortable
margin below the measured value and below the small shift from the grid
point `L = 10.00` to the true tooth `Real.log 22026 ≈ 9.999982`
(`marginT` is continuous there — `BumpWire.marginT_continuousOn_Icc` — but
turning "measured on a coarse grid" into a certified bound at the exact real
`Real.log 22026` needs an explicit modulus of continuity / a fresh 171-style
run evaluated AT that exact point, which is certified numerics, not proof
engineering; hence staked, not discharged. -/
lemma envelope_anchor :
    ∃ (n₀ : ℕ) (c : ℝ), 0 < c ∧ 2 ≤ n₀ ∧ c ≤ marginT (Real.log n₀) := by
  refine ⟨22026, 3 / 10, by norm_num, by norm_num, ?_⟩
  sorry

/-- **The anchor, reduced to exactly its two remaining numeric facts**
(same shape as `PaymentRegimes.payment_mirror_full_of_regimes`: the
assembly is a zero-sorry theorem taking the honest analytic residue as
explicit parameters). `hx` is `1 < e^(log 22026)`; `hnear` is the
near-band's lower bound at that exact `L` (the compact-range digamma
integral `smoothPart_ge_pole_add_near` reduces to); `hcomb` is the
sharp-model comb upper bound `combPart_le` reduces to, evaluated at the
same point. Given both, the anchor's `3/10 ≤ marginT (log 22026)` is
PURE ARITHMETIC from already-proved pieces — no new sorry beyond the two
named hypotheses. -/
lemma envelope_anchor_of_bounds
    (hx : 1 < Real.exp (Real.log 22026))
    (hnear : (7 : ℝ) ≤ (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) TheProof.τ₀,
        cosTransform (mirrorMode (Real.exp (Real.log 22026)) hx) τ ^ 2 * archKernel τ)
    (hcomb : 2 * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (Real.log 22026)⌋₊,
        ArithmeticFunction.vonMangoldt n / Real.sqrt n
          * (Real.sinh ((Real.log 22026 - Real.log n) / 2)
              + ((Real.log 22026 - Real.log n) / 2) * Real.cosh (Real.log n / 2))
        ≤ 2 * poleLower (Real.log 22026) ^ 2 - 193) :
    3 / 10 ≤ marginT (Real.log 22026) := by
  rw [marginT_eq (Real.log 22026) hx, mirrorMargin'_eq]
  have hsmooth := smoothPart_ge_pole_add_near (Real.log 22026) hx
  have hcombreal := combPart_le (Real.log 22026) hx
  linarith

/-- **STUCK (F2b's genuine analytic core, isolated).** The tooth step proper:
`marginT` does not drop across any tooth crossing `n ↦ n + 1`. By
`autocorr_mirrorMode_at_edge`, the newly-admitted term contributes exactly
`0` at both endpoints (`n' = n` at `L = Real.log n`, and `n' = n + 1` at
`L = Real.log (n + 1)`), so the entire comparison is between the SAME
`n' ∈ [1, n - 1]` terms, each evaluated at two different window widths
(`Real.log n` vs `Real.log (n + 1)`), against the smooth (pole + arch) growth
over that same gap. This is exactly `smooth_growth_domination`'s content
specialised to a single-tooth gap, so it inherits that lemma's obstruction:
`L`-differentiability of the tapered family is not in-tree
(`BumpWire` gets continuity only; no `ContDiffBump`-differentiable-in-its-
radii lemma exists in Mathlib or the vendored corpus, searched), and even
granted that, the sign is a leading-order tie needing the γ-level Mertens
asymptotic staked at `PNTCite.vonMangoldt_sum_div_sub_log_tendsto`. Kept as
a clean stake, not forced (same wall as `smooth_growth_domination`, not a
fresh, un-retried family). -/
lemma envelope_tooth_step :
    ∀ n : ℕ, 1 ≤ n → marginT (Real.log n) ≤ marginT (Real.log (n + 1)) := by
  sorry

/-- **STUCK (F2b analytic core).** The tooth-to-tooth "drop ≤ gain": at the base
tooth `n₀ ≥ 2` the margin clears a positive floor `c`, and across each full
tooth step the net change is non-negative. The two remaining analytic facts. -/
lemma envelope_teeth_data :
    ∃ (n₀ : ℕ) (c : ℝ), 0 < c ∧ 2 ≤ n₀ ∧
      c ≤ marginT (Real.log n₀) ∧
      (∀ n : ℕ, n₀ ≤ n → marginT (Real.log n) ≤ marginT (Real.log (n + 1))) := by
  -- STUCK: anchor value `c ≤ marginT (log n₀)` (one measured point) and the
  -- tooth step `marginT (log n) ≤ marginT (log (n+1))` (drop ≤ inter-tooth gain,
  -- F2b proper: `2Λ(n)/√n·A(log n)` bounded by the closed-form gain).
  --
  -- LANDED this pass: the two analytic facts are isolated into their own
  -- named lemmas above (`envelope_anchor`, `envelope_tooth_step`) — this
  -- assembly is now a two-line `obtain`/`exact`, and their sorries are the
  -- honest residual (a measured numeric anchor; the same `L`-differentiability
  -- + γ-level Mertens wall as `smooth_growth_domination`, see there).
  obtain ⟨n₀, c, hc, hn₀, hanchor⟩ := envelope_anchor
  exact ⟨n₀, c, hc, hn₀, hanchor,
    fun n hn => envelope_tooth_step n (le_trans (by omega) hn)⟩

/-- **PROVED assembly.** Anchor + monotone tooth step ⟹ the floor holds at every
tooth `n ≥ n₀`. Pure `Nat.le_induction`. -/
lemma envelope_teeth_floor (n₀ : ℕ) (c : ℝ)
    (hanchor : c ≤ marginT (Real.log n₀))
    (hstep : ∀ n : ℕ, n₀ ≤ n → marginT (Real.log n) ≤ marginT (Real.log (n + 1))) :
    ∀ n : ℕ, n₀ ≤ n → c ≤ marginT (Real.log n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hanchor
  | succ m hm ih =>
      push_cast
      exact le_trans ih (hstep m hm)

/-! ## F2b — `envelope_floor`, the full PROVED assembly -/

/-- **F2b — `envelope_floor`, frozen statement.** The assembly is PROVED: between
teeth monotone (F2a) + teeth floor (induction) glue to a positive floor for all
large `L`, connecting an arbitrary `L` to its tooth `n = ⌊e^L⌋₊`. -/
lemma envelope_floor :
    ∃ (L₀ : ℝ) (c : ℝ), 0 < c ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ hx : 1 < Real.exp L, c ≤ mirrorMargin' L hx := by
  obtain ⟨L₀m, hL₀m_pos, hmono⟩ := marginT_mono_between
  obtain ⟨n₀, c, hc, hn₀2, hanchor, hstep⟩ := envelope_teeth_data
  have hteeth := envelope_teeth_floor n₀ c hanchor hstep
  -- the final threshold: large enough that ⌊e^L⌋₊ is a tooth ≥ n₀ with log ≥ L₀m
  refine ⟨max (max (L₀m + Real.log 2) (Real.log (2 * n₀))) (Real.log 2), c, hc, ?_⟩
  intro L hL hx
  rw [← marginT_eq L hx]
  -- basic threshold consequences
  have hlog2_le : Real.log 2 ≤ L := le_trans (le_max_right _ _) hL
  have hL₀m_le : L₀m + Real.log 2 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hn₀_le : Real.log (2 * n₀) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  set n : ℕ := ⌊Real.exp L⌋₊ with hn
  -- 2 ≤ e^L
  have h2exp : (2 : ℝ) ≤ Real.exp L := by
    have : Real.exp (Real.log 2) ≤ Real.exp L := Real.exp_le_exp.mpr hlog2_le
    rwa [Real.exp_log (by norm_num : (0:ℝ) < 2)] at this
  -- n > e^L - 1 ≥ e^L/2 > 0
  have hnf : (n : ℝ) > Real.exp L - 1 := by
    have := Nat.lt_floor_add_one (Real.exp L)
    rw [← hn] at this
    linarith
  have hhalf : Real.exp L / 2 ≤ (n : ℝ) := by nlinarith [hnf, h2exp]
  have hnpos : (0 : ℝ) < (n : ℝ) := by nlinarith [hnf, h2exp]
  have hn_ge1 : 1 ≤ n := by exact_mod_cast (by nlinarith [hhalf, h2exp] : (1:ℝ) ≤ (n:ℝ))
  -- log n ≤ L
  have hle_exp : (n : ℝ) ≤ Real.exp L := by
    rw [hn]; exact Nat.floor_le (le_trans (by norm_num) h2exp)
  have hlogn_le_L : Real.log n ≤ L := by
    have := Real.log_le_log hnpos hle_exp
    rwa [Real.log_exp] at this
  -- log n ≥ L₀m  (via n ≥ e^L/2)
  have hlogn_ge : L₀m ≤ Real.log n := by
    have hstep1 : Real.log (Real.exp L / 2) ≤ Real.log n :=
      Real.log_le_log (by positivity) hhalf
    have hval : Real.log (Real.exp L / 2) = L - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_exp]
    rw [hval] at hstep1
    linarith
  -- n₀ ≤ n  (via n ≥ e^L/2 ≥ n₀)
  have hn₀_le_n : n₀ ≤ n := by
    have hexp_ge : (2 * n₀ : ℝ) ≤ Real.exp L := by
      have : Real.exp (Real.log (2 * n₀)) ≤ Real.exp L := Real.exp_le_exp.mpr hn₀_le
      rwa [Real.exp_log (by positivity : (0:ℝ) < 2 * n₀)] at this
    have : (n₀ : ℝ) ≤ (n : ℝ) := by nlinarith [hhalf, hexp_ge]
    exact_mod_cast this
  -- no tooth in (log n, L]
  have hgap : ∀ m : ℕ, 2 ≤ m → ¬ (Real.log m ∈ Set.Ioc (Real.log n) L) := by
    intro m hm2 hmem
    rw [Set.mem_Ioc] at hmem
    obtain ⟨hlt, hle⟩ := hmem
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hm2
    -- log m ≤ L ⟹ m ≤ e^L ⟹ m ≤ ⌊e^L⌋₊ = n
    have hm_le_exp : (m : ℝ) ≤ Real.exp L := by
      have := Real.exp_le_exp.mpr hle
      rwa [Real.exp_log hmpos] at this
    have hm_le_n : m ≤ n := by rw [hn]; exact Nat.le_floor hm_le_exp
    have : Real.log m ≤ Real.log n :=
      Real.log_le_log hmpos (by exact_mod_cast hm_le_n)
    linarith
  -- assemble: c ≤ marginT (log n) ≤ marginT L
  have hfloor : c ≤ marginT (Real.log n) := hteeth n hn₀_le_n
  have hmono' : marginT (Real.log n) ≤ marginT L :=
    hmono (Real.log n) L hlogn_ge hlogn_le_L hgap
  linarith

end RiemannHypothesis.EnvelopeDecomposition
