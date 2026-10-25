import RiemannHypothesis.Payment

/-!
# The mirror family's uniform second-derivative L¹ bound

**The development** that both `PaymentCompact.marginT_continuousOn_Icc`'s
`sorry` and `ArchGrowth`'s far-tail leaf stand on: a *uniform-in-L* second-
derivative L¹ bound for the mirror family

  `h_L(w) = cosh(w/2) · mirrorBump(exp L)(w)`   ( `= mirrorMode (exp L) hL` ).

`mirror_secondDeriv_L1_uniform` : for every compact `[a,b]` with `0 < a`,
`∃ C, 0 ≤ C ∧ ∀ L ∈ [a,b], ∫ |‖h_L″‖₁ ≤ C`. On a compact band this is exactly
what the per-level `cosTransform_sq_decay` (`C = ∫|deriv (deriv g)|`) needs to
be uniform: the arch integrand's `τ`-decay constant is then bounded across the
band, so Regime III's `marginT` is continuous / the far tail is `e^{L/2}`-order.

## Why the route is forced (rebuild-rule audit)

The two "obvious" routes are both blocked, decisively:

* Mathlib's `ContDiffBump` is an ABSTRACT base (`someContDiffBumpBase`) — it
  exposes `rIn`, `rOut`, `nonneg`, `le_one`, `contDiff`, but **no** `‖β′‖∞`,
  `‖β″‖∞`, monotonicity, or `∫|β′|` (shown: `loogle ContDiffBump`, `leansearch
  "ContDiffBump derivative bound"` — only `ContDiffBump.contDiff`). So the
  explicit `‖β″‖∞ · support` estimate cannot be produced.
* `IsWindow` requires `ContDiff ℝ ⊤` (C^∞). An explicit polynomial/spline
  cutoff is only finitely differentiable, so it can **never** be a window; and
  any genuine C^∞ bump lacks closed-form derivative bounds (the same wall).

Hence the only route respecting both constraints: **joint smoothness +
compact support + compactness** — no explicit constant, but a uniform `∃ C`,
which is all a compact band needs. Stands on Mathlib's
`ContDiffAt.contDiffBump` (the bump is `𝒞ⁿ` in ALL its arguments),
`continuousOn_integral_of_compact_support`, and `IsCompact.exists_isMaxOn`; the
corpus role here is the smoothness API, not an import.

## Structure

* Phase 1 — `second_partial_continuousOn`: for `H : ℝ×ℝ→ℝ` jointly `ContDiffAt
  ℝ 2` on `U`, the second `w`-partial `(L,w) ↦ (∂²_w H)(L,w)` is continuous
  there (two `fderiv`-comp identities).
* Phase 2 — the per-regime surrogates `Hlo` (`rIn=L/4`), `Hhi` (`rIn=L/2−3/20`):
  jointly `ContDiffAt ℝ 2` (via `ContDiffAt.contDiffBump`) and equal to
  `mirrorMode (exp L)` on their regimes (`bump_congr`: values depend only on
  `rIn`, `rOut`). The taper-width corner `min(L/4,3/20)` at `L=3/5` is why two
  linear regimes are needed.
* Phase 3 — `regime_bound` + the split at `3/5`: compact support of `h_L″` in
  `[−b/2,b/2]` ⟹ `L ↦ ∫|h_L″|` is continuous on `[a,b]` ⟹ a max floor.

Tier: Theorem-grade (composes Mathlib; `#print axioms` = the standard three,
no `sorryAx`, no project axiom). Sorry-free as of 2026-07-05.
-/

namespace RiemannHypothesis.BumpDev

open MeasureTheory RiemannHypothesis RiemannHypothesis.Payment

/-! ## Phase 1: generic second-w-partial continuity (pure Mathlib) -/

/-- The partial `w`-derivative of a jointly differentiable `H` is `fderiv H` on
the direction `(0,1)`. -/
theorem partial_w_deriv_at (H : ℝ × ℝ → ℝ) (L w : ℝ) (hH : DifferentiableAt ℝ H (L, w)) :
    deriv (fun w => H (L, w)) w = fderiv ℝ H (L, w) (0, 1) := by
  have hcurve : HasDerivAt (fun w : ℝ => (L, w)) ((0 : ℝ), (1 : ℝ)) w :=
    (hasDerivAt_const w L).prodMk (hasDerivAt_id w)
  exact (hH.hasFDerivAt.comp_hasDerivAt w hcurve).deriv

/-- The second partial `w`-derivative equals `fderiv²` on `(0,1),(0,1)`, from
`ContDiffAt ℝ 2` at the single point (local: uses the eventual differentiability
of `H` near the point). -/
theorem second_partial_w_local (H : ℝ × ℝ → ℝ) (L w : ℝ) (hH : ContDiffAt ℝ 2 H (L, w)) :
    deriv (deriv (fun w => H (L, w))) w
      = fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ H p (0, 1)) (L, w) (0, 1) := by
  set H₁ : ℝ × ℝ → ℝ := fun p => fderiv ℝ H p (0, 1) with hH1def
  have hdiff_ev : ∀ᶠ y in nhds (L, w), DifferentiableAt ℝ H y := by
    have : ∀ᶠ y in nhds (L, w), ContDiffAt ℝ 2 H y := hH.eventually (by norm_num)
    filter_upwards [this] with y hy using hy.differentiableAt (by norm_num)
  have hca : ContinuousAt (fun w' : ℝ => (L, w')) w :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hev : ∀ᶠ w' in nhds w, deriv (fun w => H (L, w)) w' = H₁ (L, w') := by
    have hpre : ∀ᶠ w' in nhds w, DifferentiableAt ℝ H (L, w') :=
      hca.preimage_mem_nhds hdiff_ev
    filter_upwards [hpre] with w' hw' using partial_w_deriv_at H L w' hw'
  have h1 : deriv (deriv (fun w => H (L, w))) w = deriv (fun w' => H₁ (L, w')) w :=
    Filter.EventuallyEq.deriv_eq hev
  rw [h1]
  have hH1diff : DifferentiableAt ℝ H₁ (L, w) := by
    have h1' : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ H p) (L, w) :=
      hH.fderiv_right (m := 1) (le_refl _)
    exact (h1'.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  exact partial_w_deriv_at H₁ L w hH1diff

/-- **Phase 1 output.** For `H` jointly `ContDiffAt ℝ 2` at every point above the
`L`-set `U`, the second `w`-partial is continuous on `U ×ˢ univ`. -/
theorem second_partial_continuousOn (H : ℝ × ℝ → ℝ) (U : Set ℝ)
    (hH : ∀ L ∈ U, ∀ w : ℝ, ContDiffAt ℝ 2 H (L, w)) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (fun w => H (p.1, w))) p.2)
      (U ×ˢ Set.univ) := by
  have hRHS_eq : Set.EqOn (fun p : ℝ × ℝ => deriv (deriv (fun w => H (p.1, w))) p.2)
      (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ H q (0, 1)) p (0, 1))
      (U ×ˢ Set.univ) := by
    intro p hp
    obtain ⟨hpU, -⟩ := hp
    exact second_partial_w_local H p.1 p.2 (by rw [Prod.mk.eta]; exact hH p.1 hpU p.2)
  refine ContinuousOn.congr ?_ hRHS_eq
  intro p hp
  obtain ⟨hpU, -⟩ := hp
  have hc : ContDiffAt ℝ 2 H p := by rw [← Prod.mk.eta (p := p)]; exact hH p.1 hpU p.2
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => fderiv ℝ H q (0, 1)) p :=
    (hc.fderiv_right (m := 1) (le_refl _)).clm_apply contDiffAt_const
  have h0 : ContDiffAt ℝ 0
      (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ H q (0, 1)) p (0, 1)) p :=
    (h1.fderiv_right (m := 0) (le_refl _)).clm_apply contDiffAt_const
  exact h0.continuousAt.continuousWithinAt

/-- If `f` vanishes on a neighbourhood of `w`, so does its second derivative. -/
theorem deriv_deriv_eq_zero_of_eventuallyEq_zero {f : ℝ → ℝ} {w : ℝ}
    (h : f =ᶠ[nhds w] 0) : deriv (deriv f) w = 0 := by
  have h' : ∀ᶠ x in nhds w, f x = 0 := h
  obtain ⟨t, htf, htopen, hwt⟩ := eventually_nhds_iff.mp h'
  have hderiv0 : ∀ x ∈ t, deriv f x = 0 := by
    intro x hx
    have hfx : f =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [htopen.mem_nhds hx] with y hy using htf y hy
    rw [Filter.EventuallyEq.deriv_eq hfx, deriv_const]
  have hderiv0ev : deriv f =ᶠ[nhds w] (fun _ => (0 : ℝ)) := by
    filter_upwards [htopen.mem_nhds hwt] with x hx using hderiv0 x hx
  rw [Filter.EventuallyEq.deriv_eq hderiv0ev, deriv_const]

/-! ## Phase 2: the per-regime surrogate bump families -/

/-- `ContDiffBump` values depend only on `rIn`, `rOut` (fixed centre). -/
theorem bump_congr {c : ℝ} (f g : ContDiffBump c) (hin : f.rIn = g.rIn)
    (hout : f.rOut = g.rOut) (x : ℝ) : f x = g x := by
  show f.toFun x = g.toFun x
  unfold ContDiffBump.toFun
  rw [hin, hout]

/-- Low-regime surrogate: `rIn = L/4`, `rOut = L/2` (matches `mirrorBump` when
`L ≤ 3/5`), clamped to a default off `L > 0` for totality. -/
noncomputable def bumpLo (L : ℝ) : SmoothTaper :=
  if h : 0 < L then ⟨L / 4, L / 2, by linarith, by linarith⟩
  else ⟨1, 2, by norm_num, by norm_num⟩

/-- High-regime surrogate: `rIn = L/2 − 3/20`, `rOut = L/2` (matches `mirrorBump`
when `L ≥ 3/5`), clamped off `L > 3/10` for totality. -/
noncomputable def bumpHi (L : ℝ) : SmoothTaper :=
  if h : 3 / 10 < L then ⟨L / 2 - 3 / 20, L / 2, by linarith, by linarith⟩
  else ⟨1, 2, by norm_num, by norm_num⟩

/-- The joint mirror family on the low regime: `cosh(w/2) · bumpLo L (w)`. -/
noncomputable def Hlo : ℝ × ℝ → ℝ := fun p => Real.cosh (p.2 / 2) * bumpLo p.1 p.2
/-- The joint mirror family on the high regime: `cosh(w/2) · bumpHi L (w)`. -/
noncomputable def Hhi : ℝ × ℝ → ℝ := fun p => Real.cosh (p.2 / 2) * bumpHi p.1 p.2

/-! ### joint smoothness (via `ContDiffAt.contDiffBump`) -/

theorem Hlo_contDiffAt (L w : ℝ) (hL : 0 < L) : ContDiffAt ℝ 2 Hlo (L, w) := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hmem : (L, w) ∈ {p : ℝ × ℝ | 0 < p.1} := hL
  have hrIn : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (bumpLo p.1).rIn) (L, w) := by
    apply ContDiffAt.congr_of_eventuallyEq (f := fun p : ℝ × ℝ => p.1 / 4)
    · exact contDiffAt_fst.div_const 4
    · filter_upwards [hopen.mem_nhds hmem] with p hp
      simp only [bumpLo, dif_pos hp]
  have hrOut : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (bumpLo p.1).rOut) (L, w) := by
    apply ContDiffAt.congr_of_eventuallyEq (f := fun p : ℝ × ℝ => p.1 / 2)
    · exact contDiffAt_fst.div_const 2
    · filter_upwards [hopen.mem_nhds hmem] with p hp
      simp only [bumpLo, dif_pos hp]
  have hbump : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => bumpLo p.1 p.2) (L, w) :=
    ContDiffAt.smoothTaper hrIn hrOut contDiffAt_snd
  have hcosh : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Real.cosh (p.2 / 2)) (L, w) :=
    (Real.contDiff_cosh.contDiffAt).comp _ (contDiffAt_snd.div_const 2)
  exact hcosh.mul hbump

theorem Hhi_contDiffAt (L w : ℝ) (hL : 3 / 10 < L) : ContDiffAt ℝ 2 Hhi (L, w) := by
  have hopen : IsOpen {p : ℝ × ℝ | 3 / 10 < p.1} := isOpen_lt continuous_const continuous_fst
  have hmem : (L, w) ∈ {p : ℝ × ℝ | 3 / 10 < p.1} := hL
  have hrIn : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (bumpHi p.1).rIn) (L, w) := by
    apply ContDiffAt.congr_of_eventuallyEq (f := fun p : ℝ × ℝ => p.1 / 2 - 3 / 20)
    · exact (contDiffAt_fst.div_const 2).sub contDiffAt_const
    · filter_upwards [hopen.mem_nhds hmem] with p hp
      simp only [bumpHi, dif_pos hp]
  have hrOut : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (bumpHi p.1).rOut) (L, w) := by
    apply ContDiffAt.congr_of_eventuallyEq (f := fun p : ℝ × ℝ => p.1 / 2)
    · exact contDiffAt_fst.div_const 2
    · filter_upwards [hopen.mem_nhds hmem] with p hp
      simp only [bumpHi, dif_pos hp]
  have hbump : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => bumpHi p.1 p.2) (L, w) :=
    ContDiffAt.smoothTaper hrIn hrOut contDiffAt_snd
  have hcosh : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Real.cosh (p.2 / 2)) (L, w) :=
    (Real.contDiff_cosh.contDiffAt).comp _ (contDiffAt_snd.div_const 2)
  exact hcosh.mul hbump

/-! ### agreement with `mirrorMode` on the regime -/

theorem bumpLo_eq_mirror (L : ℝ) (hL : 1 < Real.exp L) (hpos : 0 < L) (h35 : L ≤ 3 / 5) (w : ℝ) :
    bumpLo L w = mirrorBump (Real.exp L) hL w := by
  apply SmoothTaper.congr_radii
  · show (bumpLo L).rIn = (mirrorBump (Real.exp L) hL).rIn
    simp only [bumpLo, dif_pos hpos, mirrorBump]
    rw [Real.log_exp, min_eq_left (by linarith : L / 4 ≤ (3 / 20 : ℝ))]
    ring
  · show (bumpLo L).rOut = (mirrorBump (Real.exp L) hL).rOut
    simp only [bumpLo, dif_pos hpos, mirrorBump]
    rw [Real.log_exp]

theorem bumpHi_eq_mirror (L : ℝ) (hL : 1 < Real.exp L) (h35 : 3 / 5 ≤ L) (w : ℝ) :
    bumpHi L w = mirrorBump (Real.exp L) hL w := by
  have h310 : 3 / 10 < L := by linarith
  apply SmoothTaper.congr_radii
  · show (bumpHi L).rIn = (mirrorBump (Real.exp L) hL).rIn
    simp only [bumpHi, dif_pos h310, mirrorBump]
    rw [Real.log_exp, min_eq_right (by linarith : (3 / 20 : ℝ) ≤ L / 4)]
  · show (bumpHi L).rOut = (mirrorBump (Real.exp L) hL).rOut
    simp only [bumpHi, dif_pos h310, mirrorBump]
    rw [Real.log_exp]

theorem Hlo_agree (L : ℝ) (hL : 1 < Real.exp L) (hpos : 0 < L) (h35 : L ≤ 3 / 5) :
    (fun w => Hlo (L, w)) = mirrorMode (Real.exp L) hL := by
  funext w
  simp only [Hlo, mirrorMode]
  rw [bumpLo_eq_mirror L hL hpos h35 w]

theorem Hhi_agree (L : ℝ) (hL : 1 < Real.exp L) (h35 : 3 / 5 ≤ L) :
    (fun w => Hhi (L, w)) = mirrorMode (Real.exp L) hL := by
  funext w
  simp only [Hhi, mirrorMode]
  rw [bumpHi_eq_mirror L hL h35 w]

/-! ## Phase 3: the regime assembly and the deliverable -/

/-- The uniform bound on one regime `[a',b']`, from a jointly-`𝒞²` carrier `H`
that agrees with `mirrorMode` and is compactly supported in `w`. -/
theorem regime_bound (H : ℝ × ℝ → ℝ) (a' b' : ℝ) (U : Set ℝ)
    (hsub : Set.Icc a' b' ⊆ U)
    (hsmooth : ∀ L ∈ U, ∀ w : ℝ, ContDiffAt ℝ 2 H (L, w))
    (hsupp : ∀ L ∈ Set.Icc a' b', ∀ w : ℝ, b' / 2 < |w| →
        deriv (deriv (fun w => H (L, w))) w = 0)
    (hagree : ∀ L : ℝ, ∀ hL : 1 < Real.exp L, L ∈ Set.Icc a' b' →
        (fun w => H (L, w)) = mirrorMode (Real.exp L) hL) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, ∀ hL : 1 < Real.exp L, L ∈ Set.Icc a' b' →
      (∫ w, |deriv (deriv (mirrorMode (Real.exp L) hL)) w|) ≤ C := by
  set G : ℝ × ℝ → ℝ := fun p => |deriv (deriv (fun w => H (p.1, w))) p.2| with hGdef
  have hGcont : ContinuousOn G (Set.Icc a' b' ×ˢ Set.univ) :=
    ((second_partial_continuousOn H U hsmooth).abs).mono (Set.prod_mono hsub (le_refl _))
  have hGsupp : ∀ L ∈ Set.Icc a' b', ∀ w : ℝ,
      w ∉ Set.Icc (-b' / 2) (b' / 2) → G (L, w) = 0 := by
    intro L hL w hw
    simp only [hGdef, abs_eq_zero]
    apply hsupp L hL w
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · exact lt_of_lt_of_le (by linarith : b' / 2 < -w)
        ((le_abs_self (-w)).trans_eq (abs_neg w))
    · exact lt_of_lt_of_le h (le_abs_self w)
  have hΦcont : ContinuousOn (fun L => ∫ w, G (L, w)) (Set.Icc a' b') :=
    continuousOn_integral_of_compact_support (k := Set.Icc (-b' / 2) (b' / 2)) isCompact_Icc
      hGcont (fun L w hL hw => hGsupp L hL w hw)
  by_cases hab : a' ≤ b'
  · obtain ⟨L₀, hL₀, hmax⟩ := (isCompact_Icc (a := a') (b := b')).exists_isMaxOn
      (Set.nonempty_Icc.mpr hab) hΦcont
    refine ⟨∫ w, G (L₀, w), integral_nonneg (fun w => abs_nonneg _), ?_⟩
    intro L hL hLmem
    have heq : (∫ w, |deriv (deriv (mirrorMode (Real.exp L) hL)) w|) = ∫ w, G (L, w) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [hGdef]
      rw [hagree L hL hLmem]
    rw [heq]
    exact isMaxOn_iff.mp hmax L hLmem
  · exact ⟨0, le_refl 0,
      fun L hL hLmem => absurd (le_trans hLmem.1 hLmem.2) (not_le.mpr (not_le.mp hab))⟩

theorem Hlo_supp (b' : ℝ) (hb' : b' ≤ 3 / 5) (L : ℝ) (hLpos : 0 < L) (hLb : L ≤ b') (w : ℝ)
    (hw : b' / 2 < |w|) : deriv (deriv (fun w => Hlo (L, w))) w = 0 := by
  have hLexp : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hLpos
  have h35 : L ≤ 3 / 5 := le_trans hLb hb'
  rw [Hlo_agree L hLexp hLpos h35]
  apply deriv_deriv_eq_zero_of_eventuallyEq_zero
  have hLhalf : L / 2 < |w| := by linarith
  have hwin := isWindow_mirrorMode (Real.exp L) hLexp
  have hO : IsOpen {w' : ℝ | L / 2 < |w'|} := isOpen_lt continuous_const continuous_abs
  filter_upwards [hO.mem_nhds (show w ∈ _ from hLhalf)] with w' hw'
  show mirrorMode (Real.exp L) hLexp w' = 0
  exact hwin.support w' (by rw [Real.log_exp]; exact hw')

theorem Hhi_supp (a' b' : ℝ) (ha' : 3 / 5 ≤ a') (L : ℝ) (hLa : a' ≤ L) (hLb : L ≤ b') (w : ℝ)
    (hw : b' / 2 < |w|) : deriv (deriv (fun w => Hhi (L, w))) w = 0 := by
  have hLpos : 0 < L := by linarith
  have hLexp : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hLpos
  have h35 : 3 / 5 ≤ L := le_trans ha' hLa
  rw [Hhi_agree L hLexp h35]
  apply deriv_deriv_eq_zero_of_eventuallyEq_zero
  have hLhalf : L / 2 < |w| := by linarith
  have hwin := isWindow_mirrorMode (Real.exp L) hLexp
  have hO : IsOpen {w' : ℝ | L / 2 < |w'|} := isOpen_lt continuous_const continuous_abs
  filter_upwards [hO.mem_nhds (show w ∈ _ from hLhalf)] with w' hw'
  show mirrorMode (Real.exp L) hLexp w' = 0
  exact hwin.support w' (by rw [Real.log_exp]; exact hw')

/-- **The deliverable.** Uniform-in-`L` second-derivative L¹ bound for the mirror
family over any compact band `[a,b]`, `0 < a`: a single `C` bounds
`∫ |‖(mirrorMode (exp L))″‖₁` for every `L ∈ [a,b]`. This is the compact-band
input behind `PaymentCompact.marginT_continuousOn_Icc` and `ArchGrowth`'s far
tail — the taper-width corner at `L = 3/5` handled by two linear regimes. -/
theorem mirror_secondDeriv_L1_uniform (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, ∀ hL : 1 < Real.exp L, L ∈ Set.Icc a b →
      (∫ w, |deriv (deriv (mirrorMode (Real.exp L) hL)) w|) ≤ C := by
  rcases le_total b (3 / 5) with hb | hb
  · -- whole interval in the low regime
    exact regime_bound Hlo a b (Set.Ioi 0)
      (fun L hL => lt_of_lt_of_le ha hL.1)
      (fun L hLU w => Hlo_contDiffAt L w hLU)
      (fun L hLmem w hw => Hlo_supp b hb L (lt_of_lt_of_le ha hLmem.1) hLmem.2 w hw)
      (fun L hL hLmem => Hlo_agree L hL (lt_of_lt_of_le ha hLmem.1) (le_trans hLmem.2 hb))
  · rcases le_total a (3 / 5) with ha35 | ha35
    · -- straddle: split [a, 3/5] and [3/5, b]
      obtain ⟨Clo, hClo0, hClo⟩ := regime_bound Hlo a (3 / 5) (Set.Ioi 0)
        (fun L hL => lt_of_lt_of_le ha hL.1)
        (fun L hLU w => Hlo_contDiffAt L w hLU)
        (fun L hLmem w hw =>
          Hlo_supp (3 / 5) (le_refl _) L (lt_of_lt_of_le ha hLmem.1) hLmem.2 w hw)
        (fun L hL hLmem => Hlo_agree L hL (lt_of_lt_of_le ha hLmem.1) hLmem.2)
      obtain ⟨Chi, hChi0, hChi⟩ := regime_bound Hhi (3 / 5) b (Set.Ioi (3 / 10))
        (fun L hL => lt_of_lt_of_le (by norm_num) hL.1)
        (fun L hLU w => Hhi_contDiffAt L w hLU)
        (fun L hLmem w hw => Hhi_supp (3 / 5) b (le_refl _) L hLmem.1 hLmem.2 w hw)
        (fun L hL hLmem => Hhi_agree L hL hLmem.1)
      refine ⟨max Clo Chi, le_trans hClo0 (le_max_left _ _), fun L hL hLmem => ?_⟩
      rcases le_total L (3 / 5) with hL35 | hL35
      · exact le_trans (hClo L hL ⟨hLmem.1, hL35⟩) (le_max_left _ _)
      · exact le_trans (hChi L hL ⟨hL35, hLmem.2⟩) (le_max_right _ _)
    · -- whole interval in the high regime
      exact regime_bound Hhi a b (Set.Ioi (3 / 10))
        (fun L hL => lt_of_lt_of_le
          (lt_of_lt_of_le (by norm_num : (3 : ℝ) / 10 < 3 / 5) ha35) hL.1)
        (fun L hLU w => Hhi_contDiffAt L w hLU)
        (fun L hLmem w hw => Hhi_supp a b ha35 L hLmem.1 hLmem.2 w hw)
        (fun L hL hLmem => Hhi_agree L hL (le_trans ha35 hLmem.1))

end RiemannHypothesis.BumpDev
