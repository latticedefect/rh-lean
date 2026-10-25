import RiemannHypothesis.EnvelopeDecomposition
import RiemannHypothesis.BumpWire

/-!
# PROBE: Regime III compact-interval reduction — DeltaDivQLowerBound's shape

Transcribes `SpherePacking/.../SubLeadingBounds/DeltaDivQLowerBound.lean`
(`exists_lower_bound_norm_resToImagAxis_Ici_one`, the three-move floor:
tendsto-at-∞ + compact-continuous-nonzero floor + glue) onto the payment
margin `mirrorMargin'` / its unconditional carrier `marginT`.

Mapping of DeltaDivQLowerBound → here:
* their `F.resToImagAxis : ℝ → ℂ` (unconditional in `t`)  →  our `marginT : ℝ → ℝ`
  (unconditional in `L`; hides `mirrorMargin'`'s `hx : 1 < exp L` behind a `dif`).
* their compact move (IsCompact.range → closedBall → 1/M' floor, via the
  *inverse-norm* bound because they only have NON-VANISHING) → our compact move
  is SIMPLER: we have POSITIVITY, so `IsCompact.exists_forall_le` (an `IsMinOn`
  witness) gives the floor `c = f(minimizer)` directly.
* their `hLarge` (tendsto ⟹ eventually ‖·-1‖<½ ⟹ ½-floor for t ≥ A) → our
  eventually-form beyond `b` is supplied by `envelope_floor` (already proved).
* their global `⟨min (1/M') (1/2), …⟩; rcases le_total t A` glue → our
  `floor_Ici_of_floor_Icc_and_eventually` (verbatim `min` + `le_total` split).
-/

namespace RiemannHypothesis.PaymentRegimes

open MeasureTheory RiemannHypothesis RiemannHypothesis.Payment
open RiemannHypothesis.PaymentEnvelope RiemannHypothesis.EnvelopeDecomposition

/-! ## Deliverable (i): the compact-floor extraction (PROVED, pure Mathlib) -/

/-- **PROVED (pure Mathlib).** Continuous + pointwise-positive on a nonempty
compact ⟹ a uniform positive floor. This is the DeltaDivQLowerBound compact
move, but with POSITIVITY in hand we take the minimum directly
(`IsCompact.exists_forall_le`) instead of bounding an inverse norm. -/
theorem exists_floor_of_continuousOn_pos {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsCompact s) (hne : s.Nonempty) (hcont : ContinuousOn f s)
    (hpos : ∀ x ∈ s, 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ s, c ≤ f x := by
  obtain ⟨x₀, hx₀s, hx₀min⟩ := hs.exists_isMinOn hne hcont
  exact ⟨f x₀, hpos x₀ hx₀s, isMinOn_iff.mp hx₀min⟩

/-- **The named skeleton, PROVED.** On a compact interval `[a,b]`, continuity of
the margin carrier `f` plus the finitely-checkable positivity certificate
(here in its cleanest sufficient form: pointwise positivity on `[a,b]`) yields a
uniform positive floor. This is Regime III's compact-interval reduction. -/
theorem margin_pos_on_compact_of_continuity_and_certificates
    (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hcert : ∀ L ∈ Set.Icc a b, 0 < f L) :
    ∃ c : ℝ, 0 < c ∧ ∀ L ∈ Set.Icc a b, c ≤ f L :=
  exists_floor_of_continuousOn_pos isCompact_Icc (Set.nonempty_Icc.mpr hab) hcont hcert

/-! ## Deliverable (ii): continuity of the margin in `L`, STATED -/

/-- **STUCK (dependent-type plumbing).** The margin carrier is continuous on any
compact `[a,b]` above the window threshold (`0 < a` forces `exp L > 1`, so
`marginT L = mirrorMargin' L hx` there). The analytic content — continuity of
`weilForm (exp L) (mirrorMode …)` in `L` — is not yet in-tree, so this is the
one sorried input the named skeleton consumes for `hcont`. -/
lemma marginT_continuousOn_Icc (a b : ℝ) (ha : 0 < a) :
    ContinuousOn marginT (Set.Icc a b) :=
  BumpWire.marginT_continuousOn_Icc a b ha

/-! ## Deliverable (iii): the wire — [a,b] floor + eventually beyond ⟹ [a,∞) -/

/-- **PROVED glue** (DeltaDivQLowerBound's final move, verbatim shape). A floor on
the compact `[a,b]` and an eventual floor beyond `b` combine to a floor on the
ray `[a,∞)`, via `min` of the two constants and a `le_total` split at `b`. -/
theorem floor_Ici_of_floor_Icc_and_eventually
    (f : ℝ → ℝ) (a b : ℝ)
    (hIcc : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ L ∈ Set.Icc a b, c₁ ≤ f L)
    (hEv : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ L : ℝ, b ≤ L → c₂ ≤ f L) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, a ≤ L → c ≤ f L := by
  obtain ⟨c₁, hc₁, h₁⟩ := hIcc
  obtain ⟨c₂, hc₂, h₂⟩ := hEv
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun L hL => ?_⟩
  rcases le_total L b with hLb | hbL
  · exact le_trans (min_le_left _ _) (h₁ L ⟨hL, hLb⟩)
  · exact le_trans (min_le_right _ _) (h₂ L hbL)

/-- **PROVED concrete wire.** Assemble the [a,∞) floor for the unconditional
carrier `marginT` from: (a) a Regime III compact floor on `[a, b]`, and
(b) `envelope_floor`'s eventual floor beyond `b`. The eventual half needs the
`mirrorMargin' L hx = marginT L` bridge (`marginT_eq`) for `L` past the
`envelope_floor` threshold (where `exp L > 1`). We take `b = L₀` from
`envelope_floor` (assumed `≥ a`), covering the middle band with Regime III and
the tail with the envelope. -/
theorem marginT_floor_Ici_of_middle
    (a : ℝ) (ha : 0 < a)
    (hmid : ∀ b : ℝ, a ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ L ∈ Set.Icc a b, c ≤ marginT L) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, a ≤ L → c ≤ marginT L := by
  obtain ⟨L₀, c₂, hc₂, hfloor⟩ := EnvelopeDecomposition.envelope_floor
  -- push the threshold up to be ≥ a so `[a, b]` is a genuine compact middle band
  set b : ℝ := max a L₀ with hb
  have hab : a ≤ b := le_max_left _ _
  have hL₀b : L₀ ≤ b := le_max_right _ _
  -- the eventual floor beyond b, transported to `marginT`
  have hEv : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ L : ℝ, b ≤ L → c₂ ≤ marginT L := by
    refine ⟨c₂, hc₂, fun L hL => ?_⟩
    have hL₀ : L₀ ≤ L := le_trans hL₀b hL
    have hLpos : 0 < L := lt_of_lt_of_le ha (le_trans hab hL)
    have hx : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hLpos
    have := hfloor L hL₀ hx
    rwa [← marginT_eq L hx] at this
  exact floor_Ici_of_floor_Icc_and_eventually marginT a b (hmid b hab) hEv

end RiemannHypothesis.PaymentRegimes
