import RiemannHypothesis.ArchIntegrability
import RiemannHypothesis.Door

/-!
# The Certificate — Phase B (drafted skeleton on the LP prototype)

The expansion's additive prototype is `CohnElkies/LPBound.lean`
(read whole 2026-07-04): `calc_steps_part1` runs configuration → Poisson
→ swap-sums → `Σ_m 𝓕f(m).re · |A_m|²` (nonneg weights × sector squares),
and `calc_steps_part2` splits the `m = 0` pole term exactly as our
Payment does — `|A₀|² = N²`, the rank-one square, "the pole pays."

The ζ-transposition, chain-positioned: for `W` the dual side is the
τ-integral. The FAR band (`τ > τ₀`, kernel ≥ 0) is manifestly diagonal —
squares with nonneg weights. The difficulty concentrates in the
NEAR-BAND/POLE/COMB block — receipt 92's one 2-plane — whose
positive-semidefiniteness is the balance identity + the measured
threshold (the ledger's payment program). This file drafts that split:
two pieces fillable now, two sockets with named programs.
-/

namespace RiemannHypothesis.Certificate

open MeasureTheory RiemannHypothesis TheProof

/-- The near block: the pole square, the near-band integral (where the
kernel is negative), and the comb — receipt 92's 2-plane, the piece the
pole must pay. -/
noncomputable def nearBlock (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2
    + (1 / Real.pi) * (∫ τ in Set.Ioc (0 : ℝ) TheProof.τ₀, cosTransform g τ ^ 2 * archKernel τ)
    - 2 * primeComb x g

/-- The far piece: the band where the archimedean kernel is nonnegative —
the manifestly diagonal part (weights `k(τ) ≥ 0`, sectors `ĝ(τ)`). -/
noncomputable def farPiece (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * (∫ τ in Set.Ioi TheProof.τ₀, cosTransform g τ ^ 2 * archKernel τ)

/-- **B1a (socket — the band-split equality).** `W = nearBlock + farPiece`:
the τ-integral splits at τ₀ (additivity over `Ioi 0 = Ioc 0 τ₀ ∪ Ioi τ₀`,
integrability per band from the window's compact support + the kernel's
continuity — the Payment module's assembly internals, restated as an
equality). -/
lemma weilForm_eq_nearBlock_add_farPiece {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) :
    weilForm x g = nearBlock x g + farPiece g := by
  have hint := TheProof.arch_integrable x hx g hg
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = (∫ τ in Set.Ioc (0 : ℝ) TheProof.τ₀, cosTransform g τ ^ 2 * archKernel τ)
        + ∫ τ in Set.Ioi TheProof.τ₀, cosTransform g τ ^ 2 * archKernel τ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi TheProof.τ₀_pos.le]
    exact MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun τ h1 h2 => absurd h2 (not_lt.mpr h1.2))
      measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set fun τ hτ => lt_trans TheProof.τ₀_pos hτ)
  unfold weilForm nearBlock farPiece
  rw [hsplit]
  ring

/-- **B1b (socket — the far piece is a nonnegative form).** Pointwise
`ĝ(τ)² · k(τ) ≥ 0` on the far band (`archKernel_nonneg_of_τ₀_le`, the
τ₀ package) integrates to `farPiece ≥ 0`. -/
lemma farPiece_nonneg (g : ℝ → ℝ) : 0 ≤ farPiece g := by
  unfold farPiece
  refine mul_nonneg (by positivity) ?_
  exact RiemannHypothesis.Payment.farBand_nonneg g TheProof.τ₀_pos.le TheProof.τ₀_root
    RiemannHypothesis.ArchKernel.archKernel_strictMonoOn

/-- **B1c — REFUTED AS STATED (caught 2026-07-04, same day it was
drafted, by the record's own falsification witness).** Receipt 165: at
L = 12 the fired witness has `2·comb − 2·pole² − near = +4.81` while
`W = +4.33` — i.e. `nearBlock = −4.81 < 0` and the FAR band paid the
difference (+9.14). A ∀-window near/far split with each piece
separately nonnegative is FALSE; this socket restated the refuted
∀-payment in new clothes. The LP prototype's `𝓕f ≥ 0` holds everywhere
(no negative band) — our near-band negativity is exactly what makes the
ζ-case not a rote transposition. KEPT (additive rule) as the recorded
dead end; `stability_of_nearBlock` below remains a TRUE theorem whose
hypothesis this witness shows unsatisfiable. The live route stays the
certificate with BAND-MIXING sectors (the metric design; receipt 92's
2-plane lives in the full form, not the near block alone). -/
lemma nearBlock_nonneg {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) :
    0 ≤ nearBlock x g := by
  sorry

/-- **B1d (the assembly, fillable once a–c land): Stability from the
pieces** — the split plus the two nonnegativities give `W ≥ 0` directly;
`stability_of_certificate`'s hypothesis then discharges through the
trivial two-sector certificate (near-block leg + far-band leg). -/
theorem stability_of_pieces
    (hsplit : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, (hg : IsWindow x g) →
      weilForm x g = nearBlock x g + farPiece g)
    (hnear : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ nearBlock x g)
    (hfar : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ farPiece g) :
    StabilityHypothesis := by
  intro x hx g hg
  have h := hsplit x hx g hg
  have h1 := hnear x hx g hg
  have h2 := hfar x hx g hg
  unfold weilForm at *
  linarith [h, h1, h2]

/-- **The funnel, composed and PROVED: Stability from the one remaining
inequality.** With the split (B1a) and the far piece (B1b) kernel-proved,
the entire Stability Hypothesis — hence RH through the Weil citation —
reduces to `nearBlock_nonneg`: the pole square pays the negative band
and the comb. THE payment, as a single named input. -/
theorem stability_of_nearBlock
    (hnear : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ nearBlock x g) :
    StabilityHypothesis :=
  stability_of_pieces
    (fun x hx g hg => weilForm_eq_nearBlock_add_farPiece hx hg)
    hnear
    (fun x _ g _ => farPiece_nonneg g)

end RiemannHypothesis.Certificate
