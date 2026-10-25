import OAI.NumberTheory.DirichletL.Continuation

/-!
# OAI.Bridge.Socket — OpenAI's continuation criterion with the boundary as a parameter

OpenAI fixes the boundary at `7/8` in `SevenEighths.Continuation.nonzero_of_common_signal` and in
`SevenEighths.Supremum`. Here the boundary is a parameter `θ`, so a probe from any source can be
tested against any boundary. `nonzero_of_common_signal_seven_eighths` checks that OpenAI's
criterion is the case `θ = 7/8`. Meeting the hypotheses of `nonzero_of_common_signal_at` for every
`θ > 1/2` pins the supremum of the real parts at `1/2` (`sSup_le_half_of_forall`).
-/

namespace OAI.Bridge.Socket

noncomputable section
open Filter Asymptotics MeasureTheory
open SevenEighths.Continuation SevenEighths.Supremum

/-- The continuation margin at boundary `θ` (OpenAI's `continuationMargin` is `θ = 7/8`). -/
def margin (θ β ω σ : ℝ) : ℝ := min (β - θ - ω) σ

theorem margin_seven_eighths (β ω σ : ℝ) : margin (41999/48000) β ω σ = continuationMargin β ω σ :=
  rfl

theorem margin_pos {θ β ω σ : ℝ} (hω : ω < β - θ) (hσ : 0 < σ) : 0 < margin θ β ω σ :=
  lt_min (sub_pos.mpr hω) hσ

theorem margin_le_gap (θ β ω σ : ℝ) : margin θ β ω σ ≤ β - θ - ω :=
  min_le_left _ _

theorem boundary_gt {θ β ω σ : ℝ} (hω : 0 < ω) : θ < β - margin θ β ω σ := by
  have h := margin_le_gap θ β ω σ
  linarith

theorem max_exponents (θ β ω σ c : ℝ) :
    max (θ + c + ω) (β + c - σ) = β + c - margin θ β ω σ := by
  unfold margin
  rcases le_total (β - θ - ω) σ with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h, max_eq_right (by linarith)]

/-- **The socket.** OpenAI's continuation criterion at boundary `θ`: a probe `J` with
`J = O(x^{θ+c+ω})`, a signal `f` with `J − f = O(x^{β+c−σ})`, an Euler correction `H` within `1/2`
of `1` on `Re s > θ`, and the regularized Mellin identity force `L ρ ≠ 0` left of `β`. -/
theorem nonzero_of_common_signal_at (θ β ω σ c : ℝ) (hω : 0 < ω)
    (L Lregular R H : ℂ → ℂ) (J f : ℝ → ℂ)
    (hL : AnalyticOnNhd ℂ Lregular {s : ℂ | β - margin θ β ω σ < s.re})
    (hR : AnalyticOnNhd ℂ R {s : ℂ | β - margin θ β ω σ < s.re})
    (hH : AnalyticOnNhd ℂ H {s : ℂ | θ < s.re})
    (hcontract : ∀ s : ℂ, θ < s.re → ‖H s - 1‖ ≤ (1 / 2 : ℝ))
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (hzero : RapidDecayAtZero f)
    (hJ : J =O[atTop] (fun x : ℝ => x ^ (θ + c + ω)))
    (herror : (fun x => J x - f x) =O[atTop] (fun x : ℝ => x ^ (β + c - σ)))
    (heq : ∀ s : ℂ, max (β - margin θ β ω σ) 1 < s.re →
      Lregular s * signalMellin f c s = R s * gaussianMultiplier H s)
    {ρ : ℂ} (hρ : β - margin θ β ω σ < ρ.re)
    (hregular : Lregular ρ = R ρ * L ρ) (hRρ : R ρ ≠ 0) : L ρ ≠ 0 := by
  have hboundary : θ < β - margin θ β ω σ := boundary_gt hω
  have hH' : AnalyticOnNhd ℂ H {s : ℂ | β - margin θ β ω σ < s.re} :=
    hH.mono (fun s hs => lt_trans hboundary hs)
  have htop : f =O[atTop] (fun x : ℝ => x ^ ((β - margin θ β ω σ) + c)) := by
    have h := common_signal_bound J f (θ + c + ω) (β + c - σ) hJ herror
    rw [max_exponents θ β ω σ c] at h
    have hexp : (β - margin θ β ω σ) + c = β + c - margin θ β ω σ := by ring
    simpa only [hexp] using h
  exact nonzero_of_regularized_signal _ 1 c L Lregular R (gaussianMultiplier H) f
    hL hR (gaussianMultiplier_analytic hH') hlocal htop hzero heq hρ hregular
    hRρ (gaussianMultiplier_ne_zero (hcontract ρ (lt_trans hboundary hρ)))

/-- OpenAI's `nonzero_of_common_signal`, with its exact hypotheses, is the socket at `θ = 7/8`. -/
theorem nonzero_of_common_signal_seven_eighths (β ω σ c : ℝ) (hω : 0 < ω)
    (L Lregular R H : ℂ → ℂ) (J f : ℝ → ℂ)
    (hL : AnalyticOnNhd ℂ Lregular {s : ℂ | β - continuationMargin β ω σ < s.re})
    (hR : AnalyticOnNhd ℂ R {s : ℂ | β - continuationMargin β ω σ < s.re})
    (hH : AnalyticOnNhd ℂ H {s : ℂ | 41999/48000 < s.re})
    (hcontract : ∀ s : ℂ, 41999/48000 < s.re → ‖H s - 1‖ ≤ (1 / 2 : ℝ))
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (hzero : RapidDecayAtZero f)
    (hJ : J =O[atTop] (fun x : ℝ => x ^ (41999/48000 + c + ω)))
    (herror : (fun x => J x - f x) =O[atTop] (fun x : ℝ => x ^ (β + c - σ)))
    (heq : ∀ s : ℂ, max (β - continuationMargin β ω σ) 1 < s.re →
      Lregular s * signalMellin f c s = R s * gaussianMultiplier H s)
    {ρ : ℂ} (hρ : β - continuationMargin β ω σ < ρ.re)
    (hregular : Lregular ρ = R ρ * L ρ) (hRρ : R ρ ≠ 0) : L ρ ≠ 0 :=
  nonzero_of_common_signal_at (41999/48000) β ω σ c hω L Lregular R H J f hL hR hH hcontract
    hlocal hzero hJ herror heq hρ hregular hRρ

/-- OpenAI's sentinel supremum argument at boundary `θ ≥ 1/2`. -/
theorem sSup_le_of_uniform_margin {θ : ℝ} {S : Set ℝ} (hθ : 1 / 2 ≤ θ)
    (hbounded : BddAbove (insert (1 / 2 : ℝ) S))
    (hbound : θ < sSup (insert (1 / 2 : ℝ) S) →
      ∃ ω σ : ℝ, 0 < ω ∧ ω < sSup (insert (1 / 2 : ℝ) S) - θ ∧ 0 < σ ∧
        ∀ x ∈ S, x ≤ sSup (insert (1 / 2 : ℝ) S) -
          margin θ (sSup (insert (1 / 2 : ℝ) S)) ω σ) :
    sSup (insert (1 / 2 : ℝ) S) ≤ θ := by
  by_contra h
  obtain ⟨ω, σ, hω0, hω, hσ, hbound⟩ := hbound (lt_of_not_ge h)
  have hε := margin_pos hω hσ
  have hboundary : θ < sSup (insert (1 / 2 : ℝ) S) -
      margin θ (sSup (insert (1 / 2 : ℝ) S)) ω σ := boundary_gt hω0
  have hsentinel : (1 / 2 : ℝ) ≤ sSup (insert (1 / 2 : ℝ) S) -
      margin θ (sSup (insert (1 / 2 : ℝ) S)) ω σ := by
    linarith
  obtain ⟨x, hx, hlt⟩ := exists_gt_supremum_sub_of_insert hbounded hε hsentinel
  exact (not_lt_of_ge (hbound x hx)) hlt

/-- The socket met at every boundary above `1/2` pins the supremum at `1/2`. -/
theorem sSup_le_half_of_forall {S : Set ℝ}
    (h : ∀ θ : ℝ, 1 / 2 < θ → sSup (insert (1 / 2 : ℝ) S) ≤ θ) :
    sSup (insert (1 / 2 : ℝ) S) ≤ 1 / 2 := by
  by_contra hc
  have hlt : (1 / 2 : ℝ) < sSup (insert (1 / 2 : ℝ) S) := lt_of_not_ge hc
  have hmid := h ((sSup (insert (1 / 2 : ℝ) S) + 1 / 2) / 2) (by linarith)
  linarith

end

end OAI.Bridge.Socket
