import OAI.Bridge.HalfChain
import OAI.Bridge.MotiveHecke

/-!
# OpenAI's chain at θ = ½ with the Euler clause through the motive (2026-10-23)

At θ = ½, OpenAI's contract asks `‖H − 1‖ ≤ ½` on `Re s > ½` for the probe's correction `H = sourceCorrection`. That is
false (`EulerHalf.strict_clause_fails`), and in `Bridge/HalfChain` it surfaces as the two Euler-region leaves
`unramifiedClosed_open_region_bound_half` and `open_region_denominators_half`. The Bridge already has the replacement:
`MotiveEuler.UniformCommonProbeMotive θ c` (`‖H − 1‖ ≤ ½` only on `Re s > 41999/48000`, where OpenAI proves it;
`H` analytic on `Re s > θ` and nonzero at the zeros of `L(η)`), with `H = probeCorrection S η L` built from the
motive's continuation (`MotiveSpine`, `MotiveHecke`).

* **`uniformCommonProbeMotive_of_chosen_half`**: OpenAI's chosen data at θ = ½ (`Bridge/HalfChain`) fill the motive
  contract at `(½, −11/16)`. The high side is `fixed_high_bound_half` and the low side is OpenAI's own
  `SourceData_half.probe_low` at `Z^{θ+c} = Z^{−3/16}` (its failing steps are named inputs inside the copied low side). The correction is `probeCorrection F.S η L`. Its bound above `41999/48000` is
  OpenAI's own `actual_source_analytic`, and it is nonzero at the zeros by the motive clause, which is
  `NoCommonZeroAt (½)` (`motiveClauseAt_iff`).
* **`riemannHypothesis_half_motive`**: Mathlib's `RiemannHypothesis` from `NoCommonZeroAt (½)`, without the
  Euler-region leaves.
-/

namespace OAI

noncomputable section
open Filter Asymptotics
open scoped Classical

namespace Bridge.HalfChainMotive
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeSignal SevenEighths.ProbeFinalAssembly
open Bridge.MotiveEuler Bridge.MotiveSpine Bridge.MotiveHecke Bridge.EulerHalf

/-- The copy's source exclusions are OpenAI's (its tail budget is OpenAI's `globalPrimeDefectBound`). -/
theorem sourceExclusions_of_half {S : Finset (Ideal ActualEisensteinCubic.O)}
    (h : ProbePhysical.SourceExclusions_half S) : ProbePhysical.SourceExclusions S :=
  ⟨h.prime, h.bad, ⟨h.tail.norm_four, by
    simpa only [ProbePhysical.globalPrimeDefectBound_half, ProbePhysical.globalPrimeDefectBound] using h.tail.small⟩⟩

/-- **OpenAI's chosen data at θ = ½ fill the motive contract at `(½, −11/16)`.** -/
theorem uniformCommonProbeMotive_of_chosen_half (hmom : ChosenMomentInput_half)
    (hM : NoCommonZeroAt (1 / 2)) : UniformCommonProbeMotive (1 / 2) (-11 / 16) := by
  intro hβ
  obtain ⟨D, F, counts, J, hJ, hmom⟩ := hmom hβ
  obtain ⟨τ, hτ, hτd, hτcost, hτt, hτ2, hτeps, hsource⟩ := chosen_data_height_half D F counts J hJ hmom
  obtain ⟨C, hC, hhigh⟩ := fixed_high_bound_half
    (DescentBMotive.beta_le_descB_of (DescentBMotive.noCommonZero_descB_of_half hM)) hβ D F counts τ hτ hτd hτcost hτt
    hτ2 hτeps
  let loss := (HeckeZeroSupremum.beta - 1 / 2) / 2
  have hloss : 0 < loss := by dsimp [loss]; linarith
  have hlossgap : loss < HeckeZeroSupremum.beta - 1 / 2 := by dsimp [loss]; linarith
  refine ⟨loss, D.sigma, hloss, hlossgap, D.sigma_pos, ?_⟩
  intro η hp
  have hS : NormFour F.S := F.exclusions.tail.norm_four
  obtain ⟨L, hL, hLz⟩ := (motiveClauseAt_iff le_rfl F.S).mpr hM η hp
  obtain ⟨hmask, -, hb⟩ := ProbeFinalAssembly.actual_source_analytic F.S (sourceExclusions_of_half F.exclusions) η
  have hzero : ∀ s : ℂ, 1 / 2 < s.re → LFunction η s = 0 → probeCorrection F.S η L s ≠ 0 := by
    intro s hs hz
    rw [probeCorrection_ne_zero_iff hS hs]
    rcases le_or_gt s.re (2 / 3) with h23 | h23
    · exact hLz s hs h23 hz
    · rw [hL.2 s h23]
      exact motiveProduct_ne_zero hS η h23
  refine ⟨η.excludePrimes F.S F.exclusions.prime, probeCorrection F.S η L, F.probe η, hmask,
    probeCorrection_analyticAt le_rfl hS hL, ?_, hzero, ?_, ?_⟩
  · intro s hs
    rw [probeCorrection_eqAt hS hL (by linarith)]
    exact hb s hs
  · have h := F.probe_low loss hloss η
    have he : (1 / 2 : ℝ) + -11 / 16 + loss = -3 / 16 + loss := by ring
    rw [he]
    exact h
  · have hsig : signal (η.excludePrimes F.S F.exclusions.prime) (probeCorrection F.S η L) (-11 / 16) =
        signal (η.excludePrimes F.S F.exclusions.prime) (PrincipalSignalComparison.sourceCorrection η F.S)
          (-11 / 16) :=
      signal_congr _ (fun s hs => probeCorrection_eqAt hS hL (by rw [hs]; norm_num)) _
    rw [hsig]
    obtain ⟨Ct, hCt, hhigh⟩ := hhigh η
    obtain ⟨Cm, hCm, hsource⟩ := hsource η
    have he : HeckeZeroSupremum.beta + -11 / 16 - D.sigma = HeckeZeroSupremum.beta - 11 / 16 - D.sigma := by ring
    rw [he]
    apply isBigO_rpow_of_eventual_norm_bound
    refine ⟨Ct + C * Cm * (η.modulus.absNorm : ℝ) ^ (2 * D.eps), by positivity, ?_⟩
    filter_upwards [hhigh, hsource] with Z hh hs
    exact hh Cm hCm.le hs

/-- **`ζ ≠ 0` on `Re s > ½`** from OpenAI's chain at θ = ½, with the Euler clause through the motive. -/
theorem zeta_ne_zero_half_motive (hM : NoCommonZeroAt (1 / 2)) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_probe_motive le_rfl (by norm_num)
    (uniformCommonProbeMotive_of_chosen_half
      (ProbeFinalAssemblyCertifiedBands.chosen_moments_of_certified_half
        ProbeFinalAssemblyUnconditional.detector_certified_bands_half) hM) s hs

/-- **Mathlib's `RiemannHypothesis`** from OpenAI's chain at θ = ½ and `NoCommonZeroAt (½)`. -/
theorem riemannHypothesis_half_motive (hM : NoCommonZeroAt (1 / 2)) : RiemannHypothesis :=
  CMTower.riemannHypothesis_of_zeta_ne_zero (zeta_ne_zero_half_motive hM)

end Bridge.HalfChainMotive

end

end OAI

#print axioms OAI.Bridge.HalfChainMotive.riemannHypothesis_half_motive
