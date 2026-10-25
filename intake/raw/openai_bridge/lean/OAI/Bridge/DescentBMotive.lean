import OAI.Bridge.DescentB.Detector.FinalAssemblyUnconditional
import OAI.Bridge.MotiveHecke

/-!
# The descent, step B: OpenAI's chain at θ = 30001/48000 (2026-10-23)

`Bridge/DescentB/` is OpenAI's chain at the boundary `θ_B = 30001/48000` (`scripts/gen_half.py`, config
`descB_patches`). The Δ range of OpenAI's row counts, `Δ = β − θ_B ≤ 6001/48000`, is step A's
`DescentAMotive.beta_le_descB : β ≤ 36002/48000`. The Euler clause goes through the motive. Below `2/3` the motive
clause is `NoCommonZeroAt θ_B` (`motiveClauseAt_iff`), named here as `noCommonZero_descB`; `NoCommonZeroAt (½)` implies it.

* `uniformCommonProbeMotive_of_chosen_descB`: OpenAI's chosen data at `θ_B` fill the motive contract.
* **`beta_le_descB`**: `β ≤ 30001/48000`. The chain at ½ uses it for its Δ range.
-/

namespace OAI

noncomputable section
open Filter Asymptotics
open scoped Classical

namespace Bridge.DescentBMotive
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeSignal SevenEighths.ProbeFinalAssembly
open Bridge.MotiveEuler Bridge.MotiveSpine Bridge.MotiveHecke Bridge.EulerHalf

/-- The copy's source exclusions are OpenAI's (its tail budget is OpenAI's `globalPrimeDefectBound`). -/
theorem sourceExclusions_of_descB {S : Finset (Ideal ActualEisensteinCubic.O)}
    (h : ProbePhysical.SourceExclusions_descB S) : ProbePhysical.SourceExclusions S :=
  ⟨h.prime, h.bad, ⟨h.tail.norm_four, by
    simpa only [ProbePhysical.globalPrimeDefectBound_descB, ProbePhysical.globalPrimeDefectBound] using h.tail.small⟩⟩

/-- **Open input: no common zero on `30001/48000 < Re s ≤ 2/3`** (`MotiveHecke.NoCommonZeroAt`), the motive clause at
step B. It follows from `NoCommonZeroAt (½)`, the open input of the chain at ½. -/
theorem noCommonZero_descB : NoCommonZeroAt (30001 / 48000) := by
  sorry

/-- `NoCommonZeroAt` is monotone: a smaller boundary leaves a larger band. -/
theorem noCommonZeroAt_mono {θ θ' : ℝ} (h : NoCommonZeroAt θ) (hθ : θ ≤ θ') : NoCommonZeroAt θ' :=
  fun η hp s hs h23 hz => h η hp s (lt_of_le_of_lt hθ hs) h23 hz

/-- Step B's motive clause from the chain's own input `NoCommonZeroAt (½)`. -/
theorem noCommonZero_descB_of_half (hM : NoCommonZeroAt (1 / 2)) : NoCommonZeroAt (30001 / 48000) :=
  noCommonZeroAt_mono hM (by norm_num)

theorem uniformCommonProbeMotive_of_chosen_descB (hmom : ChosenMomentInput_descB)
    (hM : NoCommonZeroAt (30001 / 48000)) :
    UniformCommonProbeMotive (30001 / 48000) (-11 / 16) := by
  intro hβ
  obtain ⟨D, F, counts, J, hJ, hmom⟩ := hmom hβ
  obtain ⟨τ, hτ, hτd, hτcost, hτt, hτ2, hτeps, hsource⟩ := chosen_data_height_descB D F counts J hJ hmom
  obtain ⟨C, hC, hhigh⟩ := fixed_high_bound_descB hβ D F counts τ hτ hτd hτcost hτt hτ2 hτeps
  let loss := (HeckeZeroSupremum.beta - 30001 / 48000) / 2
  have hloss : 0 < loss := by dsimp [loss]; linarith
  have hlossgap : loss < HeckeZeroSupremum.beta - 30001 / 48000 := by dsimp [loss]; linarith
  refine ⟨loss, D.sigma, hloss, hlossgap, D.sigma_pos, ?_⟩
  intro η hp
  have hS : NormFour F.S := F.exclusions.tail.norm_four
  obtain ⟨L, hL, hLz⟩ := (motiveClauseAt_iff (θ := 30001 / 48000) (by norm_num) F.S).mpr
    hM η hp
  obtain ⟨hmask, -, hb⟩ := ProbeFinalAssembly.actual_source_analytic F.S (sourceExclusions_of_descB F.exclusions) η
  have hzero : ∀ s : ℂ, 30001 / 48000 < s.re → LFunction η s = 0 → probeCorrection F.S η L s ≠ 0 := by
    intro s hs hz
    rw [probeCorrection_ne_zero_iff hS (by linarith : (1 / 2 : ℝ) < s.re)]
    rcases le_or_gt s.re (2 / 3) with h23 | h23
    · exact hLz s hs h23 hz
    · rw [hL.2 s h23]
      exact motiveProduct_ne_zero hS η h23
  refine ⟨η.excludePrimes F.S F.exclusions.prime, probeCorrection F.S η L, F.probe η, hmask,
    probeCorrection_analyticAt (by norm_num) hS hL, ?_, hzero, ?_, ?_⟩
  · intro s hs
    rw [probeCorrection_eqAt hS hL (by linarith)]
    exact hb s hs
  · have h := F.probe_low loss hloss η
    have he : (30001 / 48000 : ℝ) + -11 / 16 + loss = -2999 / 48000 + loss := by ring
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

/-- **The descent, step B, from its motive clause: `β ≤ 30001/48000`.** -/
theorem beta_le_descB_of (hM : NoCommonZeroAt (30001 / 48000)) : HeckeZeroSupremum.beta ≤ 30001 / 48000 :=
  beta_le_of_probe_motive (by norm_num) (by norm_num)
    (uniformCommonProbeMotive_of_chosen_descB
      (ProbeFinalAssemblyCertifiedBands.chosen_moments_of_certified_descB
        ProbeFinalAssemblyUnconditional.detector_certified_bands_descB) hM)

/-- **The descent, step B: `β ≤ 30001/48000`**, with the named input `noCommonZero_descB` (used by the strict route). -/
theorem beta_le_descB : HeckeZeroSupremum.beta ≤ 30001 / 48000 := beta_le_descB_of noCommonZero_descB

end Bridge.DescentBMotive

end

end OAI

#print axioms OAI.Bridge.DescentBMotive.beta_le_descB
