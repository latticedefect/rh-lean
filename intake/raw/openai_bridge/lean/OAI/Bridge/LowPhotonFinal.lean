import OAI.Bridge.LowPhotonChain
import OAI.Bridge.MotiveSpine
import OAI.Bridge.TailOpenAI
import OAI.Bridge.CMTower
import OAI.Bridge.PhotonGeometry

/-!
# OpenAI's theorem at the photon boundary 41500/48000 (2026-10-23)

The photon-woven low chain (`LowPhotonChain.probe_low_photon`) gives OpenAI's low clause at
`θ = 11/16 + 8500/48000 = 41500/48000`. The Euler clause at that `θ` is OpenAI's own correction continued
(`MotiveSpine`: the motive Euler product is analytic and zero-free above `2/3`, on OpenAI's own `S`). OpenAI's high
side covers `β > 41999/48000`, which is vacuous: OpenAI proves `β ≤ 41999/48000` (`TailOpenAI.beta_le`).

**`riemannZeta_ne_zero_photon`**: `ζ(s) ≠ 0` for `Re s > 41500/48000`. It has two named sorries:
* `LowPhotonTime.photon_time_split`: the photon over time (low side, removes `b/12`);
* `high_band`: OpenAI's high bound `F.probe η − signal(χ, sourceCorrection) = O(x^{β−11/16−σ})` for `β` in the band
  `41500/48000 < β ≤ 41999/48000`. OpenAI proves it for `β > 41999/48000` (`fixed_high_bound`). Their high side
  is tight there: the free rows cost `Z^{sourceExponent}`, and the balanced bin's margin is `1/40000`
  (`balanced_source_margin`). At OpenAI's geometry it cannot reach the band (`PhotonGeometry.openai_geometry_fails`:
  `+495.8/48000` at `41500/48000`), so this sorry is not a parametric copy of their proof.
  The route is `PhotonGeometry`: at `ℓ = 31/200`, `l_x = 137/400`, `l_y = 201/400`, `c = −52/75`, OpenAI's high side
  passes all four bins at `41500/48000` with margin `1/1000`, and the photon low side is `l_x/2 = θ + c`. That needs
  OpenAI's chain at those constants. The chain below is still at OpenAI's geometry (`c = −11/16`).
-/

namespace OAI

noncomputable section
open scoped Classical
open Filter Asymptotics

namespace Bridge.LowPhotonFinal
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeZeroSupremum SevenEighths.HeckeSignal
open SevenEighths.ProbeFinalAssembly Bridge.MotiveEuler Bridge.MotiveSpine Bridge.EulerHalf
local notation "O" => ActualEisensteinCubic.O

/-- **Open input (named sorry): OpenAI's high side in the band.** For `41500/48000 < β ≤ 41999/48000` there are
OpenAI source data whose probe matches OpenAI's signal with a power saving. Not reachable by OpenAI's high method at
their geometry (`PhotonGeometry.openai_geometry_fails`); see the module docstring. -/
theorem high_band (hβ : (41500 / 48000 : ℝ) < beta) (hβ' : beta ≤ 41999 / 48000) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ Δ : ℝ, ∃ D : SevenEighths.Parameters.HighData Δ, ∃ F : SourceData D, ∀ η : Character,
      (fun Z => F.probe η Z - signal (η.excludePrimes F.S F.exclusions.prime)
        (PrincipalSignalComparison.sourceCorrection η F.S) (-11 / 16) Z) =O[atTop]
        (fun x : ℝ => x ^ (beta + (-11 / 16) - σ)) := by
  sorry

/-- **OpenAI's contract, loosened Euler form, at the photon boundary `41500/48000`.** -/
theorem uniformCommonProbeMotive_photon : UniformCommonProbeMotive (41500 / 48000) (-11 / 16) := by
  intro hβ
  obtain ⟨σ, hσ, Δ, D, F, hhigh⟩ := high_band hβ Bridge.TailOpenAI.beta_le
  set ω := (beta - 41500 / 48000) / 2 with hωdef
  have hω : 0 < ω := by rw [hωdef]; linarith
  refine ⟨ω, σ, hω, by rw [hωdef]; linarith, hσ, ?_⟩
  intro η _
  have hS : NormFour F.S := F.exclusions.tail.norm_four
  have hL : MotiveContinuationAt (41500 / 48000) F.S η (motiveProduct F.S η) :=
    ⟨(motiveProduct_analytic hS η).mono (fun s (hs : (41500 / 48000 : ℝ) < s.re) =>
      (by linarith : (2 / 3 : ℝ) < s.re)), fun _ _ => rfl⟩
  obtain ⟨hmask, -, hb⟩ := actual_source_analytic F.S F.exclusions η
  refine ⟨η.excludePrimes F.S F.exclusions.prime, probeCorrection F.S η (motiveProduct F.S η), F.probe η, hmask,
    probeCorrection_analyticAt (by norm_num) hS hL, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [probeCorrection_eqAt hS hL (by linarith)]
    exact hb s hs
  · intro s hs _
    rw [probeCorrection_ne_zero_iff hS (by linarith)]
    exact motiveProduct_ne_zero hS η (by linarith)
  · have h := Bridge.LowPhotonChain.probe_low_photon F ω hω η
    have he : (8500 / 48000 : ℝ) + ω = 41500 / 48000 + (-11 / 16) + ω := by norm_num
    simpa only [he] using h
  · have hsig : signal (η.excludePrimes F.S F.exclusions.prime) (probeCorrection F.S η (motiveProduct F.S η))
        (-11 / 16) = signal (η.excludePrimes F.S F.exclusions.prime)
          (PrincipalSignalComparison.sourceCorrection η F.S) (-11 / 16) :=
      signal_congr _ (fun s hs => probeCorrection_eqAt hS hL (by rw [hs]; norm_num)) _
    rw [hsig]
    exact hhigh η

/-- **`β ≤ 41500/48000`.** -/
theorem beta_le_photon : beta ≤ 41500 / 48000 :=
  beta_le_of_probe_motive (by norm_num) (by norm_num) uniformCommonProbeMotive_photon

/-- **`ζ(s) ≠ 0` for `Re s > 41500/48000`**: OpenAI's theorem at the photon boundary. -/
theorem riemannZeta_ne_zero_photon (s : ℂ) (hs : (41500 / 48000 : ℝ) < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_probe_motive (by norm_num) (by norm_num) uniformCommonProbeMotive_photon s hs

end Bridge.LowPhotonFinal

end

end OAI

#print axioms OAI.Bridge.LowPhotonFinal.riemannZeta_ne_zero_photon
