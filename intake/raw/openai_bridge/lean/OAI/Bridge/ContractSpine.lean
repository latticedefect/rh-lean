import OAI.Bridge.ContractHigh
import OAI.Bridge.ForceHalf

/-!
# OpenAI's contract probe in the spine, through the photon (2026-10-22)

`ForceHalf.PrimitiveContractAt θ c ω σ` is OpenAI's contract with the boundary `θ` as a parameter. At `θ = 41999/48000`
OpenAI fills it with its own probe `J = F.probe η`, mask `χ = η.excludePrimes F.S` and correction `H = sourceCorrection`
(`common_probe_of_chosen_moments`). `ContractHigh` wrote that `J` through the photon. For all large `Z`,

  `J = (photon principal rows + free rows) / sourceNorm`.

This file puts that `J` into the spine at **every** `θ`:

* `sourcePhotonPrincipal`, `sourceFree` (**defined**): the two halves of the high side of the contract probe.
* `probe_eventually_eq` (**proved**): `J =ᶠ (sourcePhotonPrincipal + sourceFree)/sourceNorm`.
* `primitiveContractAt_of_photon` (**proved**): OpenAI's contract at `θ`, for OpenAI's `J` and mask, from
  (Euler) an Euler correction `H` on `Re s > θ` with `‖H − 1‖ ≤ ½`, (low) `J = O(x^{θ+c+ω})`, (photon)
  `sourcePhotonPrincipal/N − signal = O(x^{β+c−σ})`, and (free) `sourceFree/N = O(x^{β+c−σ})`.
* `PhotonSplitAt θ c`, `uniformCommonProbeAt_of_photonSplit`, `beta_le_of_photonSplit`, `rh_of_photonSplit_half`
  (**proved**): those clauses, for OpenAI's own source data, give `UniformCommonProbeAt θ c`, then `β ≤ θ`, and at
  `θ = ½` RH for `ζ`.

So the spine is fed by OpenAI's prime-built probe, not by the `J := signal` filling of `HalfFill`. The four clauses are the
named estimates. At `θ = ½` the Euler clause cannot use OpenAI's `sourceCorrection` (`ForceHalf.marked_plus_D_eq`), which is
why `H` is a parameter.
-/

namespace OAI

noncomputable section
open scoped Classical
open Filter Asymptotics

namespace Bridge.ContractSpine
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeZeroSupremum SevenEighths.HeckeSignal
open SevenEighths.ProbePhysical HeckeInverseAmplification Bridge.ContractHigh Bridge.ForceHalf CompletedGauss

section Source
variable {Δ : ℝ} {D : SevenEighths.Parameters.HighData Δ} (F : SevenEighths.ProbeFinalAssembly.SourceData D)

/-- The photon principal rows of the contract probe at scale `Z`. -/
def sourcePhotonPrincipal (η : Character) (Z : ℝ) : ℂ :=
  ∑ P : (∀ j, sourcePools F Z j),
    (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
    photonPrincipal η F.S F.exclusions (fun j => (P j).val) F.W F.W
      (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z

/-- The free rows `u ≠ 1` of the contract probe at scale `Z`. -/
def sourceFree (η : Character) (Z : ℝ) : ℂ :=
  ∑' u : FreeRow, if u = principalFreeRow then 0 else
    ∑ P : (∀ j, sourcePools F Z j),
      (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
      rowIntegral η F.S (calibrationForSet F.S F.maximal) (fun j => primaryGenerator (P j).val.val)
        F.W F.W (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z u

/-- **OpenAI's contract probe, eventually, through the photon.** -/
theorem probe_eventually_eq (η : Character) :
    F.probe η =ᶠ[atTop] fun Z => (sourcePhotonPrincipal F η Z + sourceFree F η Z) / sourceNorm F Z :=
  sourceProbe_high_photon_eventually F η

/-- **OpenAI's contract at `θ`, for OpenAI's probe and mask, from the photon split.** -/
theorem primitiveContractAt_of_photon {θ c ω σ : ℝ} (H : Character → ℂ → ℂ)
    (hH : ∀ η, AnalyticOnNhd ℂ (H η) {s : ℂ | θ < s.re})
    (hHb : ∀ η, ∀ s : ℂ, θ < s.re → ‖H η s - 1‖ ≤ 1 / 2)
    (hlow : ∀ η, F.probe η =O[atTop] (fun x : ℝ => x ^ (θ + c + ω)))
    (hprin : ∀ η, (fun Z => sourcePhotonPrincipal F η Z / sourceNorm F Z -
        signal (η.excludePrimes F.S F.exclusions.prime) (H η) c Z) =O[atTop] (fun x : ℝ => x ^ (beta + c - σ)))
    (hfree : ∀ η, (fun Z => sourceFree F η Z / sourceNorm F Z) =O[atTop] (fun x : ℝ => x ^ (beta + c - σ))) :
    PrimitiveContractAt θ c ω σ := by
  intro η _
  obtain ⟨hmask, -, -⟩ := ProbeFinalAssembly.actual_source_analytic F.S F.exclusions η
  refine ⟨η.excludePrimes F.S F.exclusions.prime, H η, F.probe η, hmask, hH η, hHb η, hlow η, ?_⟩
  refine ((hprin η).add (hfree η)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [probe_eventually_eq F η] with Z hZ
  rw [hZ, add_div]
  ring

end Source

/-- **The photon split at boundary `θ`:** for OpenAI's own source data at the current `β`, an Euler correction on
`Re s > θ` and the three bounds on the probe's pieces. -/
def PhotonSplitAt (θ c : ℝ) : Prop :=
  θ < beta → ∃ ω σ : ℝ, 0 < ω ∧ ω < beta - θ ∧ 0 < σ ∧
    ∃ Δ : ℝ, ∃ D : SevenEighths.Parameters.HighData Δ, ∃ F : SevenEighths.ProbeFinalAssembly.SourceData D,
    ∃ H : Character → ℂ → ℂ,
      (∀ η, AnalyticOnNhd ℂ (H η) {s : ℂ | θ < s.re}) ∧
      (∀ η, ∀ s : ℂ, θ < s.re → ‖H η s - 1‖ ≤ 1 / 2) ∧
      (∀ η, F.probe η =O[atTop] (fun x : ℝ => x ^ (θ + c + ω))) ∧
      (∀ η, (fun Z => sourcePhotonPrincipal F η Z / sourceNorm F Z -
        signal (η.excludePrimes F.S F.exclusions.prime) (H η) c Z) =O[atTop] (fun x : ℝ => x ^ (beta + c - σ))) ∧
      (∀ η, (fun Z => sourceFree F η Z / sourceNorm F Z) =O[atTop] (fun x : ℝ => x ^ (beta + c - σ)))

/-- **The photon split fills OpenAI's contract at `θ`.** -/
theorem uniformCommonProbeAt_of_photonSplit {θ c : ℝ} (h : PhotonSplitAt θ c) : UniformCommonProbeAt θ c := by
  intro hβ
  obtain ⟨ω, σ, hω, hωβ, hσ, Δ, D, F, H, hH, hHb, hlow, hprin, hfree⟩ := h hβ
  exact ⟨ω, σ, hω, hωβ, hσ, primitiveContractAt_of_photon F H hH hHb hlow hprin hfree⟩

/-- **`β ≤ θ` from the photon split**, through `ForceHalf`. -/
theorem beta_le_of_photonSplit {θ c : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ : θ ≤ 41999 / 48000) (h : PhotonSplitAt θ c) :
    beta ≤ θ :=
  beta_le_of_probe_at hθ0 hθ (uniformCommonProbeAt_of_photonSplit h)

/-- **RH from the photon split at `½`**, on OpenAI's own probe. -/
theorem rh_of_photonSplit_half {c : ℝ} (h : PhotonSplitAt (1 / 2) c) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 :=
  rh_of_probe_half (uniformCommonProbeAt_of_photonSplit h) s hs

end Bridge.ContractSpine

end

end OAI

#print axioms OAI.Bridge.ContractSpine.primitiveContractAt_of_photon
#print axioms OAI.Bridge.ContractSpine.rh_of_photonSplit_half
