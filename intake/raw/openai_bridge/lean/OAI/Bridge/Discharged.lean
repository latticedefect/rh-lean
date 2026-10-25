import OAI.Bridge.FreeItems
import OAI.Bridge.PencilGaps
import OAI.Bridge.ProbeOnly
import OAI.Bridge.EulerClauseTheta

/-!
# The Bridge theorems with the free items discharged (2026-10-24)

`FreeItems` proves `archIntegrable_conv` (the archimedean integrability of every convolution square of a test
function) and the `TailTheta` providers (`exists_sourceExclusions_tailTheta`, `tailTheta_of_firstTail`). Here every
Bridge theorem that took one of those as a hypothesis is restated without it, under the same name with a prime. The
originals are untouched; each primed theorem is the original plus the discharge. What remains in the hypotheses of
each primed theorem is the chain's open input after the discharge.

* `ArchIntegrable`: `weilPositive_of_sectors'`, `riemannHypothesis_of_sectors'`,
  `riemannHypothesis_of_eichlerGram_sectors'`.
* `TailTheta`/`SourceExclusions`: `contract_of_probe_bounds'`, `zeta_ne_zero_of_probe_bounds'` (the exclusion set `S`
  occurs in the open input `ProbeBoundsAt θ c S hS`, so `S` cannot be dropped: it is chosen existentially, as an
  enlargement of a given `S'`, and the open input is asked of every `SourceExclusions` set containing `S'`), and the
  `FirstTail` versions `_of_firstTail'`.
-/

namespace OAI

noncomputable section

namespace Bridge.Discharged

open Bridge.WeilParity Bridge.FreeItems Bridge.ProbeOnly Bridge.EulerClauseTheta Bridge.ForceHalf
open SevenEighths SevenEighths.HeckeFamily SevenEighths.ProbePhysical SevenEighths.ProbeHighRowFamily
open scoped Classical

/-! ## `ArchIntegrable` discharged -/

/-- **Weil positivity is the two sectors' positivity**, with the archimedean integrability discharged. -/
theorem weilPositive_of_sectors' (heven : EvenSectorPositive) (hodd : OddSectorPositive) :
    WeilPositive :=
  weilPositive_of_sectors (fun _ hg => archIntegrable_conv hg) heven hodd

/-- **RH from the two sectors**, through Weil's criterion, with `ArchIntegrable` discharged. Remaining inputs:
`WeilCriterion`, `EvenSectorPositive`, `OddSectorPositive`. -/
theorem riemannHypothesis_of_sectors' (hW : WeilCriterion)
    (heven : EvenSectorPositive) (hodd : OddSectorPositive) : RiemannHypothesis :=
  riemannHypothesis_of_sectors hW (fun _ hg => archIntegrable_conv hg) heven hodd

/-- **RH from Eichler Gram identities on the two sectors**, with `ArchIntegrable` discharged. Remaining inputs:
`WeilCriterion` and the two Gram identities (`hGe`, `hGo`). -/
theorem riemannHypothesis_of_eichlerGram_sectors' {p q : ℕ} (B : BrandtTower p) (B' : BrandtTower q)
    (hW : WeilCriterion)
    (ve : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hGe : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (ve g) (ve g)).re)
    (vo : (ℝ → ℝ) → (Fin B'.H → ℂ))
    (hGo : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B'.ip (vo g) (vo g)).re) :
    RiemannHypothesis :=
  PencilGaps.riemannHypothesis_of_eichlerGram_sectors B B' hW (fun _ hg => archIntegrable_conv hg)
    ve hGe vo hGo

/-! ## `TailTheta` discharged -/

/-- **For `2/3 < θ ≤ 1`, the probe bounds are the whole contract**, with `TailTheta` discharged. `S` occurs in the
open input, so it is chosen as an enlargement of the given `S'` and the probe bounds are asked of every
`SourceExclusions` set containing `S'`. -/
theorem contract_of_probe_bounds' {θ c : ℝ} (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1)
    {S' : Finset (Ideal HeckeFamily.O)} (hS' : SourceExclusions S')
    (hp : ∀ (S : Finset (Ideal HeckeFamily.O)) (hS : SourceExclusions S), S' ⊆ S →
      ProbeBoundsAt θ c S hS) : UniformCommonProbeAt θ c := by
  obtain ⟨S, hsub, hS, hT⟩ := exists_sourceExclusions_tailTheta hθ hS'
  exact contract_of_probe_bounds hθ hθ1 hS hT (hp S hS hsub)

/-- The same with the starting set existential: the probe bounds hold for all sufficiently large exclusion sets. -/
theorem contract_of_probe_bounds_exists' {θ c : ℝ} (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1)
    (hp : ∃ S' : Finset (Ideal HeckeFamily.O), SourceExclusions S' ∧
      ∀ (S : Finset (Ideal HeckeFamily.O)) (hS : SourceExclusions S), S' ⊆ S →
        ProbeBoundsAt θ c S hS) : UniformCommonProbeAt θ c := by
  obtain ⟨S', hS', hp⟩ := hp
  exact contract_of_probe_bounds' hθ hθ1 hS' hp

/-- **OpenAI's architecture at any boundary `2/3 < θ ≤ 7/8` needs only its probe bounds**, with `TailTheta`
discharged. -/
theorem zeta_ne_zero_of_probe_bounds' {θ c : ℝ} (hθ : 2 / 3 < θ) (hθ8 : θ ≤ 41999 / 48000)
    {S' : Finset (Ideal HeckeFamily.O)} (hS' : SourceExclusions S')
    (hp : ∀ (S : Finset (Ideal HeckeFamily.O)) (hS : SourceExclusions S), S' ⊆ S →
      ProbeBoundsAt θ c S hS) (s : ℂ) (hs : θ < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_probe_at (by linarith) hθ8
    (contract_of_probe_bounds' hθ (by linarith) hS' hp) s hs

/-- `zeta_ne_zero_of_probe_bounds'` with the starting exclusion set existential. -/
theorem zeta_ne_zero_of_probe_bounds_exists' {θ c : ℝ} (hθ : 2 / 3 < θ) (hθ8 : θ ≤ 41999 / 48000)
    (hp : ∃ S' : Finset (Ideal HeckeFamily.O), SourceExclusions S' ∧
      ∀ (S : Finset (Ideal HeckeFamily.O)) (hS : SourceExclusions S), S' ⊆ S →
        ProbeBoundsAt θ c S hS) (s : ℂ) (hs : θ < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_probe_at (by linarith) hθ8
    (contract_of_probe_bounds_exists' hθ (by linarith) hp) s hs

/-- The `FirstTail` form (`67/100 ≤ θ`): the exclusion set `S` itself is kept, `TailTheta` is replaced by OpenAI's
`FirstTail eps S`, with `θ` in `[67/100, 1]`. -/
theorem contract_of_probe_bounds_of_firstTail' {θ c eps : ℝ} (hθ : 67 / 100 ≤ θ) (hθ1 : θ ≤ 1)
    {S : Finset (Ideal HeckeFamily.O)} (hS : SourceExclusions S) (hT : FirstTail eps S)
    (hp : ProbeBoundsAt θ c S hS) : UniformCommonProbeAt θ c :=
  contract_of_probe_bounds (by linarith) hθ1 hS (tailTheta_of_firstTail hT hθ) hp

/-- `ζ(s) ≠ 0` on `Re s > θ`, `67/100 ≤ θ ≤ 41999/48000`, from `FirstTail eps S` and the probe bounds for `S`. -/
theorem zeta_ne_zero_of_probe_bounds_of_firstTail' {θ c eps : ℝ} (hθ : 67 / 100 ≤ θ)
    (hθ8 : θ ≤ 41999 / 48000)
    {S : Finset (Ideal HeckeFamily.O)} (hS : SourceExclusions S) (hT : FirstTail eps S)
    (hp : ProbeBoundsAt θ c S hS) (s : ℂ) (hs : θ < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_probe_at (by linarith) hθ8
    (contract_of_probe_bounds_of_firstTail' hθ (by linarith) hS hT hp) s hs

/-- The conclusion `β ≤ θ` of the chain, from the probe bounds alone (`2/3 < θ ≤ 7/8`), `TailTheta` discharged. -/
theorem beta_le_of_probe_bounds' {θ c : ℝ} (hθ : 2 / 3 < θ) (hθ8 : θ ≤ 41999 / 48000)
    {S' : Finset (Ideal HeckeFamily.O)} (hS' : SourceExclusions S')
    (hp : ∀ (S : Finset (Ideal HeckeFamily.O)) (hS : SourceExclusions S), S' ⊆ S →
      ProbeBoundsAt θ c S hS) : HeckeZeroSupremum.beta ≤ θ :=
  beta_le_of_probe_at (by linarith) hθ8 (contract_of_probe_bounds' hθ (by linarith) hS' hp)

end Bridge.Discharged

end

end OAI

#print axioms OAI.Bridge.Discharged.weilPositive_of_sectors'
#print axioms OAI.Bridge.Discharged.riemannHypothesis_of_sectors'
#print axioms OAI.Bridge.Discharged.riemannHypothesis_of_eichlerGram_sectors'
#print axioms OAI.Bridge.Discharged.contract_of_probe_bounds'
#print axioms OAI.Bridge.Discharged.contract_of_probe_bounds_exists'
#print axioms OAI.Bridge.Discharged.zeta_ne_zero_of_probe_bounds'
#print axioms OAI.Bridge.Discharged.zeta_ne_zero_of_probe_bounds_exists'
#print axioms OAI.Bridge.Discharged.contract_of_probe_bounds_of_firstTail'
#print axioms OAI.Bridge.Discharged.zeta_ne_zero_of_probe_bounds_of_firstTail'
#print axioms OAI.Bridge.Discharged.beta_le_of_probe_bounds'
