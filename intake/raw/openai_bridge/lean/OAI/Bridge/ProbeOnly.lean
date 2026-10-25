import OAI.Bridge.ForceHalf
import OAI.Bridge.EulerClauseTheta
import OAI.NumberTheory.DirichletL.Detector.FinalAssemblySource

/-!
# Below 7/8 the forced contract is only the probe bounds (2026-10-20)

`EulerClauseTheta.euler_clause_theta` fills the Euler clause of `ForceHalf.UniformCommonProbeAt θ c` with OpenAI's
own correction for every `2/3 < θ ≤ 1`; the mask clause is OpenAI's `actual_source_analytic`. So for
`2/3 < θ ≤ 7/8` the contract — and with it `ζ(s) ≠ 0` on `Re s > θ` — follows from the two probe bounds alone
(`ProbeBoundsAt`). Below `2/3` the Euler correction itself fails (`ForceHalf.marked_plus_D_eq`).
-/

namespace OAI

noncomputable section
open Filter Asymptotics
open scoped Classical

namespace Bridge.ProbeOnly
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeZeroSupremum SevenEighths.HeckeSignal
open SevenEighths.ProbePhysical Bridge.ForceHalf Bridge.EulerClauseTheta

/-- The two remaining clauses: OpenAI's probe bounds at boundary `θ`, with the masked character and
Euler correction of the exclusion set `S`. -/
def ProbeBoundsAt (θ c : ℝ) (S : Finset (Ideal HeckeFamily.O)) (hS : SourceExclusions S) : Prop :=
  θ < beta → ∃ ω σ : ℝ, 0 < ω ∧ ω < beta - θ ∧ 0 < σ ∧
    ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
      ∃ J : ℝ → ℂ, J =O[atTop] (fun x : ℝ => x ^ (θ + c + ω)) ∧
        (fun x => J x - signal (η.excludePrimes S hS.prime)
          (PrincipalSignalComparison.sourceCorrection η S) c x) =O[atTop]
          (fun x : ℝ => x ^ (beta + c - σ))

/-- **For `2/3 < θ ≤ 1`, the probe bounds are the whole contract.** -/
theorem contract_of_probe_bounds {θ c : ℝ} (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1)
    {S : Finset (Ideal HeckeFamily.O)} (hS : SourceExclusions S) (hT : TailTheta θ S)
    (hp : ProbeBoundsAt θ c S hS) : UniformCommonProbeAt θ c := by
  intro hβ
  obtain ⟨ω, σ, hω0, hω, hσ, hJ⟩ := hp hβ
  refine ⟨ω, σ, hω0, hω, hσ, ?_⟩
  intro η hprim
  obtain ⟨J, hJlow, hJhigh⟩ := hJ η hprim
  refine ⟨η.excludePrimes S hS.prime, PrincipalSignalComparison.sourceCorrection η S, J,
    (ProbeFinalAssembly.actual_source_analytic S hS η).1,
    globalCorrection_theta_analytic hθ hθ1 hT η,
    fun s hs => globalCorrection_theta_bound hθ hθ1 hT η s (le_of_lt hs), hJlow, hJhigh⟩

/-- **OpenAI's architecture at any boundary `2/3 < θ ≤ 7/8` needs only its probe bounds.** -/
theorem zeta_ne_zero_of_probe_bounds {θ c : ℝ} (hθ : 2 / 3 < θ) (hθ8 : θ ≤ 41999/48000)
    {S : Finset (Ideal HeckeFamily.O)} (hS : SourceExclusions S) (hT : TailTheta θ S)
    (hp : ProbeBoundsAt θ c S hS) (s : ℂ) (hs : θ < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_probe_at (by linarith) hθ8
    (contract_of_probe_bounds hθ (by linarith) hS hT hp) s hs

end Bridge.ProbeOnly

end

end OAI

#print axioms OAI.Bridge.ProbeOnly.contract_of_probe_bounds
#print axioms OAI.Bridge.ProbeOnly.zeta_ne_zero_of_probe_bounds
