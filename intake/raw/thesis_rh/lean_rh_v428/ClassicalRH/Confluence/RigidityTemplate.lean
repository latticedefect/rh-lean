import SpherePacking.Dim24.MainTheorem
import SpherePacking.Dim24.Uniqueness.BS81.KissingUniqueness

/-!
# `RigidityTemplate` — the death-by-uniqueness chain, imported

The B5 finding, formalized by import: the package's Leech rigidity is
the COMPLETE formal template for the (M) clause (`proof.md`, "B5 LANDED",
2026-07-02). The eight-piece skeleton: canonical-equivalence Prop → gauge
normalization → the SEAM Prop (the analytic equality-case packaged as a
standalone constraint) → invariant bundle → moduli-space forcing → the
external uniqueness certificate behind a two-hypothesis interface →
local-to-global lift. The wrappers below import the template's two
load-bearing shapes so `MembershipTarget` (awaiting the carrier
ratification, `membership_target_proposals.md`) instantiates against
kernel-checked precedent rather than thin air:

* the crown theorem (density = Leech density ⟹ isometric to scaled
  Leech) — the shape "extremal data forces THE canonical object";
* the external certificate (`kissing_configuration_unique_24_bs81`) —
  the shape "two Props in, ∃ canonical isometry out" that BRS Cor 1.1
  will be typed as ((M)'s cite: IsInH1 → HasVanishingData → f = 0).

Wrappers only; fillers adjust name resolution only, reported verbatim.
-/

namespace ClassicalRH.Confluence.RigidityTemplate

noncomputable section

open SpherePacking

/-- **The rigidity crown** (package `leech_unique_optimal_periodic`):
a periodic packing attaining the Leech density is isometric to a scaled
Leech packing — extremal data forces THE canonical object. The formal
template for "the limit object with vanishing data must be the canonical
one" ((M)'s shape). -/
theorem rigidity_template (S : PeriodicSpherePacking 24)
    (hDens : S.density = Dim24.LeechPacking.density) :
    Dim24.IsometricToScaledLeech S := by
  exact Dim24.Uniqueness.RigidityClassify.CE.leech_unique_optimal_periodic S hDens

/-- **The certificate interface** (package
`kissing_configuration_unique_24_bs81`): two hypotheses in — a structural
Prop and an exact count — one canonical isometry out. The interface shape
BRS Corollary 1.1 will be typed as for (M). -/
theorem certificate_interface_template (X : Set (EuclideanSpace ℝ (Fin 24)))
    (hcfg : Dim24.Uniqueness.RigidityClassify.CE.IsKissingConfiguration X)
    (hcard : Set.ncard X = 196560) :
    ∃ e : (EuclideanSpace ℝ (Fin 24)) ≃ᵢ (EuclideanSpace ℝ (Fin 24)),
      e '' X = Dim24.Uniqueness.RigidityClassify.CE.leechKissingVectors := by
  exact Dim24.Uniqueness.BS81.kissing_configuration_unique_24_bs81 X hcfg hcard

end

end ClassicalRH.Confluence.RigidityTemplate
