import RHClose.LivePathBridge
import RHClose.NewmanGeneral
import RHClose.ArchDominance
import RHClose.CasimirTransport
import RHClose.CasimirHeat

/-!
# RHClose.CasimirHub — the `¼` floor in the RH hub

`CasimirFloor`: every nontrivial zero has a real Casimir `casimir s = s(1 − s)` of at least `¼`
(`GraphCasimir.rh_iff_casimir_ge_quarter`). This module joins it to every RH coordinate the tree
already proves equivalent, so the floor sits beside them in one place:

* the Pólya `⅛` gap: `PolyaWeightedIdentity.PolyaGap`, `PolyaSpectralGap.SharpGap`;
* the Rayleigh coordinate: `∀ x > 1, 0 ≤ groundEnergy x` (`LivePathBridge`);
* the de Bruijn–Newman constants: `LambdaClass.Lambda' ≤ 0`, `NewmanGeneral.LambdaDN Phi ≤ 0`;
* archimedean dominance: `ArchDominance.ArchDominatesComb`;
* the heat strip at the floor: a strip of Casimir level `¼` at `t = 0` gives the floor
  (`CasimirHeat`), one direction;
* the operator side: `CasimirTransport.CasimirTransportHypothesis` gives the floor, one direction.

Each statement composes existing kernel theorems through RH. No new content; the value is that the
`⅛` of the Pólya gap, the sign of the ground energy, `Λ ≤ 0` and the Casimir floor `¼` are now one
checked statement.
-/

namespace RHClose.CasimirHub

open RHClose.GraphCasimir
open RHClose.GroundEnergySequence RHClose.PolyaSpectralGap RHClose.PolyaWeightedIdentity
open RiemannHypothesis.KappaNoncollapsing

/-- **The Casimir floor.** Every nontrivial zero's Casimir is real and at least `¼`. -/
def CasimirFloor : Prop :=
  ∀ s : ℂ, RiemannHypothesis.IsNontrivialZero s → (casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re

theorem casimirFloor_iff_rh : CasimirFloor ↔ RiemannHypothesis.RiemannHypothesis :=
  rh_iff_casimir_ge_quarter.symm

/-- **The `¼` floor is the `⅛` gap.** -/
theorem casimirFloor_iff_polyaGap : CasimirFloor ↔ PolyaGap :=
  casimirFloor_iff_rh.trans polyaGap_iff_rh.symm

theorem casimirFloor_iff_sharpGap : CasimirFloor ↔ SharpGap :=
  casimirFloor_iff_rh.trans sharpGap_iff_rh.symm

/-- **The `¼` floor is the sign of the ground energy at every width.** -/
theorem casimirFloor_iff_groundEnergy :
    CasimirFloor ↔ ∀ x : ℝ, 1 < x → 0 ≤ groundEnergy x :=
  casimirFloor_iff_sharpGap.trans RHClose.LivePathBridge.sharpGap_iff_groundEnergy_nonneg

/-- **The `¼` floor is `Λ' ≤ 0`** (the de Bruijn–Newman constant on the approximation class). -/
theorem casimirFloor_iff_lambda' : CasimirFloor ↔ RHClose.LambdaClass.Lambda' ≤ 0 :=
  casimirFloor_iff_rh.trans RHClose.LambdaClass.rh_iff_lambda'_nonpos

theorem casimirFloor_iff_lambdaDN :
    CasimirFloor ↔ RHClose.NewmanGeneral.LambdaDN RiemannHypothesis.PolyaKernel.Phi ≤ 0 :=
  casimirFloor_iff_rh.trans RHClose.NewmanGeneral.rh_iff_lambdaDN_Phi_nonpos

theorem casimirFloor_iff_archDominance : CasimirFloor ↔ RHClose.ArchDominance.ArchDominatesComb :=
  casimirFloor_iff_rh.trans RHClose.ArchDominance.rh_iff_archDominatesComb.symm

/-- **A strip at the floor at `t = 0` gives the floor.** If `H 0` admits a strip whose Casimir level is
`¼` (half-width `0`), the zeros are on the line. -/
theorem casimirFloor_of_strip_at_floor {Δ : ℝ}
    (h : RHClose.WaveDoor.StripApprox Δ (RHClose.DeBruijnNewman.H 0))
    (hC : RHClose.CasimirHeat.stripCasimir Δ = 1 / 4) : CasimirFloor := by
  have hΔ : Δ = 0 := (RHClose.CasimirHeat.stripCasimir_eq_quarter_iff Δ).mp hC
  rw [hΔ] at h
  exact casimirFloor_iff_rh.mpr
    (RHClose.NewmanMonotone.rh_of_realRootedApprox_H le_rfl
      (RHClose.StripApproxAlgebra.realRootedApprox_of_stripApprox_zero h))

/-- **The operator side gives the floor.** -/
theorem casimirFloor_of_casimirTransport
    (h : RHClose.CasimirTransport.CasimirTransportHypothesis) : CasimirFloor :=
  casimirFloor_iff_rh.mpr (RHClose.CasimirTransport.rh_of_casimirTransport h)

end RHClose.CasimirHub

#print axioms RHClose.CasimirHub.casimirFloor_iff_rh
#print axioms RHClose.CasimirHub.casimirFloor_iff_polyaGap
#print axioms RHClose.CasimirHub.casimirFloor_iff_sharpGap
#print axioms RHClose.CasimirHub.casimirFloor_iff_groundEnergy
#print axioms RHClose.CasimirHub.casimirFloor_iff_lambda'
#print axioms RHClose.CasimirHub.casimirFloor_iff_lambdaDN
#print axioms RHClose.CasimirHub.casimirFloor_iff_archDominance
#print axioms RHClose.CasimirHub.casimirFloor_of_strip_at_floor
#print axioms RHClose.CasimirHub.casimirFloor_of_casimirTransport
