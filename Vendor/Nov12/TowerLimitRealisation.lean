-- VENDORED from intake/raw/plans_2026-11-12/tower_limit/TowerLimitRealisation.lean@44ab38ed (whole file; commit 44ab38ed, plans 2026-11-12/tower limit: TowerLimitRealisation): the module laid out at Gate A as Plans.Nov12.TowerLimitRealisation, minus the
-- declarations frozen in ['Def_U63_TowerLimitRealisation'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov07.TowerLimit
import Vendor.Nov10.WireRungs
import Theorems.Thm_RH_HodgeRealisation_rh_of_hodgeRealisation
import Theorems.Thm_RH_HodgeRealisation_rh_iff_nonempty_hodgeRealisation
import Definitions.Def_U63_TowerLimit
import Definitions.Def_U63_TowerLimitRealisation

/-!
# A window map into the limit of the Brandt levels

`RH.NaturalHodgeWiring.WindowRealisationTower` realises the Weil form of each scale `x` on one finite Brandt level and
asks Hecke equivariance at the level prime together with Atkin–Lehner fixedness of the window images; each of the two is
impossible. `LimitWindowRealisation` replaces the finite level by the direct limit `S.Lim` of a directed system `S` of
Brandt levels (`RH.TowerLimit.BrandtSystem`) and keeps the fields a Hodge realisation reads: orthogonality to the
photon of the limit and the Weil identity. It gives a `RH.HodgeRealisation.HodgeRealisation`, hence RH through the
door `RH.HodgeRealisation.rh_of_hodgeRealisation`.
-/

set_option autoImplicit false

namespace RH.TowerLimitRealisation

open RH.Thesis RH.TowerLimit




attribute [instance] LimitWindowRealisation.pre LimitWindowRealisation.dec LimitWindowRealisation.dir
  LimitWindowRealisation.nonempty




/-- The Hodge realisation of a `LimitWindowRealisation`: at every `x`, the space `S.Lim`, the form `S.limForm`, the
class `S.photonLim` and the window map `U x`.
Proof path: the tower-limit route; the limit supplies the symmetric form, the photon of positive square and the Hodge
hypothesis (`limForm_symm`, `photonLim_pos`, `limit_hodgeHyp`), the realisation the orthogonality and the Weil identity:
the fields of the door `rh_of_hodgeRealisation`. -/
noncomputable def LimitWindowRealisation.toHodgeRealisation (R : LimitWindowRealisation) :
    RH.HodgeRealisation.HodgeRealisation where
  N := fun _ => R.S.Lim
  B := fun _ => R.S.limForm
  H := fun _ => R.S.photonLim
  U := R.U
  symm := fun _ _ => R.S.limForm_symm_vendored
  pos := fun _ _ => R.S.photonLim_pos_vendored
  hodge := fun _ _ => R.S.limit_hodgeHyp_vendored
  orth := R.orth
  weil_eq := R.weil_eq

/-- `limitWindowRealisation_statement` implies Mathlib's `RiemannHypothesis`.
Proof path: the tower-limit route; its door, through `toHodgeRealisation` and `rh_of_hodgeRealisation`. -/
theorem riemannHypothesis_of_limitWindowRealisation_vendored (h : limitWindowRealisation_statement) :
    _root_.RiemannHypothesis :=
  h.elim fun R => RH.HodgeRealisation.rh_of_hodgeRealisation R.toHodgeRealisation

/-- `limitWindowRealisation_statement` implies Mathlib's `RiemannHypothesis` through the intake door
`RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap`, whose hypotheses are the fields of `LimitWindowRealisation`.
Proof path: the tower-limit route; the same door as `riemannHypothesis_of_limitWindowRealisation`, read off the wiring
of the Brandt-level limit. -/
theorem riemannHypothesis_of_limitWindowRealisation_wire_vendored (h : limitWindowRealisation_statement) :
    _root_.RiemannHypothesis :=
  h.elim fun R => RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap_vendored R.S R.U R.orth R.weil_eq

/-- `limitWindowRealisation_statement` implies that a Hodge realisation exists; with
`RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation` (RH is equivalent to that) it is at least as strong as RH.
Proof path: the tower-limit route; the strength of its open input from below. -/
theorem nonempty_hodgeRealisation_of_limitWindowRealisation_vendored (h : limitWindowRealisation_statement) :
    Nonempty RH.HodgeRealisation.HodgeRealisation :=
  h.elim fun R => ⟨R.toHodgeRealisation⟩

end RH.TowerLimitRealisation

#print axioms RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation_vendored
#print axioms RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation_wire_vendored
#print axioms RH.TowerLimitRealisation.nonempty_hodgeRealisation_of_limitWindowRealisation_vendored
