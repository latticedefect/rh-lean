import TowerLimit
import WireRungs
import Theorems.Thm_RH_HodgeRealisation_rh_of_hodgeRealisation
import Theorems.Thm_RH_HodgeRealisation_rh_iff_nonempty_hodgeRealisation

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

/-- A prime level `p`, a nonempty directed index type `I` with decidable equality, a directed system `S` of Brandt
levels of level `p` indexed by `I`, and for each `x` a linear map `U x` from functions `ℝ → ℝ` to the direct limit
`S.Lim`, such that for every `x > 1` and every window `g` of level `x` with `poleMoment g = 0`:
`S.limForm (U x g) S.photonLim = 0` and `weilForm x g = -S.limForm (U x g) (U x g)`.
Proof path: the tower-limit route; its open input, the realisation of the natural Hodge route with the finite Brandt
level of each scale replaced by the limit of the levels and only the fields of a Hodge realisation kept. -/
structure LimitWindowRealisation where
  p : ℕ
  I : Type
  [pre : Preorder I]
  [dec : DecidableEq I]
  [dir : IsDirectedOrder I]
  [nonempty : Nonempty I]
  S : BrandtSystem p I
  U : ℝ → (ℝ → ℝ) →ₗ[ℝ] S.Lim
  orth : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    S.limForm (U x g) S.photonLim = 0
  weil_eq : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = -(S.limForm (U x g) (U x g))

attribute [instance] LimitWindowRealisation.pre LimitWindowRealisation.dec LimitWindowRealisation.dir
  LimitWindowRealisation.nonempty

/-- A `LimitWindowRealisation` exists.
Proof path: the tower-limit route; its open input. -/
def limitWindowRealisation_statement : Prop := Nonempty LimitWindowRealisation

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
  symm := fun _ _ => R.S.limForm_symm
  pos := fun _ _ => R.S.photonLim_pos
  hodge := fun _ _ => R.S.limit_hodgeHyp
  orth := R.orth
  weil_eq := R.weil_eq

/-- `limitWindowRealisation_statement` implies Mathlib's `RiemannHypothesis`.
Proof path: the tower-limit route; its door, through `toHodgeRealisation` and `rh_of_hodgeRealisation`. -/
theorem riemannHypothesis_of_limitWindowRealisation (h : limitWindowRealisation_statement) :
    _root_.RiemannHypothesis :=
  h.elim fun R => RH.HodgeRealisation.rh_of_hodgeRealisation R.toHodgeRealisation

/-- `limitWindowRealisation_statement` implies Mathlib's `RiemannHypothesis` through the intake door
`RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap`, whose hypotheses are the fields of `LimitWindowRealisation`.
Proof path: the tower-limit route; the same door as `riemannHypothesis_of_limitWindowRealisation`, read off the wiring
of the Brandt-level limit. -/
theorem riemannHypothesis_of_limitWindowRealisation_wire (h : limitWindowRealisation_statement) :
    _root_.RiemannHypothesis :=
  h.elim fun R => RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap R.S R.U R.orth R.weil_eq

/-- `limitWindowRealisation_statement` implies that a Hodge realisation exists; with
`RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation` (RH is equivalent to that) it is at least as strong as RH.
Proof path: the tower-limit route; the strength of its open input from below. -/
theorem nonempty_hodgeRealisation_of_limitWindowRealisation (h : limitWindowRealisation_statement) :
    Nonempty RH.HodgeRealisation.HodgeRealisation :=
  h.elim fun R => ⟨R.toHodgeRealisation⟩

end RH.TowerLimitRealisation

#print axioms RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation
#print axioms RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation_wire
#print axioms RH.TowerLimitRealisation.nonempty_hodgeRealisation_of_limitWindowRealisation
