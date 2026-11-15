-- VENDORED from intake/raw/plans_2026-11-10/wire_rungs/WireRungs.lean@d5336cf4 (whole file; commit d5336cf4, plans 2026-11-10/wire rungs: WireRungs): the module laid out at Gate A as Plans.Nov10.WireRungs, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov07.TowerLimit
import Theorems.Thm_RH_HodgeRealisation_rh_of_hodgeRealisation
import Theorems.Thm_RH_FreeItems_archIntegrable_conv
import Theorems.Thm_RH_PencilGaps_riemannHypothesis_of_eichlerGram_sectors
import Definitions.Def_U63_TowerLimit

/-!
# The doors of the Brandt-level limit and of the Eichler Gram sectors

The limit of a directed system of Brandt levels carries a symmetric form, a photon of positive square and the Hodge
hypothesis for that photon; a linear window map into the limit realising the Weil form as minus that form, with the
images of photon-free windows orthogonal to the photon, is a Hodge realisation, so it gives RH. The archimedean
integrability of convolution squares removes the hypothesis `harch` from the door of the Eichler Gram sectors.
-/

namespace RH.TowerLimit.Wire

open RH.Thesis RH.TowerLimit

/-- For a directed system `S` of Brandt levels of one prime level `p` (nonempty, directed index type with decidable
equality), Mathlib's `RiemannHypothesis` follows from linear maps `U x` from functions `ℝ → ℝ` to the limit `S.Lim` such
that, for every `x > 1` and every window `g` of level `x` with `poleMoment g = 0`, `S.limForm (U x g) S.photonLim = 0` and
`weilForm x g = -S.limForm (U x g) (U x g)`. Proof path: rh_of_hodgeRealisation (RH from a Hodge realisation: a
symmetric form, a class of positive square with the Hodge hypothesis, and a linear window map realising the Weil form as
minus the form, orthogonal to the class) — the limit of the Brandt levels supplies the form, the photon and the Hodge
hypothesis, leaving the window map into the limit as this door's input. -/
theorem rh_of_brandtSystem_windowMap_vendored {p : ℕ} {ι : Type} [Preorder ι] [DecidableEq ι] [IsDirectedOrder ι]
    [Nonempty ι] (S : BrandtSystem p ι) (U : ℝ → (ℝ → ℝ) →ₗ[ℝ] S.Lim)
    (horth : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      S.limForm (U x g) S.photonLim = 0)
    (hweil : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      weilForm x g = -(S.limForm (U x g) (U x g))) :
    _root_.RiemannHypothesis :=
  RH.HodgeRealisation.rh_of_hodgeRealisation
    { N := fun _ => S.Lim
      B := fun _ => S.limForm
      H := fun _ => S.photonLim
      U := U
      symm := fun _ _ => S.limForm_symm_vendored
      pos := fun _ _ => S.photonLim_pos_vendored
      hodge := fun _ _ => S.limit_hodgeHyp_vendored
      orth := horth
      weil_eq := hweil }

end RH.TowerLimit.Wire

namespace RH.PencilGaps.Wire

open RH.WeilParity

/-- For Brandt towers `B` at level `p` and `B'` at level `q`, Mathlib's `RiemannHypothesis` follows from
`WeilCriterion`, a map `ve` into the Brandt module of `B` with `weil (conv g g) = Re ⟪ve g, ve g⟫` for every even test
function `g`, and a map `vo` into the Brandt module of `B'` with `weil (conv g g) = Re ⟪vo g, vo g⟫` for every odd test
function `g`. Proof path: riemannHypothesis_of_eichlerGram_sectors (RH from `WeilCriterion`, archimedean integrability of
convolution squares, and Eichler Gram identities on the even and odd sectors) — archIntegrable_conv supplies the
integrability, so the door needs only the criterion and the two Gram identities. -/
theorem riemannHypothesis_of_eichlerGram_sectors_no_harch_vendored {p q : ℕ} (B : RH.BrandtTower p)
    (B' : RH.BrandtTower q) (hW : WeilCriterion)
    (ve : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hGe : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (ve g) (ve g)).re)
    (vo : (ℝ → ℝ) → (Fin B'.H → ℂ))
    (hGo : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B'.ip (vo g) (vo g)).re) :
    _root_.RiemannHypothesis :=
  RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors B B' hW
    (fun _ hg => RH.FreeItems.archIntegrable_conv hg) ve hGe vo hGo

end RH.PencilGaps.Wire
