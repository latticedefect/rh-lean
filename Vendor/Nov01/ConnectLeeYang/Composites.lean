-- VENDORED from intake/raw/plans_2026-11-01/connect_leeyang/Composites.lean@3fa75e06 (whole file; commit 3fa75e06, the stage door through the hub, and onto widen_core): the module laid out at Gate A as Plans.Nov01.ConnectLeeYang.Composites, minus the
-- declarations frozen in [], namespaces {'ClassicalRH.LeeYang': 'RH.Ruelle', 'ClassicalRH.BrandtData': 'RH.Ruelle.BrandtData', 'RHClose.PrimonFerromagnet': 'RH.Ruelle.PrimonFerromagnet'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit35. Do not edit; regenerate.
import Definitions.Def_RH_Hub
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_LeeYangHurwitz_Stage
import Theorems.Thm_RH_Hub_hub
import Theorems.Thm_RH_LeeYangHurwitz_riemannHypothesis_of_leeYang_stages
import Theorems.Thm_RH_Hurwitz_ne_zero_of_zeroFree_limit
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Vendor.Nov01.WidenCore

/-!
# Composites — sealed theorems composed; each is a composition, not new mathematics

* `leaf_of_leeYang_stages_vendored`, `photonFree_of_leeYang_stages_vendored`, `stability_of_leeYang_stages_vendored`,
  `widenCore_of_leeYang_stages_vendored`: the Lee–Yang stage door, pushed through the sealed hub to photon-free positivity /
  weilForm positivity / the widening core.
* `widen_core_iff_riemannHypothesis_vendored`: the sealed `widen_core` hypothesis is *equivalent* to RH (so it is RH-strength).
* `L_ne_zero_of_stages_vendored`: under the stage hypotheses the limit `L` is zero-free on `Re s > 1/2`.
-/

namespace RH.ConnectLeeYang

open Filter RH.Thesis

section
variable (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p)
  (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
  (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
  (hconv : TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) L atTop {s : ℂ | 1 / 2 < s.re})
include ha hL hL2 hLζ hconv

theorem leaf_of_leeYang_stages_vendored : RH.Hub.Leaf :=
  RH.Hub.leaf_iff_mathlibRH.2 (RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages a ha L hL hL2 hLζ hconv)

theorem photonFree_of_leeYang_stages_vendored : RH.Thesis.PhotonFree.PhotonFreePositivity :=
  RH.Hub.leaf_iff_photonFree.1 (leaf_of_leeYang_stages_vendored a ha L hL hL2 hLζ hconv)

theorem stability_of_leeYang_stages_vendored : StabilityHypothesis :=
  RH.Hub.leaf_iff_stability.1 (leaf_of_leeYang_stages_vendored a ha L hL hL2 hLζ hconv)

/-- the sealed `widen_core` hypothesis, discharged by the Lee–Yang stage hypotheses. -/
theorem widenCore_of_leeYang_stages_vendored :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  intro n hn _ g hg hM
  have hpf := photonFree_of_leeYang_stages_vendored a ha L hL hL2 hLζ hconv
  have hlevel : RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := fun g hg hM =>
    hpf _ (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
              linarith) g hg hM
  exact (RH.Stitch.TransferStep.widen_core_iff hn).2 hlevel g hg hM

/-- under the stage hypotheses `L` has no zero on `Re s > 1/2` (sealed Hurwitz). -/
theorem L_ne_zero_of_stages_vendored : ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0 :=
  RH.Hurwitz.ne_zero_of_zeroFree_limit L hL hL2 (RH.LeeYangHurwitz.stage a)
    (fun N => RH.LeeYangHurwitz.stage_differentiableOn a ha N)
    (fun N _ hs => RH.LeeYangHurwitz.stage_ne_zero a ha N hs) hconv
end

/-- **`widen_core` is exactly RH.**  (⇒ sealed `riemannHypothesis_of_widen_core_vendored`; ⇐ hub + `widen_core_iff`.) -/
theorem widen_core_iff_riemannHypothesis_vendored :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      _root_.RiemannHypothesis := by
  constructor
  · exact RH.Stitch.riemannHypothesis_of_widen_core_vendored
  · intro h n hn _ g hg hM
    have hpf := RH.Hub.leaf_iff_photonFree.1 (RH.Hub.leaf_iff_mathlibRH.2 h)
    have hlevel : RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := fun g hg hM =>
      hpf _ (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                linarith) g hg hM
    exact (RH.Stitch.TransferStep.widen_core_iff hn).2 hlevel g hg hM

end RH.ConnectLeeYang
