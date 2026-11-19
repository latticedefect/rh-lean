-- VENDORED from intake/raw/plans_2026-11-19/heat_step/HeatStep.lean@cb334ec3c (whole file, sealed as it is; source sha256 62277ba6598430d92fc5e8d5a193d8897ad0d1ad0b22702ffc64ba2ae1f3fd89): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov05.EFBridge
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_RungRoute_xiDivisor_nonneg
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four

/-!
# Heat per step: each zero pair pays its heat with its own cold

On a window `g` a zero `ρ` of `ξ` pays `coshPart g ρ² − sinhPart g ρ²` into the Weil form (the sealed
`RH.EFBridge.offLineSum_eq`). The cold of the pair is `coshPart g ρ²`; its heat is `sinhPart g ρ²`, carried by
`sinh((Re ρ − ½) t)`, which is zero exactly on the critical line. `PaysHeatAt x` says that on every photon-free window of
level `x` every zero off the line pays its heat with its own cold. Then the Weil form is nonnegative there
(`weilForm_nonneg_of_paysHeat`), positivity holds at that level (`pfLevel_of_paysHeat`), and at every integer level from 4
on it gives the Riemann hypothesis (`riemannHypothesis_of_paysHeat`); the Riemann hypothesis gives it back at every level,
since then no zero is off the line (`paysHeat_of_rh`, `rh_iff_paysHeat`). This is the zeta form of the walk's heat per flip,
where the bound of Ramanujan is exactly that one averaged half-step gives up at least the squared velocity of its pair.
-/

set_option autoImplicit false
noncomputable section

namespace RH.HeatStep

open RH.Thesis RH.Thesis.Xi RH.EFBridge

/-- The heat of the zero `ρ` on the window `g`: `sinhPart g ρ²`, the part of its payment carried by
`sinh((Re ρ − ½) t)`. It is the cost the heat-per-step route asks each pair to cover. -/
def heat (g : ℝ → ℝ) (ρ : ℂ) : ℝ := sinhPart g ρ ^ 2

/-- The cold of the zero `ρ` on the window `g`: `coshPart g ρ²`, the part of its payment carried by
`cosh((Re ρ − ½) t)`. It is what the heat-per-step route lets each pair spend on its heat. -/
def cold (g : ℝ → ℝ) (ρ : ℂ) : ℝ := coshPart g ρ ^ 2

/-- At level `x`, on every window `g` of that level with pole moment zero, every zero of `ξ` off the critical line has
heat at most its cold. It is the open input of the heat-per-step route at one level. -/
def PaysHeatAt (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    ∀ u : XiZeros, u.val.re ≠ 1 / 2 → heat g u.val ≤ cold g u.val

/-- If every zero off the line pays its heat at level `x > 1`, the Weil form is nonnegative on every window of level `x`
with pole moment zero: the zeros on the line pay squares and those off it pay cold minus heat. A step of the
heat-per-step route. -/
theorem weilForm_nonneg_of_paysHeat {x : ℝ} (hx : 1 < x) (h : PaysHeatAt x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hp : poleMoment g = 0) : 0 ≤ weilForm x g := by
  rw [weilForm_eq_onLine_add_offLine hx hg]
  refine add_nonneg (tsum_nonneg fun u => ?_) ?_
  · split_ifs
    · exact mul_nonneg (RH.RungRoute.xiDivisor_nonneg u) (sq_nonneg _)
    · simp
  · rw [offLineSum_eq hg]
    refine tsum_nonneg fun u => ?_
    split_ifs with hre
    · exact le_rfl
    · exact mul_nonneg (RH.RungRoute.xiDivisor_nonneg u) (sub_nonneg.2 (h g hg hp u hre))

/-- If every zero off the line pays its heat at level `x > 1`, photon-free positivity holds at level `x`. A step of the
heat-per-step route. -/
theorem pfLevel_of_paysHeat {x : ℝ} (hx : 1 < x) (h : PaysHeatAt x) : RH.Thesis.Transfer.PFLevel x :=
  fun _ hg hp => weilForm_nonneg_of_paysHeat hx h hg hp

/-- **The heat-per-step door.** If at every integer level `n ≥ 4` every zero of `ξ` off the critical line pays its heat
with its own cold on every photon-free window of that level, then Mathlib's `RiemannHypothesis` holds. The door of the
heat-per-step route, through `riemannHypothesis_of_pfLevel_ge_four`; its open input is `PaysHeatAt n` for `n ≥ 4`. -/
theorem riemannHypothesis_of_paysHeat (h : ∀ n : ℕ, 4 ≤ n → PaysHeatAt n) : _root_.RiemannHypothesis :=
  RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four fun n hn =>
    pfLevel_of_paysHeat (by exact_mod_cast (show 1 < n by omega)) (h n hn)

/-- Under the Riemann hypothesis every zero of `ξ` is on the critical line, so every zero pays its heat at every level
(there is no zero off the line). The converse of the heat-per-step door. -/
theorem paysHeat_of_rh (hRH : _root_.RiemannHypothesis) (x : ℝ) : PaysHeatAt x := by
  intro g _ _ u hre
  exfalso
  apply hre
  obtain ⟨hz, h0, h1⟩ := (xi_zero_iff u.val).1 u.property
  refine hRH u.val hz ?_ ?_
  · rintro ⟨n, hn⟩
    have : (u.val).re = -2 * ((n : ℝ) + 1) := by rw [hn]; simp
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rintro h1'
    rw [h1'] at h1
    norm_num at h1

/-- Mathlib's `RiemannHypothesis` holds exactly when, at every integer level `n ≥ 4`, every zero of `ξ` off the line pays
its heat with its own cold on every photon-free window. The heat-per-step route as an equivalence. -/
theorem rh_iff_paysHeat : _root_.RiemannHypothesis ↔ ∀ n : ℕ, 4 ≤ n → PaysHeatAt n :=
  ⟨fun hRH n _ => paysHeat_of_rh hRH n, riemannHypothesis_of_paysHeat⟩

end RH.HeatStep

#print axioms RH.HeatStep.weilForm_nonneg_of_paysHeat
#print axioms RH.HeatStep.riemannHypothesis_of_paysHeat
#print axioms RH.HeatStep.rh_iff_paysHeat
