-- VENDORED from intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean@9e6d9f73 (whole file; commit 9e6d9f73, the doors of the null-window, rung, photon and band results): the module laid out at Gate A as Plans.Nov10.RouteDoors, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit60. Do not edit; regenerate.
import Theorems.Thm_RH_Connections_NullWindow_null_vector_euler_lagrange
import Theorems.Thm_RH_Connections_NullWindow_null_vector_critical
import Theorems.Thm_RH_Connections_NullWindow_route1_skeleton
import Theorems.Thm_RH_Connections_rungMap_iff_zeroFree
import Theorems.Thm_RH_Connections_rungMap_mono
import Theorems.Thm_RH_Connections_rungMap_all_iff_rh
import Theorems.Thm_RH_Connections_photonTower_of_zeroFree
import Theorems.Thm_RH_Connections_renormalizedTower_of_zeroFree
import Theorems.Thm_RH_PhotonSector_riemannHypothesis_of_photonTower
import Theorems.Thm_RH_PhotonRenorm_riemannHypothesis_of_renormalized
import Theorems.Thm_RH_LevelThree_Band_Wire_pfLevel_of_le_seven_halves
import Theorems.Thm_RH_Paths_FirstFailure_rh_of_allLevels

/-!
# The doors of the null-window, rung, photon and band results

Each door puts a sealed result on a route: the null-window analysis (if RH fails, a critical level, a null vector there,
its Euler–Lagrange equation) gives RH from the absence of each object it produces; the rung map at the bottom rung gives
every rung; zero-freeness of `regularizedL` gives the two photon towers; positivity on the band `(1, 7/2]` leaves only the
levels `n ≥ 4` of `rh_of_allLevels`.
-/

namespace RH.Connections.NullWindow.Wire

open RH.Thesis RH.Connections.NullWindow

/-- Mathlib's `RiemannHypothesis` follows if no `n ≥ 2` has a critical level `y*` in `[n, n + 1]` (`PosAt n y` for
`n ≤ y ≤ y*`, `¬ PosAt n y` for `y > y*`) carrying an even square-integrable `g*` vanishing outside
`[−log y*/2, log y*/2]` with `∫ g*² = 1`, `poleMoment g* = 0`, `cosTransform g* ^ 2 * archKernel` integrable on `(0, ∞)`,
`weilForm n g* = 0`, the weak Euler–Lagrange equation `weilB n g* h = 0` on every pole-free window `h` of level `y*`, and
pole-free windows `f_j` of level `y*` converging to it in `L²` with `weilForm n f_j → 0`. Proof path: the null-window
route — the object null_vector_euler_lagrange produces from a failure of RH; showing it cannot exist is the route's open
input. -/
theorem riemannHypothesis_of_no_euler_lagrange_null_vector_vendored
    (h : ¬ ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y : ℝ, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y) ∧ (∀ y : ℝ, ystar < y → ¬ PosAt n y) ∧
      ∃ gs : ℝ → ℝ, MeasureTheory.MemLp gs 2 MeasureTheory.volume ∧ (∀ w, gs (-w) = gs w) ∧
        (∀ w, Real.log ystar / 2 < |w| → gs w = 0) ∧ ∫ w, gs w ^ 2 = 1 ∧ poleMoment gs = 0 ∧
        MeasureTheory.IntegrableOn (fun τ => cosTransform gs τ ^ 2 * archKernel τ) (Set.Ioi 0) MeasureTheory.volume ∧
        weilForm (n : ℝ) gs = 0 ∧
        (∀ h : ℝ → ℝ, IsWindow ystar h → poleMoment h = 0 →
          MeasureTheory.IntegrableOn (fun τ => cosTransform gs τ * cosTransform h τ * archKernel τ) (Set.Ioi 0)
            MeasureTheory.volume ∧ weilB (n : ℝ) gs h = 0) ∧
        ∃ f : ℕ → ℝ → ℝ, (∀ j, IsWindow ystar (f j) ∧ poleMoment (f j) = 0) ∧
          Filter.Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun j => weilForm (n : ℝ) (f j)) Filter.atTop (nhds 0)) :
    _root_.RiemannHypothesis :=
  by_contra fun hRH => h (null_vector_euler_lagrange hRH)

/-- Mathlib's `RiemannHypothesis` follows if no `n ≥ 2` has a critical level `y*` in `[n, n + 1]` carrying an even
square-integrable `g*` vanishing outside `[−log y*/2, log y*/2]` with `∫ g*² = 1`, `poleMoment g* = 0`,
`cosTransform g* ^ 2 * archKernel` integrable on `(0, ∞)`, `weilForm n g* = 0`, and pole-free windows `f_j` of level
`y*` converging to it in `L²` with `weilForm n f_j → 0`. Proof path: the null-window route — the null vector
null_vector_critical produces from a failure of RH, before its Euler–Lagrange equation. -/
theorem riemannHypothesis_of_no_critical_null_vector_vendored
    (h : ¬ ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y : ℝ, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y) ∧ (∀ y : ℝ, ystar < y → ¬ PosAt n y) ∧
      ∃ gs : ℝ → ℝ, MeasureTheory.MemLp gs 2 MeasureTheory.volume ∧ (∀ w, gs (-w) = gs w) ∧
        (∀ w, Real.log ystar / 2 < |w| → gs w = 0) ∧ ∫ w, gs w ^ 2 = 1 ∧ poleMoment gs = 0 ∧
        MeasureTheory.IntegrableOn (fun τ => cosTransform gs τ ^ 2 * archKernel τ) (Set.Ioi 0) MeasureTheory.volume ∧
        weilForm (n : ℝ) gs = 0 ∧
        ∃ f : ℕ → ℝ → ℝ, (∀ j, IsWindow ystar (f j) ∧ poleMoment (f j) = 0) ∧
          Filter.Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun j => weilForm (n : ℝ) (f j)) Filter.atTop (nhds 0)) :
    _root_.RiemannHypothesis :=
  by_contra fun hRH => h (null_vector_critical hRH)

/-- Mathlib's `RiemannHypothesis` follows if no `n ≥ 2` has a critical level `y*` in `[n, n + 1]` (`PosAt n y` for
`n ≤ y < y*`, `¬ PosAt n y` for `y > y*`) at which every level `y` with `PosAt n y` makes each pole-free window `g*` of
level `y` with `weilForm n g* = 0` satisfy `weilB n g* h = 0` for every pole-free window `h` of level `y`. Proof path:
the null-window route — route1_skeleton, the critical level with the orthogonality of null windows, from a failure of RH. -/
theorem riemannHypothesis_of_no_route1_skeleton_vendored
    (h : ¬ ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y : ℝ, (n : ℝ) ≤ y → y < ystar → PosAt n y) ∧ (∀ y : ℝ, ystar < y → ¬ PosAt n y) ∧
      ∀ y : ℝ, PosAt n y → ∀ gs : ℝ → ℝ, IsWindow y gs → poleMoment gs = 0 → weilForm (n : ℝ) gs = 0 →
        ∀ h : ℝ → ℝ, IsWindow y h → poleMoment h = 0 → weilB (n : ℝ) gs h = 0) :
    _root_.RiemannHypothesis :=
  by_contra fun hRH => h (route1_skeleton hRH)

end RH.Connections.NullWindow.Wire

namespace RH.Connections.Wire

/-- Mathlib's `RiemannHypothesis` from the rung map at the bottom rung `D = 2`. Proof path: rungMap_all_iff_rh (the rung
map at every rung `2 < D ≤ 4` is RH) — the maps go up the ladder (rungMap_mono), so the bottom rung gives them all. -/
theorem riemannHypothesis_of_rungMap_two_vendored (h : RH.RungRoute.RungMap 2) : _root_.RiemannHypothesis :=
  RH.Connections.rungMap_all_iff_rh.mp fun _ hD _ => RH.Connections.rungMap_mono h hD.le

/-- Mathlib's `RiemannHypothesis` if every zero `u` of `ξ` (`XiZeros`) has real part at most `2/4`. Proof path:
rungMap_all_iff_rh — the zero-free half-plane `Re s > 2/4` is the rung map at `D = 2` (rungMap_iff_zeroFree). -/
theorem riemannHypothesis_of_xiZeros_re_le_vendored (h : ∀ u : RH.Thesis.Xi.XiZeros, u.1.re ≤ 2 / 4) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_rungMap_two_vendored ((RH.Connections.rungMap_iff_zeroFree 2).mpr h)

/-- Mathlib's `RiemannHypothesis` if `regularizedL s ≠ 0` for every `s` with `Re s > 1/2`. Proof path:
riemannHypothesis_of_photonTower (an eventually zero-free photon tower implies RH) — the constant tower
(photonTower_of_zeroFree). -/
theorem riemannHypothesis_of_regularizedL_ne_zero_vendored
    (h : ∀ s ∈ RH.PhotonSector.U, RH.PhotonSector.regularizedL s ≠ 0) : _root_.RiemannHypothesis :=
  (RH.Connections.photonTower_of_zeroFree h).elim RH.PhotonSector.riemannHypothesis_of_photonTower

/-- Mathlib's `RiemannHypothesis` if `regularizedL s ≠ 0` for every `s` with `Re s > 1/2`, through the renormalized
tower. Proof path: riemannHypothesis_of_renormalized (a renormalized tower with eventually zero-free levels implies RH) —
the constant renormalized tower (renormalizedTower_of_zeroFree). -/
theorem riemannHypothesis_of_regularizedL_ne_zero_renormalized_vendored
    (h : ∀ s ∈ RH.PhotonSector.U, RH.PhotonSector.regularizedL s ≠ 0) : _root_.RiemannHypothesis :=
  (RH.Connections.renormalizedTower_of_zeroFree h).elim RH.PhotonRenorm.riemannHypothesis_of_renormalized

end RH.Connections.Wire

namespace RH.LevelThree.Band.Wire

/-- Mathlib's `RiemannHypothesis` from photon-free positivity `PFLevel n` at every integer level `n ≥ 4`. Proof path:
rh_of_allLevels (photon-free positivity at every integer level `n ≥ 2` implies RH) — the levels `2` and `3` lie in the
band `(1, 7/2]` (pfLevel_of_le_seven_halves), so only `n ≥ 4` is left. -/
theorem riemannHypothesis_of_pfLevel_ge_four_vendored (h : ∀ n : ℕ, 4 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn => by
    by_cases h3 : n ≤ 3
    · exact pfLevel_of_le_seven_halves (by exact_mod_cast (show 1 < n by omega))
        (by have : (n : ℝ) ≤ 3 := by exact_mod_cast h3
            linarith)
    · exact h n (by omega)

end RH.LevelThree.Band.Wire
