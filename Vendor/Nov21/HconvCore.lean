-- VENDORED from intake/raw/plans_2026-11-21/hconv/HconvCore.lean@d15c74e78 (whole file; commit d15c74e78, plans 2026-11-21/hconv: HconvCore): the module laid out at Gate A as Plans.Nov21.HconvCore, minus the
-- declarations frozen in ['Def_U64_HconvCore'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Nov20.FirstRung
import Theorems.Thm_RH_Connections_thesisRH_iff_rh
import Vendor.Whole.Nov19.CoinDoor
import Definitions.Def_U64_HconvCore

/-!
# HconvCore: what the deficit doors' convergence `hconv` is

Tom, 2026-11-21: "okay so solve the hconv".

The deficit doors (`RH.BrandtLatch.riemannHypothesis_of_deficit_limit`, `riemannHypothesis_of_pencil_limit`,
`RH.FLTRamanujan.Levels.rh_of_flt_deficit_limit`) take forms nonnegative on pole-free windows (the levels' pencils, at
every level by `ramanujan_every_level`) and ask them to converge to `ζ`'s deficit `4q·W(v) − W(T_q v)`.

* `hconv_iff_ramanujanAt`: forms nonnegative on the side conditions that converge to `ζ`'s deficit exist exactly when
  `RamanujanAt q` holds; `hconv_iff_rh`: exactly when RH holds. The convergence carries all of RH; the nonnegativity of
  the levels carries none of it.
* `hconv_two_of_lt_five`: on levels `1 < y < 5` at `q = 2` the convergence holds, by the record's first rung
  (`RH.LatchClose.FirstRung.zetaDeficit_two_nonneg_of_lt_five`).
* `pointValue_not_hconv`: a map that sees a window only through its values at `log m` (`m ≥ 2`), as the thesis's
  witness coefficients `cCoef` do, cannot converge to `ζ`'s deficit at `q = 2` on any nonzero side window of level
  `4 < y < 5`: those values are all `0` there (`cCoef_eq_zero_first_rung`) while the deficit is at least `½ ∫ v²`
  (`zetaDeficit_two_ge`).
* `hconv_iff_coin_pays`: the convergence is the coin door's input: at every height the coin `Λ(½ + it)` pays every zero
  the phase owes (`RH.CoinDoor.rh_iff_coin_pays`).
* `intertwining_hconv_rh`: the realisation door's convergence alone (inner products, nonnegative, converging to `W` on
  every window) gives RH; its intertwining and cusp hypotheses are not used.

On the proof path: the open input of the deficit and realisation doors, stated as what it is.
-/

set_option autoImplicit false
noncomputable section

namespace RH.HconvCore

open Filter Topology RH.Thesis RH.BrandtLatch RH.BoundGivesHeat RH.LatchClose




open Classical in
/-- **The convergence is the window bound at `q`.** Forms nonnegative on the side conditions converging to `ζ`'s
deficit exist exactly when `RamanujanAt q` holds (for `⇐`, the deficit itself, constant in `k`). -/
theorem hconv_iff_ramanujanAt (q : ℕ) : DeficitLimit q ↔ RamanujanAt q := by
  constructor
  · rintro ⟨D, hD, hconv⟩
    exact ramanujanAt_of_deficit_limit D hD hconv
  · intro h
    refine ⟨fun _ y v => if 1 < y ∧ IsWindow y v ∧ IsWindow y (RH.NaturalHodge.heckeW q v) ∧ poleMoment v = 0
        then zetaDeficit q y v else 0, ?_, ?_⟩
    · intro k y v hy hv hTv hm
      simp only [hy, hv, hTv, hm, and_self, if_true]
      unfold zetaDeficit
      linarith [h y hy v hv hTv hm]
    · intro y v hy hv hTv hm
      simp only [hy, hv, hTv, hm, and_self, if_true]
      exact tendsto_const_nhds

/-- **The convergence is RH.** At any prime `q`. -/
theorem hconv_iff_rh_vendored {q : ℕ} (hq : q.Prime) : DeficitLimit q ↔ _root_.RiemannHypothesis :=
  (hconv_iff_ramanujanAt q).trans (rh_iff_ramanujanAt hq).symm

/-- **The convergence is the coin paying.** At any prime `q`, forms nonnegative on the side conditions converge to `ζ`'s
deficit exactly when at every height `T ≥ 0` the zeros of `ζ` in the strip up to `T` are no more in number than the zeros
of the coin `Λ(½ + it)` in `[−T, T]`. -/
theorem hconv_iff_coin_pays {q : ℕ} (hq : q.Prime) :
    DeficitLimit q ↔ ∀ T : ℝ, 0 ≤ T → (RH.CoinDoor.Owed T).encard ≤ (RH.CoinDoor.Paid T).encard :=
  (hconv_iff_rh_vendored hq).trans RH.CoinDoor.rh_iff_coin_pays

/-- **The first rung of the convergence.** At `q = 2`, on the side conditions at level `1 < y < 5`, the deficit is
nonnegative, so the constant forms converge: the record's first rung supplies `hconv` there. -/
theorem hconv_two_of_lt_five :
    ∃ D : ℕ → ℝ → (ℝ → ℝ) → ℝ,
      (∀ k y v, y < 5 → Side 2 y v → 0 ≤ D k y v) ∧
      (∀ y v, y < 5 → Side 2 y v → Tendsto (fun k => D k y v) atTop (𝓝 (zetaDeficit 2 y v))) :=
  ⟨fun _ y v => zetaDeficit 2 y v, fun _ _ _ hy5 h => FirstRung.zetaDeficit_two_nonneg_of_lt_five hy5 h,
    fun _ _ _ _ => tendsto_const_nhds⟩

/-- **A point-value map cannot converge on the first rung.** If forms `D k y v` see `v` only through the values
`v (log m)`, `m ≥ 2` (equal values give equal forms), and vanish at `v = 0`, then on every side window of level
`4 < y < 5` at `q = 2` they are `0`, so if they converge to `ζ`'s deficit there, `∫ v² = 0`. -/
theorem pointValue_not_hconv (D : ℕ → ℝ → (ℝ → ℝ) → ℝ)
    (hfac : ∀ k y v v', (∀ m : ℕ, 2 ≤ m → v (Real.log m) = v' (Real.log m)) → D k y v = D k y v')
    (h0 : ∀ k y, D k y (fun _ => 0) = 0) {y : ℝ} (hy4 : 4 < y) (hy5 : y < 5) {v : ℝ → ℝ} (h : Side 2 y v)
    (hconv : Tendsto (fun k => D k y v) atTop (𝓝 (zetaDeficit 2 y v))) :
    ∫ w, v w ^ 2 = 0 := by
  have hpt : ∀ m : ℕ, 2 ≤ m → v (Real.log m) = 0 := by
    intro m hm
    obtain ⟨-, hv, hTv, -⟩ := h
    have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hly : Real.log y < 4 * Real.log 2 := by
      have := Real.log_lt_log (by linarith) (show y < 16 by linarith)
      rwa [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at this
    have hlm : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    exact FirstRung.support_of_side_vendored hv hTv _ (by rw [abs_of_pos (by linarith)]; linarith)
  have hzero : ∀ k, D k y v = 0 := fun k => by
    rw [hfac k y v (fun _ => 0) (fun m hm => by simp [hpt m hm]), h0]
  have hD : zetaDeficit 2 y v = 0 := by
    have := hconv.congr hzero
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hge := FirstRung.zetaDeficit_two_ge hy4 hy5 h
  have hE : 0 ≤ ∫ w, v w ^ 2 := MeasureTheory.integral_nonneg fun w => sq_nonneg (v w)
  linarith

/-- **The realisation door's convergence alone gives RH.** Nonnegative numbers `N k y v` (inner products) converging
to `W(v)` on every window of every level `y > 1` give the stability hypothesis, hence RH; no intertwining and no cusp
condition is used. -/
theorem intertwining_hconv_rh_vendored (N : ℕ → ℝ → (ℝ → ℝ) → ℝ) (hN : ∀ k y v, 0 ≤ N k y v)
    (hconv : ∀ y v, 1 < y → IsWindow y v → Tendsto (fun k => N k y v) atTop (𝓝 (weilForm y v))) :
    _root_.RiemannHypothesis :=
  RH.Connections.thesisRH_iff_rh.1 <| RH.Thesis.TheSwing.stability_iff_rh.1 fun x hx g hg =>
    ge_of_tendsto' (hconv x g hx hg) fun k => hN k x g

end RH.HconvCore
