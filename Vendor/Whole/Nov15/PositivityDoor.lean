-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/PositivityDoor.lean@98c6da18 (whole file, sealed as it is; source sha256 bb75f75f404b3ae7683811f5c64efa4e5afc94fe021731b3ba3fbe5ab65d1024): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-15; Tom: "Go on"). Positivity of the stationary Weil form gives the one-sided bound of the
-- far-pairing door: `weilS (u + v_T) ≥ 0` is `weilSB u v_T ≥ −(weilS u + weilS v)/2`, one side only. Hence
-- `zeta_ne_zero_of_statPos_pair`: stationary positivity at every length gives `ζ(s) ≠ 0` at every `s` with `Re s > ½` where
-- the multiplier of some pair of short pieces does not vanish. No explicit formula is used: the form's definition (through
-- `RH.CrossPairing.weilSB_of_disjoint_kernel`), Abel summation and Landau's theorem. What is not here: that every zero
-- is seen by some pair (the multiplier in terms of the pieces' transforms). Compile against `.lake/intake_build`.
-- Intake only: not built, not in the DAG.
import Vendor.Whole.Nov15.FarPairingDoor

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep

/-- **Positivity gives the one-sided bound.** If the stationary Weil form is nonnegative at every length, then for pieces
`u` on `[0, a]`, `v` on `[0, b]` and every translate `T ≥ 0`:
`−weilSB u (shift T v) ≤ (weilS u + weilS v)/2`. Proof path: the two-piece function `u + v_T` is one test function. -/
theorem neg_weilSB_le_of_statPos (hpos : ∀ L : ℝ, 0 < L → StatPos L) {a b : ℝ} {u v : ℝ → ℝ}
    (hu : IsBump 0 a u) (hv : IsBump 0 b v) (ha : 0 < a) (hb : 0 < b) {T : ℝ} (hT : 0 ≤ T) :
    -weilSB u (shift T v) ≤ (weilS u + weilS v) / 2 := by
  have hL : 0 < a + T + b := by linarith
  have hu' : IsBump 0 (a + T + b) u := hu.mono le_rfl (by linarith)
  have hv' : IsBump 0 (a + T + b) (shift T v) := (hv.shift T).mono (by linarith) (by linarith)
  have hsum := hpos (a + T + b) hL _ (hu'.add hv')
  have hsh := weilS_shift hv T
  unfold weilSB
  rw [hsh]
  linarith

/-- **Stationary positivity gives a zero-free point wherever a pair's multiplier is nonzero.** If the stationary Weil form
is nonnegative at every length, then for smooth pieces `u` on `[0, a]`, `v` on `[0, b]` with `a + b + 2δ < log 2`,
`ζ(s) ≠ 0` at every `s` with `Re s > ½` where the pair's multiplier does not vanish.
Proof path: positivity ⇒ RH by Landau's theorem instead of the explicit formula; the form the `ℚ(i)` and `ℚ(√−3)` routes
need for their Weil criterion. -/
theorem zeta_ne_zero_of_statPos_pair (hpos : ∀ L : ℝ, 0 < L → StatPos L) {a b δ : ℝ} {u v : ℝ → ℝ}
    (hu : IsBump 0 a u) (hv : IsBump 0 b v) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hlen : a + b + 2 * δ < Real.log 2) (s : ℂ) (hs : 1 / 2 < s.re)
    (hK : dilMult (kap (crossCorr u v) (crossCorr u (deriv v)) (a + δ)) (Real.exp (a + b + 2 * δ)) s ≠ 0) :
    riemannZeta s ≠ 0 := by
  have he : 0 < (s.re - 1 / 2) / 2 := by linarith
  have hpu : 0 ≤ weilS u := hpos a ha u hu
  have hpv : 0 ≤ weilS v := hpos b hb v hv
  refine zeta_ne_zero_of_oneSided_far hu hv ha hb hδ hlen (-1) (Or.inr rfl) ((s.re - 1 / 2) / 2) he
    ⟨(weilS u + weilS v) / 2, 1, fun x hx => ?_⟩ s (by linarith) hK
  have hT : 0 ≤ Real.log x + (a + δ) := by
    have := Real.log_nonneg hx
    linarith
  have h1 := neg_weilSB_le_of_statPos hpos hu hv ha hb hT
  have hxe : 1 ≤ x ^ ((s.re - 1 / 2) / 2) := Real.one_le_rpow hx he.le
  have h2 : (weilS u + weilS v) / 2 ≤ (weilS u + weilS v) / 2 * x ^ ((s.re - 1 / 2) / 2) :=
    le_mul_of_one_le_right (by linarith) hxe
  linarith

end RH.OneSided

#print axioms RH.OneSided.neg_weilSB_le_of_statPos
#print axioms RH.OneSided.zeta_ne_zero_of_statPos_pair
