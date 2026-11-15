-- rh-lean's own test (2026-11-15; Tom: "this is 305", "yes seth wants ideas for 305"). Seth Schultz's V305 premise is a
-- one-sided subpower bound on a block reader of `Λ − 1` over `[x, w x)`. In this repository the same kind of object is the
-- cross pairing of the stationary Weil form between a fixed smooth piece `u` and a far translate of a second piece `v`
-- (`RH.CrossPairing.weilSB_of_disjoint_kernel`, intake `plans_2026-11-13/levinson_step/`): a sum of `Λ(n) n^{-1/2}` against
-- the cross-correlation `X` of the two pieces, minus the pole and trivial-zero kernel against `X`; for `v` translated by `t`
-- the sum runs over `n` in `[e^{t − a}, e^{t + b}]`, a block `[x, w x)` with `w = e^{a + b}`.
-- This file: if the stationary form is nonnegative at every length (equivalent to RH: `RH.LevinsonEquiv.rh_iff_statPos`,
-- same folder, which cannot be imported together with `CrossPairing`), then that block reader is bounded, uniformly in the
-- translate, by `sqrt (weilS u * weilS v)`: the converse direction of a V305-type statement for smooth kernels.
-- The V305 direction for these kernels (a one-sided bound for two fixed pairs gives RH) is not proved here.
-- Intake only: not built, not in the DAG. Compiled against `.lake/intake_build` (see `levinson_step/test.sh`).
import CrossPairing

set_option autoImplicit false
noncomputable section

namespace RH.Connections.SethCross

open MeasureTheory RH.Thesis RH.LevinsonStep RH.CrossPairing
open scoped ArithmeticFunction

variable {a b t : ℝ} {u v : ℝ → ℝ}

/-- If the stationary Weil form is nonnegative at every length, the pairing between a piece supported in `[0, a]` and any
translate of a piece supported in `[0, b]` obeys Cauchy–Schwarz with the two diagonal values, which do not depend on the
translate. Proof path: Seth Schultz's V305 reader read as a Weil cross pairing; the bound RH gives for it. -/
theorem weilSB_shift_sq_le (hpos : ∀ L : ℝ, 0 < L → StatPos L) (hu : IsBump 0 a u) (hv : IsBump 0 b v)
    (ha : 0 < a) (ht : 0 ≤ t) :
    weilSB u (shift t v) ^ 2 ≤ weilS u * weilS v := by
  have hL : 0 < t + max a b := by
    have := le_max_left a b
    linarith
  have hc : Cross (max a b) (t + max a b) := cross_of_statPos (by linarith) (hpos _ hL)
  have hu' : IsBump 0 (max a b) u := hu.mono le_rfl (le_max_left _ _)
  have hv' : IsBump (t + max a b - max a b) (t + max a b) (shift t v) :=
    (hv.shift t).mono (by simp) (by have := le_max_right a b; linarith)
  have h := hc u (shift t v) hu' hv'
  rwa [weilS_shift hv] at h

/-- The same bound in kernel form: for `t > a` the block sum of `Λ(n) n^{-1/2}` against the cross-correlation of `u` and
the translate of `v`, compensated by the pole and trivial-zero kernel `crossK`, is bounded uniformly in `t`.
Proof path: the reader of Seth Schultz's V305 for a smooth kernel, bounded under positivity at every length. -/
theorem block_reader_sq_le (hpos : ∀ L : ℝ, 0 < L → StatPos L) (hu : IsBump 0 a u) (hv : IsBump 0 b v)
    (ha : 0 < a) (hb : 0 ≤ b) (ht : a < t) :
    ((∫ y in (0:ℝ)..(b + t), crossK y * crossCorr u (shift t v) y)
      - ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * crossCorr u (shift t v) (Real.log (n : ℝ))) ^ 2
      ≤ weilS u * weilS v := by
  have h := weilSB_of_disjoint_kernel hu (hv.shift t) ha.le (by linarith) (by linarith : a < 0 + t)
  rw [sub_zero] at h
  rw [← h]
  exact weilSB_shift_sq_le hpos hu hv ha (by linarith)

/-- **The block reader is a value of the Weil form on a two-piece function.** For `t > a`, the stationary Weil form of
`u + (v translated by t)` is the two diagonal values, which do not depend on `t`, plus twice the compensated block sum.
So a one-sided bound on the block reader is a lower bound for the Weil form on the family `u + shift t v` (the other sign:
on `u - shift t v`, by `v ↦ -v`). Proof path: Seth Schultz's V305 premise for a smooth kernel, read as positivity of the
Weil form on two-piece functions with one piece sliding to infinity. -/
theorem weilS_two_piece (hu : IsBump 0 a u) (hv : IsBump 0 b v) (ha : 0 < a) (hb : 0 ≤ b) (ht : a < t) :
    weilS (fun w => u w + shift t v w) = weilS u + weilS v
      + 2 * ((∫ y in (0:ℝ)..(b + t), crossK y * crossCorr u (shift t v) y)
        - ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * crossCorr u (shift t v) (Real.log (n : ℝ))) := by
  have h := weilSB_of_disjoint_kernel hu (hv.shift t) ha.le (by linarith) (by linarith : a < 0 + t)
  rw [sub_zero] at h
  rw [← h, ← weilS_shift hv t]
  unfold weilSB
  ring

end RH.Connections.SethCross

#print axioms RH.Connections.SethCross.weilS_two_piece
#print axioms RH.Connections.SethCross.weilSB_shift_sq_le
#print axioms RH.Connections.SethCross.block_reader_sq_le
