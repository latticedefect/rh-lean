-- VENDORED from intake/raw/plans_2026-11-05/hammer/GalerkinStep.lean@c7492c41 (whole file; commit c7492c41, Schur/Galerkin coercivity step): the module laid out at Gate A as Plans.Nov05.Hammer.GalerkinStep, minus the
-- declarations frozen in [], namespaces {'RH.Plans.Hammer': 'RH.Hammer', 'SonnetGrind.SquareWave': 'RH.SquareWave'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit36. Do not edit; regenerate.
import Mathlib

-- Intake (not built), 2026-11-05: scratch file work_hammer/GalerkinStep.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Hammer.GalerkinStep; `#print axioms` lines dropped.

namespace RH.Hammer.GalerkinStep

/-! The Galerkin step of a positivity certificate: a quadratic form that is coercive on a finite part and on its
complement, with a cross term below the geometric mean of the two margins, is nonnegative. -/

/-- **2×2 Schur step.** `m x² − 2β x y + c y² ≥ 0` when `m, c ≥ 0` and `β² ≤ m c`. -/
theorem schur_two_vendored {m c β x y : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (hβ : β ^ 2 ≤ m * c) :
    0 ≤ m * x ^ 2 - 2 * β * x * y + c * y ^ 2 := by
  rcases eq_or_lt_of_le hm with h0 | hpos
  · subst h0
    have : β = 0 := by nlinarith [sq_nonneg β]
    subst this; nlinarith [sq_nonneg y]
  · have key : m * (m * x ^ 2 - 2 * β * x * y + c * y ^ 2) = (m * x - β * y) ^ 2 + (m * c - β ^ 2) * y ^ 2 := by ring
    have : 0 ≤ (m * x - β * y) ^ 2 + (m * c - β ^ 2) * y ^ 2 := by
      have := sq_nonneg (m * x - β * y); have := sq_nonneg y; nlinarith
    rw [← key] at this
    exact (mul_nonneg_iff_of_pos_left hpos).mp this

/-- **Galerkin positivity.** For a quadratic form `Q = B(·,·)` on a real vector space split as `u = v + r`, if
`Q v ≥ m‖v‖²`, `Q r ≥ c‖r‖²` and `|B v r| ≤ β ‖v‖ ‖r‖` with `β² ≤ m c`, then `Q u ≥ 0`. -/
theorem galerkin_nonneg_vendored {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsym : ∀ a b, B a b = B b a) (nv nr : ℝ) (v r : E) {m c β : ℝ}
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hβ : β ^ 2 ≤ m * c) (hnv : 0 ≤ nv) (hnr : 0 ≤ nr)
    (hQv : m * nv ^ 2 ≤ B v v) (hQr : c * nr ^ 2 ≤ B r r) (hX : |B v r| ≤ β * nv * nr) :
    0 ≤ B (v + r) (v + r) := by
  have hexp : B (v + r) (v + r) = B v v + 2 * B v r + B r r := by
    simp only [map_add, LinearMap.add_apply]; rw [hsym r v]; ring
  rw [hexp]
  have h2 := schur_two_vendored (x := nv) (y := nr) hm hc hβ
  have : -(β * nv * nr) ≤ B v r := (abs_le.mp hX).1
  nlinarith

end RH.Hammer.GalerkinStep
