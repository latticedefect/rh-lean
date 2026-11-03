-- VENDORED from intake/raw/plans_2026-11-02/lax_milgram/LaxMilgram.lean@8931fbe1 (whole file; commit 8931fbe1, Lax-Milgram on a real Hilbert space): the module laid out at Gate A as Plans.Nov02.LaxMilgram, minus the
-- declarations frozen in [], namespaces {'RH.Plans.BerryKeating': 'RH.BerryKeating', 'RH.Plans.LaxMilgram': 'RH.LaxMilgram', 'RH.Plans.LPMargin': 'RH.LPMargin'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit30. Do not edit; regenerate.
import Mathlib

/-!
# Lax–Milgram, and what it gives the wall (2026-11-02)
Tom: "its from prove to me", "wait you had some pretty big inputs on the wall", "can you just add it to your intake".

* `lax_milgram_vendored`: the Prove2me "famous theorems" statement, closed by Mathlib's `IsCoercive.continuousLinearEquivOfBilin`
  (not uploaded; that needs Tom's yes).
* `operator_of_coercive_vendored`: from a coercive continuous bilinear form `B` on a real Hilbert space, the operator `T` with
  `⟪T v, w⟫ = B v w`, invertible, with the coercivity margin `C‖v‖² ≤ ⟪T v, v⟫`.
* `norm_realisation_of_coercive_vendored`: a coercive form is a squared norm through that operator's pairing — `B v v ≥ C‖v‖²` and
  `B v v = 0 ↔ v = 0`, so `v ↦ √(B v v)` is a norm equivalent to the Hilbert norm.

What it gives the wall, straight. The `SpecZCohomology` / `HodgeRealisation` object is "the Weil form as a squared norm through an
operator". Lax–Milgram BUILDS that operator from coercivity of the (photon-free, completed) Weil form — and coercivity is a margin
version of Weil positivity, so the hypothesis is RH-strength: it runs from positivity to the operator, like the abstract converse
`rh_iff_nonempty_hodgeRealisation`, not toward proving positivity. Where it would carry weight: if the Lax–Phillips ¼-margin form
(`lp_margin/`, running) turns out to differ from the Weil form, its coercivity is the statement to attack (cusp outflow +
Heisenberg), and this file is the step that turns that coercivity into the operator.
-/

namespace RH.LaxMilgram

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Lax–Milgram** (Prove2me statement): a coercive continuous bilinear form induces a continuous linear isomorphism. -/
theorem lax_milgram_vendored {B : V →L[ℝ] V →L[ℝ] ℝ} (coercive : IsCoercive B) : Nonempty (V ≃L[ℝ] V) :=
  ⟨coercive.continuousLinearEquivOfBilin⟩

/-- The operator of a coercive form: `⟪T v, w⟫ = B v w`, `T` invertible, with the coercivity margin. -/
theorem operator_of_coercive_vendored {B : V →L[ℝ] V →L[ℝ] ℝ} (coercive : IsCoercive B) :
    ∃ T : V ≃L[ℝ] V, (∀ v w, ⟪T v, w⟫_ℝ = B v w) ∧ ∃ C > 0, ∀ v, C * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ := by
  obtain ⟨C, hC, hB⟩ := id coercive
  refine ⟨coercive.continuousLinearEquivOfBilin, fun v w => ?_, C, hC, fun v => ?_⟩
  · exact coercive.continuousLinearEquivOfBilin_apply v w
  · rw [coercive.continuousLinearEquivOfBilin_apply]
    nlinarith [hB v]

omit [CompleteSpace V] in
/-- A coercive form is a squared norm: `C‖v‖² ≤ B v v`, and `B v v = 0` only at `v = 0`. -/
theorem norm_realisation_of_coercive_vendored {B : V →L[ℝ] V →L[ℝ] ℝ} (coercive : IsCoercive B) :
    ∃ C > 0, (∀ v, C * ‖v‖ ^ 2 ≤ B v v) ∧ ∀ v, B v v = 0 ↔ v = 0 := by
  obtain ⟨C, hC, hB⟩ := id coercive
  have h2 : ∀ v, C * ‖v‖ ^ 2 ≤ B v v := fun v => by nlinarith [hB v]
  refine ⟨C, hC, h2, fun v => ⟨fun h => ?_, fun h => by simp [h]⟩⟩
  have := h2 v
  rw [h] at this
  have : ‖v‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

end RH.LaxMilgram
