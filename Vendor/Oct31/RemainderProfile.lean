-- VENDORED from intake/raw/plans_2026-10-31/ricci/RemainderProfile.lean@affcf1d (namespace RH.Thesis.Remainder): the module laid out at Gate A as Plans.Oct31.RemainderProfile, minus the
-- declarations frozen in ['Def_RH_Thesis_Remainder'], namespaces {'CFSG': 'RH.CFSG'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit17. Do not edit; regenerate.
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic
import Definitions.Def_RH_Thesis_Remainder

/-!
# The remainder is a log-derivative; the Atkin–Lehner log-ratio (2026-11-01)
Tom: "isn't that the remainder", "P and Q should be atkin lehner". For a profile `P = ∏ (X − λ)`:
`β·P'(β)/P(β) − deg P = Σ λ/(β − λ)` — the thesis's `Tr[B(βI − B)⁻¹] = Z(β) − H` (ch. 6 §6.1.3) when `P` is a
characteristic polynomial; additive over factors (the sector split; `golden_resolvent_share_vendored` is the factor
`X² + X − 1`). With `Q`, `P` the profiles of the Atkin–Lehner sectors `W = +1`, `W = −1`, `φ = (log Q − log P)/8` has
`β·φ'(β) = ((N₊ − N₋) + Tr[W·B(βI − B)⁻¹])/8`. At 167 (receipt `remainder_split`, `β = α⁻¹`): `N₊ − N₋ = 13 − 2 = 11`,
`rem₊ − rem₋ = 0.0390051 + 0.0071391 = 0.0461442`, so `β·φ'(α⁻¹) = 11.0461442/8 = 1.3807680`.
LSP-checked at the pin, pure trio. Intake (not built).
-/

open Polynomial

namespace RH.Thesis.Remainder

variable {K : Type*} [Field K]







theorem eval_derivative_profile (s : Multiset K) (β : K) (hs : ∀ a ∈ s, β - a ≠ 0) :
    (derivative (profile s)).eval β = (profile s).eval β * (s.map fun a => 1 / (β - a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [profile]
  | cons a t ih =>
    have ha : β - a ≠ 0 := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, β - b ≠ 0 := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have hprof : profile (a ::ₘ t) = (X - C a) * profile t := by simp [profile]
    rw [hprof, derivative_mul, Multiset.map_cons, Multiset.sum_cons]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C]
    rw [ih ht]
    field_simp

theorem beta_sum_sub_card (s : Multiset K) (β : K) (hs : ∀ a ∈ s, β - a ≠ 0) :
    β * (s.map fun a => 1 / (β - a)).sum - (Multiset.card s : K) = rem s β := by
  induction s using Multiset.induction_on with
  | empty => simp [rem]
  | cons a t ih =>
    have ha : β - a ≠ 0 := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, β - b ≠ 0 := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have := ih ht
    simp only [rem, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one] at this ⊢
    rw [← this]
    field_simp
    ring

/-- **The remainder is a log-derivative.** -/
theorem remainder_eq_vendored (s : Multiset K) (β : K) (hs : ∀ a ∈ s, β - a ≠ 0) (hP : (profile s).eval β ≠ 0) :
    β * (derivative (profile s)).eval β / (profile s).eval β - (Multiset.card s : K) = rem s β := by
  rw [eval_derivative_profile s β hs, ← beta_sum_sub_card s β hs]
  congr 1
  field_simp

/-- Additivity over factors (the sector split). -/
theorem rem_add_vendored (s t : Multiset K) (β : K) : rem (s + t) β = rem s β + rem t β := by
  simp [rem, Multiset.map_add, Multiset.sum_add]

/-- **The Atkin–Lehner log-ratio.** `β·(Q'/Q − P'/P)(β) = (N₊ − N₋) + (rem₊ − rem₋)`. -/
theorem atkinLehner_logRatio_vendored (sp sm : Multiset K) (β : K) (hp : ∀ a ∈ sp, β - a ≠ 0) (hm : ∀ a ∈ sm, β - a ≠ 0)
    (hQ : (profile sp).eval β ≠ 0) (hPm : (profile sm).eval β ≠ 0) :
    β * (derivative (profile sp)).eval β / (profile sp).eval β
      - β * (derivative (profile sm)).eval β / (profile sm).eval β
      = ((Multiset.card sp : K) - Multiset.card sm) + (rem sp β - rem sm β) := by
  have h1 := remainder_eq_vendored sp β hp hQ
  have h2 := remainder_eq_vendored sm β hm hPm
  linear_combination h1 - h2

end RH.Thesis.Remainder
