-- VENDORED from intake/raw/plans_2026-11-01/packing_mine/DualCertificate.lean@fb0b6719 (whole file; commit fb0b6719, Delsarte abstract step): the module laid out at Gate A as Plans.Nov01.DualCertificate, minus the
-- declarations frozen in [], namespaces {'RH.Plans.GoldenDigamma': 'RH.GoldenDigamma', 'RH.Plans.Hammer.WeilCohnElkies': 'RH.Hammer.WeilCohnElkies'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit40. Do not edit; regenerate.
import Mathlib

/-!
# The abstract dual-certificate step (Delsarte / Cohn-Elkies), over any index type

GENERALISED from Math Inc. Sphere-Packing-Lean `Dim24/Uniqueness/BS81/LP/Delsarte.lean`
(`delsarte_bound_sphere24_real`, which is this argument specialised to the unit sphere of `ℝ^24`
with kernel `f(⟪u,v⟫)`); the proof is the same two-line split (diagonal plus off-diagonal) and the
`card = 0` guard.  Not verbatim: the type, the kernel and the three hypotheses are abstracted.

Reading: `K` is a kernel that is positive on average (`a₀ |C|² ≤ Σ_{u,v∈C} K u v`, the
"positive-definite" / dual-certificate hypothesis), nonpositive off the diagonal (the
"`f ≤ 0` outside the unit ball" hypothesis, applied to distinct points of a code), and bounded on
the diagonal by `d`.  Conclusion `|C| ≤ d / a₀`.

Where it could meet the Weil form: take `C` a finite set of reals `γ`, `K γ γ' = h (γ - γ')`.  A
bound of this shape is a Montgomery / Odlyzko style pair-correlation count and presupposes the
points are the object (zeros on the line); it does not prove the points are real.  Analogy only.
-/

set_option autoImplicit false

namespace RH.Thesis.PackingMine

open Finset

theorem card_le_of_dualCertificate_vendored {α : Type*} (C : Finset α) (K : α → α → ℝ) (a0 d : ℝ)
    (ha : 0 < a0) (hd : 0 ≤ d)
    (hdiag : ∀ u ∈ C, K u u ≤ d)
    (hoff : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → K u v ≤ 0)
    (hpd : a0 * (C.card : ℝ) ^ 2 ≤ ∑ u ∈ C, ∑ v ∈ C, K u v) :
    (C.card : ℝ) ≤ d / a0 := by
  classical
  have hrow : ∀ u ∈ C, ∑ v ∈ C, K u v ≤ d := by
    intro u hu
    rw [← Finset.add_sum_erase C (fun v => K u v) hu]
    have : ∑ v ∈ C.erase u, K u v ≤ 0 :=
      Finset.sum_nonpos fun v hv => hoff u hu v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm
    linarith [hdiag u hu]
  have hsum : ∑ u ∈ C, ∑ v ∈ C, K u v ≤ (C.card : ℝ) * d := by
    calc ∑ u ∈ C, ∑ v ∈ C, K u v ≤ ∑ _u ∈ C, d := Finset.sum_le_sum hrow
      _ = (C.card : ℝ) * d := by simp
  have h2 : a0 * (C.card : ℝ) ^ 2 ≤ (C.card : ℝ) * d := hpd.trans hsum
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · rw [h0]; simpa using div_nonneg hd ha.le
  · have hc : (0 : ℝ) < C.card := by exact_mod_cast hpos
    rw [le_div_iff₀ ha]
    nlinarith

end RH.Thesis.PackingMine
