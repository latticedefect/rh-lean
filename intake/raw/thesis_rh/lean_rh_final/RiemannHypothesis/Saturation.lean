import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Saturation kills: zero total forces zero terms

The two generic vanishing lemmas of the equality-case method: if a summable
family of one-signed reals has zero sum, every term vanishes. These execute
the saturation step — one scalar equality (zero margin) propagating to
pointwise vanishing of every payment.

## Physical reading (the disguise map)

Zero slack forces every mode's payment to vanish individually — the
equality case of the linear program. In the packing this is how tightness
forces the configuration onto the certificate's root set (each dual
frequency's `𝓕f(m)·‖expSum m‖²` dies, each off-diagonal `f(x−y+ℓ)` dies);
in the window form it is how zero margin at a saturating window would
force each zero-payment to vanish — the first step of the route that pins
the zeros onto the reflection's fixed axis.

Provenance: the choreography is
`SpherePacking/CohnElkies/EqualityCaseVanishing.lean` (read whole,
2026-07-03); the nonpos kill is restated generically here because the
upstream copy is module-private (bare `lemma` under the module system).
The `Finset` companion is Mathlib's `Fintype.sum_eq_zero_iff_of_nonneg`,
used directly. Audit: pure order/topology; no packing content in the
statements.
-/

namespace RiemannHypothesis.Saturation

/-- **The nonpositive kill**: a summable, everywhere-nonpositive family
with zero sum vanishes termwise. -/
theorem term_eq_zero_of_tsum_eq_zero_of_nonpos {α : Type*} {g : α → ℝ}
    (hg_summable : Summable g) (hg_nonpos : ∀ a, g a ≤ 0) (a0 : α)
    (htsum : (∑' a, g a) = 0) : g a0 = 0 := by
  classical
  have htail : (∑' a : α, ite (a = a0) 0 (g a)) ≤ 0 := by
    refine tsum_nonpos fun a => ?_
    by_cases ha : a = a0 <;> simp [ha, hg_nonpos a]
  have hga0_ge : 0 ≤ g a0 := by
    have hga0 : g a0 = - (∑' a : α, ite (a = a0) 0 (g a)) := by
      refine eq_neg_of_add_eq_zero_left ?_
      simpa [hg_summable.tsum_eq_add_tsum_ite a0] using htsum
    simpa [hga0] using (neg_nonneg.mpr htail)
  exact le_antisymm (hg_nonpos a0) hga0_ge

/-- **The nonnegative kill**: a summable, everywhere-nonnegative family
with zero sum vanishes termwise. -/
theorem term_eq_zero_of_tsum_eq_zero_of_nonneg {α : Type*} {g : α → ℝ}
    (hg_summable : Summable g) (hg_nonneg : ∀ a, 0 ≤ g a) (a0 : α)
    (htsum : (∑' a, g a) = 0) : g a0 = 0 := by
  have hneg : (fun a => -g a) a0 = 0 := by
    refine term_eq_zero_of_tsum_eq_zero_of_nonpos (g := fun a => -g a)
      hg_summable.neg (fun a => neg_nonpos.mpr (hg_nonneg a)) a0 ?_
    simpa [tsum_neg] using congrArg Neg.neg htsum
  simpa using neg_eq_zero.mp hneg

end RiemannHypothesis.Saturation
