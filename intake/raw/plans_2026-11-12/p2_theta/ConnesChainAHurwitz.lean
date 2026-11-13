-- A cut of the thesis's RiemannHypothesis/ConnesChainA.lean: its lines 46, 61–71 and 99 (the namespace and the one
-- definition HurwitzZeros.lean names, HurwitzOnLine), under the namespace map RiemannHypothesis -> RH.Thesis; the file's other
-- declarations and its three thesis imports (PinningWire, TheSwing, TowerLimitClosed) are not used by HurwitzZeros and are left out.
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace RH.Thesis.ConnesChainA

/-- **THE NAMED FORMALIZATION TARGET** (spec 2026-08-31; shown-absent from Mathlib and both
corpora): Hurwitz's zeros-of-limits theorem in the on-a-line form Chain A consumes — entire
functions with eventually-real zeros, converging locally uniformly to a nonzero limit, give a
limit with real zeros. -/
def HurwitzOnLine : Prop :=
  ∀ (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
    (∀ n, Differentiable ℂ (f n)) → Differentiable ℂ g →
    (∀ᶠ n in Filter.atTop, ∀ z, f n z = 0 → z.im = 0) →
    TendstoLocallyUniformly f g Filter.atTop →
    g ≠ 0 →
    ∀ z, g z = 0 → z.im = 0

end RH.Thesis.ConnesChainA
