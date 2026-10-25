import RiemannHypothesis.PinningWire
import RiemannHypothesis.TheSwing
import RiemannHypothesis.TowerLimitClosed

/-!
# `ConnesChainA` — the FAITHFUL descent, and the reconciliation with `PinningWire`

The source read (2026-08-31, `Refs/papers/connes2026.pdf` pp. 24–34, spec sealed at
`CONNES_SPEC_2026-08-31.md`): Connes' §6 assembly — Theorem 6.1 (Carathéodory–Fejér 1911
generalization) + Fact 6.4 (proved, quantitative) + §6.6's two open sentences + Hurwitz's
zeros-of-limits theorem — concludes with **the reality of Ξ's zeros, i.e. RH directly**, NOT
with per-window positivity of the truncated Weil form. `PinningWire.ConnesDescent`
(§6.6(i)-eventual → `TowerLimitIdentity`) is therefore not the paper's own assembly shape.

**It is, however, DERIVABLE from the faithful shape through two proved in-tree theorems** —
`TheSwing.stability_of_rh` (RH ⟹ Stability, via the proved explicit formula) and
`TowerLimitClosed.towerLimitIdentity_of_nonneg` (nonnegativity is its own constant-sequence
tower witness). This file states the faithful descent, PROVES that reconciliation in the
kernel, and lands the paper's own (shorter) route from the teeth input to RH — no criterion,
no knife, the Hurwitz landing. Additive only: `PinningWire` is not touched; both descent
shapes now coexist with their exact relationship a theorem.

## The rebuild rule, discharged

Pure composition of named in-tree theorems: `PinningWire.ConnesDescent` (the indirect
descent), `CombBound.simple_and_even_of_teethInput`, `PinningLemma.pinning_of_input`,
`TheSwing.stability_of_rh` (:146, proved), `TowerLimitClosed.towerLimitIdentity_of_nonneg`
(:160, proved). No new analysis. The spec's shown searches: Hurwitz's zeros-of-limits theorem
is ABSENT from Mathlib (only the Hurwitz ZETA function; "Rouché" 0 hits) and from both vendored
corpora — `HurwitzOnLine` below is the named target Prop, with every quantifier, never an
axiom. The false friend is on record: `HurwitzMembership.lean` is Hurwitz *zeta*, unrelated.

## What is NOT proved, so it cannot be laundered

`FaithfulDescent` itself (the paper's chain: Thm 6.1 cite + Fact 6.4 + §6.6(ii) + Hurwitz +
the ξ-bridge) is carried as a `Prop`. Its future decomposition needs carriers not yet defined
in-tree (`k_λ = E(h_λ)`, `θ_x`, their Fourier transforms as entire functions) — named in the
spec's sub-Props (A)–(F), not faked here. `HurwitzOnLine` is stated, not proved — it is the
cleanest self-contained new-formalization target the spec surfaced (classical, provable from
locally-uniform-limit zero theory; nothing in this file consumes it yet).

Tier: Theorem-grade for the two theorems (pure trio, audited at commit); the two `def`s are
interfaces. Additive only.
-/

namespace RiemannHypothesis.ConnesChainA

open RiemannHypothesis.PinningLemma RiemannHypothesis.CombBound RiemannHypothesis.PinningWire

/-- **THE FAITHFUL DESCENT** — Connes' Chain A in its own landing shape: the eventual
§6.6(i) conclusion (simple ladder, even top rung, beyond some scale) delivers **RH itself**
(Thm 6.1 per level → Fact 6.4 + §6.6(ii) convergence → Hurwitz on Ξ → the ξ-bridge).
Carried as a `Prop`, never an axiom; the antecedent is character-identical to
`PinningWire.ConnesDescent`'s. -/
def FaithfulDescent (weil : ℝ → ℕ → ℝ) (p : ℕ → ℤ) : Prop :=
  (∃ Λ₀ : ℝ, ∀ lam : ℝ, Λ₀ < lam →
      Function.Injective (weil lam) ∧
        ∀ k : ℕ, (∀ j, weil lam j ≤ weil lam k) → k = 0 ∧ p k = 1) →
    RiemannHypothesis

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

/-- **THE RECONCILIATION** — the faithful descent implies `PinningWire.ConnesDescent` at
every level, through two PROVED theorems: RH ⟹ Stability (`TheSwing.stability_of_rh`, the
proved explicit formula) and nonnegativity ⟹ tower-limit witness
(`TowerLimitClosed.towerLimitIdentity_of_nonneg`, the constant sequence). So today's wire is
the INDIRECT form of the paper's chain — sound, derivable, now with the derivation in the
kernel rather than in prose. -/
theorem connesDescent_of_faithful {weil : ℝ → ℕ → ℝ} {p : ℕ → ℤ}
    (h : FaithfulDescent weil p) :
    ∀ x : ℝ, 1 < x → ConnesDescent weil p x := by
  intro x hx hant
  have hrh : RiemannHypothesis := h hant
  have hstab : StabilityHypothesis := TheSwing.stability_of_rh hrh
  exact TowerLimitClosed.towerLimitIdentity_of_nonneg (fun g hg => hstab x hx g hg)

/-- **RH FROM THE TEETH, THE PAPER'S OWN ROUTE** — shorter than the wire: the teeth input
delivers eventual §6.6(i) (`CombBound.simple_and_even_of_teethInput`, beyond the explicit
threshold), and the faithful descent lands on RH directly — no criterion, no knife, the
Hurwitz landing. Every remaining assumption is a visible named hypothesis. -/
theorem riemann_hypothesis_of_faithful_teeth {ν : ℝ → ℕ → ℕ → ℝ} {ρ : ℝ → ℕ → ℝ}
    {N : ℝ → ℕ} {K : ℝ → ℝ} {κ c : ℝ} {p : ℕ → ℤ}
    (hfaith : FaithfulDescent (fun lam => ν lam (N lam)) p) (hp : ∀ k, p k = (-1) ^ k)
    (h : TeethPinningInput ν ρ N K κ c) :
    RiemannHypothesis :=
  hfaith ⟨Real.exp (4 * κ * c / (c - 4 * κ)), fun _lam hlam =>
    simple_and_even_of_teethInput h hp hlam⟩

end RiemannHypothesis.ConnesChainA
