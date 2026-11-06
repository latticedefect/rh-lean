import RiemannHypothesis.WeilForm
import RiemannHypothesis.Xi

/-!
# The domination socket, and Weil's criterion from it

The two declarations the live proof takes from `Retirement.lean`, moved below
the umbrella (2026-09-03, the clean-environment swap): `DominationHypothesis`
and `weil_criterion_of_domination`. Byte-identical statements and proofs to
`Retirement.lean` lines 137–157 as of commit a2bcbd9; `Retirement.lean` now
imports this file and re-exports nothing — the names live in the same
namespace `RiemannHypothesis`, so every downstream use resolves unchanged.

Why: `Retirement.lean` imports 87 modules and sat under `AnnihilatorAssembly`
and `Closed`, putting ~183 modules in the canonical close's import cone while
its proof term uses 36 (`DEPENDENCY_MAP_2026-09-03.md`). This file imports
`WeilForm` (windows, the Weil form, `StabilityHypothesis`) and `Xi`
(`xi`, `xi_zero_iff`) only.

Provenance: `RiemannHypothesis/Retirement.lean` (2026-07-05, the cite
retired), `RiemannHypothesis/WeilForm.lean`, `RiemannHypothesis/Xi.lean`.
-/

namespace RiemannHypothesis

open Xi

/-- **THE DOMINATION SOCKET** (hypothesis-form `Prop`, never an axiom): every
off-line zero `ρ₀` of `xi` buys a window `g` at some level `x > 1` whose
truncated Weil form is strictly negative. This is the domination content
Weil's criterion is cited for — carried here as the one open joint.
(Discharged 2026-08-30 by `AnnihilatorAssembly.domination_annihilator`.) -/
def DominationHypothesis : Prop :=
  ∀ ρ₀ : ℂ, xi ρ₀ = 0 → ρ₀.re ≠ 1 / 2 →
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧ weilForm x g < 0

/-- **Weil's criterion, PROVED from domination** — the retirement engine.
Contrapositive: an off-line nontrivial zero `s` is a zero of `xi`
(`xi_zero_iff`); domination hands back a window with `weilForm x g < 0`;
`StabilityHypothesis` forces `0 ≤ weilForm x g` on every window — the two
contradict. No axiom, no citation; the explicit formula lives inside
whatever proves `DominationHypothesis`, not here. -/
theorem weil_criterion_of_domination (hdom : DominationHypothesis) :
    StabilityHypothesis → ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 := by
  intro hstab s hs
  by_contra hne
  have hxi : xi s = 0 := (xi_zero_iff s).mpr hs
  obtain ⟨x, hx, g, hg, hneg⟩ := hdom s hxi hne
  have hpos : 0 ≤ weilForm x g := hstab x hx g hg
  linarith

end RiemannHypothesis
