import RiemannHypothesis.CombBound
import RiemannHypothesis.TowerLimit
import RiemannHypothesis.Domination
import RiemannHypothesis.AnnihilatorAssembly

/-!
# `PinningWire` — the consumer edge: the pinning lane wired into the close's one socket

Until this file, the pinning lane (`PinningLemma` → `CombBound` → the in-flight
`SpectralBridge`) was a dead-end branch: its summit — Connes §6.6(i)'s two clauses under
`UniformPinningInput` / `TeethPinningInput` — was consumed by nothing, so closing the lane's
two named missing facts would have closed *Connes' lemma* and moved this tree's axiom count
not at all. This file supplies the missing edge. After it, the pinning lane is a **second
route into the same socket the close consumes**: `TowerLimit.TowerLimitIdentity`, the one
named citation of `riemann_hypothesis_closed_ours`.

## The rebuild rule, discharged

This file builds **no new mathematics** — it is pure composition of named in-tree theorems,
and the reduction it stands on is exactly this list:

* `RiemannHypothesis/PinningLemma.lean` — `pinning_of_input` (§6.6(i) from
  `UniformPinningInput`, at every scale);
* `RiemannHypothesis/CombBound.lean` — `simple_and_even_of_teethInput` (§6.6(i) from
  `TeethPinningInput`, beyond the explicit threshold `exp (4κc/(c − 4κ))`);
* `RiemannHypothesis/TowerLimit.lean` — `TowerLimitIdentity`, `stability_of_tower_limit`
  (the three lines: pointwise limits of nonnegatives are nonnegative);
* `RiemannHypothesis/Retirement.lean` — `weil_criterion_of_domination` (proved, pure trio:
  Domination + Stability ⟹ zeros on the line, no citation);
* `RiemannHypothesis/AnnihilatorAssembly.lean` — `domination_annihilator` (proved, pure
  trio: the knife, closed 2026-08-30).

No corpus search is owed: nothing is derived here that is not a `fun`-application of the
declarations above. (The sibling-namespace lesson of 2026-08-31 — `ClassicalRH/` is a third
corpus and must be searched by the same rule — is recorded in the ledger entry for this
file; the KH instance layer this lane must eventually weld to is
`ClassicalRH/Confluence/ClassNumberComb.lean`, read whole this session.)

## The one new name: `ConnesDescent`

The edge that was never stated: **from §6.6(i) to Weil positivity**. In Connes'
architecture (the ledger's line, `PinningLemma.lean` header: "Connes' Theorem 6.1 +
Fact 6.4 + Hurwitz close §6.6") the truncated Weil form's values at scale `lam` converge to
the window's Weil form, and §6.6(i)'s simplicity/evenness of the minuscule spectrum is the
input that makes those values nonnegative. `ConnesDescent` carries exactly that assembly as
a `Prop` — **never an axiom** — with the §6.6(i) conclusion in *eventual* form (`∃ Λ₀,
∀ lam > Λ₀, …`), which is what both in-tree routes actually produce (the uniform route
gives it with `Λ₀ = 1`; the teeth route beyond its explicit threshold).

## What is proved here (Theorem-grade, pure composition)

Six theorems, two per level, one per route:

* `towerLimit_of_pinning` / `towerLimit_of_teeth` — §6.6(i)-route inputs + the descent give
  `TowerLimitIdentity x`;
* `stability_of_pinning` / `stability_of_teeth` — the same inputs at every level give
  `StabilityHypothesis`;
* `riemann_hypothesis_of_pinning` / `riemann_hypothesis_of_teeth` — **the headline**: RH as
  a theorem from the standard trio plus the named `Prop` hypotheses ONLY — zero axioms
  consumed, since the criterion (`weil_criterion_of_domination`) and the knife
  (`domination_annihilator`) are both proved. Every remaining assumption is a hypothesis in
  the statement, visible, with quantifiers.

## What is NOT proved, stated so it cannot be laundered

* **`ConnesDescent` itself.** The classical assembly (Connes 2021/2023: Thm 6.1
  convergence; Fact 6.4 + Hurwitz positivity from parity) is cited prose, not Lean. It is
  carried as a hypothesis in every statement below; discharging it is a named brick.
* **The two `TeethPinningInput` fields** — the comb sum `Σρ ≤ κ/log λ` and the spectral
  bridge (tooth ⟹ `RelClose`; `SpectralBridge.lean` in flight) — unchanged by this file.
* **The teeth weld** — `PinningLemma.tooth` against the Kronecker–Hurwitz sectors of
  `ClassicalRH/Confluence/ClassNumberComb.lean` (weights `H(n) ≥ 0`, paid mode
  `H(0) = ζ(−1)`). Receipt 203 says the rewrite is symbolically exact; the named missing
  brick is the Dirichlet cancellation lemma (`ClassNumberComb`'s own header) composing with
  `CombBridge`'s `Λ ∗ σ₁ = log ∗ id`. Once welded, the two routes' teeth are one object and
  the descent's positivity input is the KH certificate itself.
* **The scale.** `CombBound`'s reference scale `D` remains a free parameter; its ledgered
  candidate (the Landau–Widom transition-band count) is formalized nowhere (recon
  2026-08-31: zero prolate/Slepian/Landau–Widom content in Mathlib or the corpus).

Tier: Theorem-grade for the six compositions (target print: pure trio); `ConnesDescent`'s
mathematical content is cited, tier set by its sources. Additive only: no existing file is
touched; `RiemannHypothesis.lean` is deliberately not edited until the lane closes a field.
-/

namespace RiemannHypothesis.PinningWire

open RiemannHypothesis.PinningLemma RiemannHypothesis.CombBound

/-- **THE DESCENT** — Connes' assembly from §6.6(i) to the tower-limit identity, carried as
a `Prop` with every quantifier. The antecedent is §6.6(i)'s two clauses for the spectral
family `weil` in *eventual* form (beyond some scale threshold `Λ₀`): the family is simple,
and any top rung sits at index `0` with even parity `p`. The consequent is the close's own
socket at level `x`: every window's Weil form is a pointwise limit of nonnegative values
(`TowerLimit.TowerLimitIdentity`). The mathematical content — Connes' Thm 6.1 convergence
of the truncated forms plus the Fact 6.4/Hurwitz positivity of the pinned even sector — is
cited, not formalized; this `Prop` is its exact interface. -/
def ConnesDescent (weil : ℝ → ℕ → ℝ) (p : ℕ → ℤ) (x : ℝ) : Prop :=
  (∃ Λ₀ : ℝ, ∀ lam : ℝ, Λ₀ < lam →
      Function.Injective (weil lam) ∧
        ∀ k : ℕ, (∀ j, weil lam j ≤ weil lam k) → k = 0 ∧ p k = 1) →
    TowerLimit.TowerLimitIdentity x

/-! ## Route one: the uniform pinning input (`PinningLemma`) -/

/-- The uniform route delivers §6.6(i) at **every** scale (`Λ₀ = 1`), so the descent fires
at once: `UniformPinningInput` + the descent give the tower-limit identity at `x`. -/
theorem towerLimit_of_pinning {prolate weil : ℝ → ℕ → ℝ} {K ρ : ℝ → ℝ} {p : ℕ → ℤ} {x : ℝ}
    (hdesc : ConnesDescent weil p x) (hp : ∀ k, p k = (-1) ^ k)
    (h : UniformPinningInput prolate weil K ρ) :
    TowerLimit.TowerLimitIdentity x :=
  hdesc ⟨1, fun lam hlam => pinning_of_input h hp lam hlam⟩

/-- `UniformPinningInput` + the descent at every level give Stability. -/
theorem stability_of_pinning {prolate weil : ℝ → ℕ → ℝ} {K ρ : ℝ → ℝ} {p : ℕ → ℤ}
    (hdesc : ∀ x : ℝ, 1 < x → ConnesDescent weil p x) (hp : ∀ k, p k = (-1) ^ k)
    (h : UniformPinningInput prolate weil K ρ) :
    StabilityHypothesis :=
  TowerLimit.stability_of_tower_limit fun x hx =>
    towerLimit_of_pinning (hdesc x hx) hp h

/-- **RH from the uniform pinning route** — the standard trio plus the two named `Prop`
hypotheses (the pinning input; the descent) and nothing else: the criterion and the knife
are proved in-tree. -/
theorem riemann_hypothesis_of_pinning {prolate weil : ℝ → ℕ → ℝ} {K ρ : ℝ → ℝ} {p : ℕ → ℤ}
    (hdesc : ∀ x : ℝ, 1 < x → ConnesDescent weil p x) (hp : ∀ k, p k = (-1) ^ k)
    (h : UniformPinningInput prolate weil K ρ) :
    RiemannHypothesis :=
  fun s hs =>
    weil_criterion_of_domination AnnihilatorAssembly.domination_annihilator
      (stability_of_pinning hdesc hp h) s hs

/-! ## Route two: the teeth input (`CombBound`) — the sharper coordinates -/

/-- The teeth route delivers §6.6(i) beyond its explicit threshold
(`Λ₀ = exp (4κc/(c − 4κ))`, the constant comparison of `CombBound` Part C), which is
exactly the eventual form the descent consumes. -/
theorem towerLimit_of_teeth {ν : ℝ → ℕ → ℕ → ℝ} {ρ : ℝ → ℕ → ℝ} {N : ℝ → ℕ}
    {K : ℝ → ℝ} {κ c : ℝ} {p : ℕ → ℤ} {x : ℝ}
    (hdesc : ConnesDescent (fun lam => ν lam (N lam)) p x) (hp : ∀ k, p k = (-1) ^ k)
    (h : TeethPinningInput ν ρ N K κ c) :
    TowerLimit.TowerLimitIdentity x :=
  hdesc ⟨Real.exp (4 * κ * c / (c - 4 * κ)), fun _lam hlam =>
    simple_and_even_of_teethInput h hp hlam⟩

/-- `TeethPinningInput` + the descent at every level give Stability. -/
theorem stability_of_teeth {ν : ℝ → ℕ → ℕ → ℝ} {ρ : ℝ → ℕ → ℝ} {N : ℝ → ℕ}
    {K : ℝ → ℝ} {κ c : ℝ} {p : ℕ → ℤ}
    (hdesc : ∀ x : ℝ, 1 < x → ConnesDescent (fun lam => ν lam (N lam)) p x)
    (hp : ∀ k, p k = (-1) ^ k) (h : TeethPinningInput ν ρ N K κ c) :
    StabilityHypothesis :=
  TowerLimit.stability_of_tower_limit fun x hx =>
    towerLimit_of_teeth (hdesc x hx) hp h

/-- **RH from the teeth route — the headline wire.** Every remaining assumption is a named
hypothesis in this statement: the teeth input (whose two open fields are the comb sum and
the spectral bridge) and the descent (Connes' assembly). The criterion
(`weil_criterion_of_domination`) and the knife (`domination_annihilator`) are proved, so
this consumes **zero axioms**: what the pinning lane still owes is exactly what is written
here, and closing it pays directly into the same socket as `tower_limit_identity_2026`. -/
theorem riemann_hypothesis_of_teeth {ν : ℝ → ℕ → ℕ → ℝ} {ρ : ℝ → ℕ → ℝ} {N : ℝ → ℕ}
    {K : ℝ → ℝ} {κ c : ℝ} {p : ℕ → ℤ}
    (hdesc : ∀ x : ℝ, 1 < x → ConnesDescent (fun lam => ν lam (N lam)) p x)
    (hp : ∀ k, p k = (-1) ^ k) (h : TeethPinningInput ν ρ N K κ c) :
    RiemannHypothesis :=
  fun s hs =>
    weil_criterion_of_domination AnnihilatorAssembly.domination_annihilator
      (stability_of_teeth hdesc hp h) s hs

end RiemannHypothesis.PinningWire
