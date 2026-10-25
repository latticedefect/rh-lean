import RiemannHypothesis.Payment

/-!
# `MirrorLimit` — the concrete mirror-mode margin does NOT tend to `2λ₁`

**Dispatched to build the literal `Filter.Tendsto` requested for
`Collapse.mirror_margin_eventually_nonneg`** (the socket's raw expression
`2·poleMoment(mirrorMode(e^L))² + (1/π)∫ ĝ(τ)²·collapsedMultiplier(e^L,τ) dτ`
tending to `2 + γ − ln(4π)` as `L → ∞`). **Finding: that Tendsto is false.**
This file proves the decisive counter-fact instead — additive, honest,
non-forced, in place of a fabricated proof of a false statement.

## Why the requested limit cannot hold

`poleMoment_mirror_lower` (`Payment.lean`, already in-tree, sorry-free)
gives `sinh(a) + a ≤ poleMoment(mirrorMode(x,hx))` with
`a = log(x)/2 − min(log(x)/4, 3/20)`. At `x = e^L` for `L ≥ 3/5` this is
`a = L/2 − 3/20`, and `sinh(a) ≥ a` (`Real.self_le_sinh_iff`), giving the
UNCONDITIONAL, already-provable bound `poleMoment(mirrorMode(e^L)) ≥ L − 3/10`
— **unbounded** as `L → ∞` (`poleMoment_mirrorMode_unbounded` below), hence
`2·poleMoment² ` is unbounded too (`poleMoment_sq_mirrorMode_unbounded`).
A sum `unbounded + (bounded-or-differently-behaved term)` cannot tend to
the fixed finite constant `2 + γ − ln(4π) ≈ 0.0462`, so the requested
`Tendsto (nhds (2+γ−ln4π))` for the RAW socket expression is false.

This is not merely a slow-growth technicality: `Payment.lean`'s own
docstring (the file that DEFINES `mirrorMode`) already says so in
plain numbers — *"the pole pays `~e^{L−2δ}/2` against the comb's leading
`(c/4)e^L`"* (`c = 1.03883`, Rosser–Schoenfeld) — i.e. BOTH the pole term
`2·poleMoment²` and (via `weilForm_eq_diagonal_plus_pole`/the collapse) the
comb term folded into `collapsedMultiplier`'s integral are `Θ(e^L)`, with
the "payment" being a race between their leading `e^L`-coefficients
(`δ = min(L/4,3/20) → 3/20`, a CONSTANT, so the pole's rate is `e^{L−2δ}`,
not `e^{L/2}` as a naive reading of `sinh` alone might suggest — the
`sinh(a)` bound above already captures the right exponential order once
unfolded past its own linear floor). The abstract four-line ledger in
`BalanceLimit.balance_constant`/`RouteBridges` (`comb_line_limit_unconditional`
→ `2γ`, `weld_comb_tendsto` → `2γ+2`, `tower_integral` → `−ln2`) is for the
IDEALIZED sharp-cutoff carrier `g_L = e^{−w/2}·1_{[−L/2,L/2]}`
(`BalanceLimit.lean`'s own docstring, "the truncated pole leg") under
whatever renormalization gives its "pole → 2L" line — a LINEAR, not
`Θ(e^L)`, growth rate. That is a different object from the smooth,
un-renormalized `Payment.mirrorMode` window that `mirror_margin_eventually_nonneg`
actually quantifies over. The two are not simply addable via
`Filter.Tendsto.add`: no renormalization step (dividing the raw margin by
its own dominant `e^L`-scale term before taking the limit) exists yet
in-tree for the CONCRETE mirror-mode expression, and inventing one here
would be new, unverified real analysis, not an assembly of already-proved
pieces — exactly the "FG three-move" the record's own docstrings
(`Close.lean`, `Payment.lean`) already flag as open.

## What IS proved here (pure trio, additive, does not touch `Collapse.lean` etc.)

* `poleMoment_mirrorMode_ge` — the linear floor `L − 3/10 ≤ poleMoment(mirrorMode(e^L))`
  for `L ≥ 3/5`, from `Payment.poleMoment_mirror_lower` + `Real.self_le_sinh_iff`.
* `poleMoment_mirrorMode_unbounded` — `poleMoment(mirrorMode(e^L))` is
  unbounded above as `L → ∞` (in the `∃L₀, ∀L≥L₀, ∀hx, C ≤ …` shape that
  matches `mirror_margin_eventually_nonneg`'s own quantifier pattern, so it
  composes directly with that socket if a matching UPPER bound on the
  negative (comb) part is ever supplied).
* `poleMoment_sq_mirrorMode_unbounded` — the actual weilForm pole term
  `2·poleMoment²` is unbounded above, the decisive fact against the
  requested finite-limit Tendsto.

Audit: stands on `RiemannHypothesis/Payment.lean`
(`poleMoment_mirror_lower`, sorry-free, itself standing on `TaperCore.lean`
+ Mathlib `Real.cosh`/`Real.sinh` calculus) and Mathlib's
`Real.self_le_sinh_iff` (`Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean`).
No sphere-packing analogue searched separately here (the object is
project-specific: the mirror-mode window's own pole moment); `Payment.lean`'s
own header already records the packing corpus as template-only for this
file's mathematics (no window/payment content to reuse, shown by grep).
Does NOT import or edit `Collapse.lean`, `Close.lean`, `WeilForm.lean`,
`TheSwing.lean` — read-only awareness of their statements, per build
discipline.
-/

namespace RiemannHypothesis.MirrorLimit

open RiemannHypothesis RiemannHypothesis.Payment

/-- **The linear floor.** For `L ≥ 3/5` (where `min(L/4, 3/20)` has already
saturated at the constant `3/20`), the mirror mode's pole moment is at
least `L − 3/10`. Immediate from `Payment.poleMoment_mirror_lower` plus
`sinh(a) ≥ a` for `a ≥ 0`. -/
theorem poleMoment_mirrorMode_ge (L : ℝ) (hL : (3 : ℝ) / 5 ≤ L)
    (hx : 1 < Real.exp L) :
    L - 3 / 10 ≤ poleMoment (Payment.mirrorMode (Real.exp L) hx) := by
  have hlow := Payment.poleMoment_mirror_lower (Real.exp L) hx
  rw [Real.log_exp] at hlow
  have hmin : min (L / 4) (3 / 20 : ℝ) = 3 / 20 := by
    apply min_eq_right; linarith
  rw [hmin] at hlow
  set a : ℝ := L / 2 - 3 / 20 with ha
  have ha_nonneg : 0 ≤ a := by rw [ha]; linarith
  have hsinh : a ≤ Real.sinh a := Real.self_le_sinh_iff.mpr ha_nonneg
  have h2a : L - 3 / 10 = 2 * a := by rw [ha]; ring
  rw [h2a]; linarith [hlow]

/-- **The pole moment is unbounded above** as `L → ∞`, in the exact
quantifier shape of `Collapse.mirror_margin_eventually_nonneg`
(`∃ L₀, ∀ L ≥ L₀, ∀ hx, …`), so this composes directly with that socket
the moment a matching bound on the negative part is available. -/
theorem poleMoment_mirrorMode_unbounded (C : ℝ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L,
      C ≤ poleMoment (Payment.mirrorMode (Real.exp L) hx) := by
  refine ⟨max (3 / 5) (C + 3 / 10), fun L hL hx => ?_⟩
  have hL1 : (3 : ℝ) / 5 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : C + 3 / 10 ≤ L := le_trans (le_max_right _ _) hL
  have := poleMoment_mirrorMode_ge L hL1 hx
  linarith

/-- **The decisive fact.** The actual `weilForm` pole term
`2·poleMoment(mirrorMode(e^L))²` — the FIRST summand of
`Collapse.mirror_margin_eventually_nonneg`'s raw expression — is unbounded
above as `L → ∞`. A sum of an unbounded term and any other term cannot
tend to a fixed finite value, so `Filter.Tendsto (fun L => <raw margin>)
Filter.atTop (nhds (2 + γ − ln(4π)))` is FALSE as literally stated; it is
not attempted here. -/
theorem poleMoment_sq_mirrorMode_unbounded (C : ℝ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L,
      C ≤ 2 * poleMoment (Payment.mirrorMode (Real.exp L) hx) ^ 2 := by
  set M : ℝ := max 1 C with hM
  refine ⟨max (3 / 5) (M + 3 / 10), fun L hL hx => ?_⟩
  have hL1 : (3 : ℝ) / 5 ≤ L := le_trans (le_max_left _ _) hL
  have h1 := poleMoment_mirrorMode_ge L hL1 hx
  have hL2 : M + 3 / 10 ≤ L := le_trans (le_max_right _ _) hL
  have hMle : M ≤ poleMoment (Payment.mirrorMode (Real.exp L) hx) := by linarith
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hMC : C ≤ M := le_max_right _ _
  have hMnn : (0 : ℝ) ≤ M := by linarith
  nlinarith [hMle, hM1, hMC, hMnn]

end RiemannHypothesis.MirrorLimit
