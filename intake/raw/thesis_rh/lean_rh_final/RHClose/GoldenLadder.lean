/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.TheClose
import RiemannHypothesis.KappaNoncollapsing

/-!
# RHClose.GoldenLadder — the width induction on the GOLDEN ladder, and the arrow as monotonicity

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file stands on (all already proved, pure trio):**
- `RiemannHypothesis/WidthInduction.lean`: `rung x₀ c n = x₀ * c ^ n`, `StepCondition`,
  `stabilityHypothesis_of_base_and_step`.
- `RiemannHypothesis/TheClose.lean`: `StepClosure c` (the step condition at every rung of every
  ladder of ratio `c`), `stability_of_step_closure`, `stability_unconditional_band`.
- `RiemannHypothesis/KappaNoncollapsing.lean`: `groundEnergy`, `groundEnergy_antitone`
  (the ground state falls as the window inflates), `stabilityAt_iff_groundEnergy_nonneg`,
  `stabilityHypothesis_iff_groundEnergy_nonneg`.
- `RiemannHypothesis/TheSwing.lean`: `stability_iff_rh` (the price).

Nothing new is proved about the analysis here; this file fixes the LADDER RATIO and states the
arrow-of-time reading in the tree's own objects.

## Why `φ` (Tom, 2026-09-03/04; thesis Ch4 §4.5.1–§4.5.2c, §4.6.1)

`StepClosure c` is stated for an arbitrary ratio `c > 1`. The framework's own inflation is not
arbitrary: the Elser–Sloane projection `E₈ → H₄ ⊕ φH₄` inflates by `φ` (the two shell norms are
`σ₁` and `σ₁φ²`, ratio `φ²` on norms, `φ` on radii; the quasicrystal shell ratio is exactly `φ`,
Ch4 §4.5.2c), and the arrow of time is that projection — one turn of the golden spiral per rung.
So the ladder the width induction should climb is `x_n = x₀ φⁿ`, and the flank step is one turn.
`GoldenStepClosure` below is `StepClosure φ`; `rh_of_goldenStepClosure` is the close on that
ladder. This is a SPECIALIZATION (`StepClosure φ` implies it), not a weakening: the residual is
named at the framework's own inflation ratio instead of at an unspecified `c`.

## The arrow, in the tree's own objects

`groundEnergy` is antitone in the width (proved: `groundEnergy_antitone`) and Stability — which is
RH by `stability_iff_rh` — is exactly its nonnegativity at every level
(`stabilityHypothesis_iff_groundEnergy_nonneg`). So the hypothesis is one statement about a
monotone flow: **a decreasing quantity that never crosses zero.** The unconditional band
(`stability_unconditional_band`) certifies the IR end; the UV end is the open content. On the
analytic side the de Bruijn–Newman constant is `0` (RH gives `Λ ≤ 0`, Rodgers–Tao proved
`Λ ≥ 0`), i.e. the flow lands exactly on the boundary — zero margin, stated as monotone convergence
to exactly zero. `groundEnergy_nonneg_iff_rh` and `groundEnergy_antitone_on_goldenLadder` below
record this shape in the kernel.
-/

namespace RHClose.GoldenLadder

open RiemannHypothesis RiemannHypothesis.WidthInduction

noncomputable section

/-- The golden ratio, as the ladder's inflation ratio. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem one_lt_phi : 1 < phi := by
  unfold phi
  have h : (2 : ℝ) < Real.sqrt 5 := by
    have : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **The golden ladder**: `x_n = x₀ φⁿ` — the width tower inflating by one turn of the
Elser–Sloane/quasicrystal golden spiral per rung. -/
noncomputable def goldenRung (x₀ : ℝ) (n : ℕ) : ℝ := rung x₀ phi n

theorem goldenRung_zero (x₀ : ℝ) : goldenRung x₀ 0 = x₀ := rung_zero x₀ phi

/-- **The residual on the golden ladder**: `TheClose.StepClosure` at the framework's own
inflation ratio. -/
def GoldenStepClosure : Prop := RiemannHypothesis.TheClose.StepClosure phi

/-- **The close on the golden ladder.** `TheClose.stability_of_step_closure` specialized to
`c = φ`, composed with the price: the step condition at every rung of every golden ladder gives
the Riemann Hypothesis. -/
theorem rh_of_goldenStepClosure (h : GoldenStepClosure) :
    RiemannHypothesis.RiemannHypothesis :=
  TheSwing.stability_iff_rh.mp
    (RiemannHypothesis.TheClose.stability_of_step_closure one_lt_phi h)

/-! ## The arrow as monotonicity -/

/-- **The arrow.** The ground energy falls (or holds) as the window inflates — restated on the
golden ladder: `groundEnergy` is antitone along `x₀ φⁿ`. -/
theorem goldenRung_le {x₀ : ℝ} (hx₀ : 0 < x₀) {m n : ℕ} (hmn : m ≤ n) :
    goldenRung x₀ m ≤ goldenRung x₀ n := by
  unfold goldenRung rung
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_lt_phi.le hmn) hx₀.le

theorem one_lt_goldenRung {x₀ : ℝ} (hx₀ : 1 < x₀) (n : ℕ) : 1 < goldenRung x₀ n := by
  unfold goldenRung rung
  have h1 : (1 : ℝ) ≤ phi ^ n := one_le_pow₀ one_lt_phi.le
  nlinarith

theorem groundEnergy_antitone_on_goldenLadder {x₀ : ℝ} (hx₀ : 1 < x₀) {m n : ℕ} (hmn : m ≤ n) :
    KappaNoncollapsing.groundEnergy (goldenRung x₀ n) ≤
      KappaNoncollapsing.groundEnergy (goldenRung x₀ m) :=
  KappaNoncollapsing.groundEnergy_antitone (one_lt_goldenRung hx₀ m)
    (goldenRung_le (lt_trans zero_lt_one hx₀) hmn)

/-- **RH is the statement that this monotone flow never crosses zero.**
`stabilityHypothesis_iff_groundEnergy_nonneg` composed with the price. -/
theorem groundEnergy_nonneg_iff_rh :
    (∀ x : ℝ, 1 < x → 0 ≤ KappaNoncollapsing.groundEnergy x) ↔
      RiemannHypothesis.RiemannHypothesis :=
  KappaNoncollapsing.stabilityHypothesis_iff_groundEnergy_nonneg.symm.trans
    TheSwing.stability_iff_rh

end

end RHClose.GoldenLadder
