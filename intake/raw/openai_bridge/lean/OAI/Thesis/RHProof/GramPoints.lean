import OAI.Thesis.RHProof.ThroatMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gram Points

The Gram points `g_n` are the unique real numbers in the monotone region
of the Riemann-Siegel theta function where `θ_RS(g_n) = nπ` (Gram 1903).

They are the **integer-phase landmarks** of the framework's throat measure
(§8.11 of `proof.md`). Since the throat measure and `riemannSiegelTheta`
share the Γ-factor `Γ(1/4 + it/2)` (see `ThroatMeasure.lean`), Gram points
are not imported objects — they are the integer-phase clock of the geometry
the framework already proved exact at 26 digits (receipt 071b).

## Classical facts used

- `θ_RS(t)` is strictly increasing for `t > 2π` (Edwards 1974, Theorem 6.5.3).
- `θ_RS(t) → ∞` as `t → ∞`.
- `θ_RS(2π) ≈ -1.55`, so for every integer `n ≥ 0` the equation
  `θ_RS(t) = nπ` has a unique solution `t > 2π`.

These are formalized here as a single existence-uniqueness axiom citing
Edwards 1974 / Gram 1903. The Lean wrapper turns the axiom into the
function `gramPoint : ℕ → ℝ` together with its defining property.

## What is provided

- `gramPoint n` — the n-th Gram point (for `n ≥ N₀`)
- `gramPoint_eq` — the defining identity `θ_RS(gramPoint n) = n π`
- `gramPoint_gt_two_pi` — Gram points lie in the monotone region
- `gramPoint_gt_one` — Gram points exceed 1 (used by `CCMDiscretization`)

The framework reading: Gram points sample the wall sector of §8.10 (the
even/involution-fixed mode) at the throat's integer-phase clock. The CCM
pincer (`CCMDiscretization.lean`) is the discretization of this sampling.
-/

namespace RHProof.GramPoints

open RHProof.ThroatMeasure

/-- The smallest index for which the n-th Gram point is well-defined.
    We use `N₀ = 1` for definiteness; the existence axiom below works for
    every `n ≥ N₀`. -/
def N₀ : ℕ := 1

/-- **Existence and uniqueness of Gram points** (Gram 1903 / Edwards 1974
    Theorem 6.5.3).

    For every `n ≥ N₀` there is a unique real `t > 2π` with
    `riemannSiegelTheta t = n π`.

    Proof structure (cited, not formalized here): θ_RS is strictly
    increasing on `(2π, ∞)` (derivative `(1/2) log(t/(2π))` strictly
    positive there), tends to `+∞` as `t → ∞`, and `θ_RS(2π) < 0`. The
    intermediate value theorem and strict monotonicity give existence and
    uniqueness for any target `≥ 0`, in particular for `nπ` with `n ≥ N₀ = 1`. -/
axiom gramPoint_exists_unique (n : ℕ) (hn : n ≥ N₀) :
    ∃! (t : ℝ), 2 * Real.pi < t ∧ riemannSiegelTheta t = n * Real.pi

/-- **The n-th Gram point**: the unique real `t > 2π` with
    `riemannSiegelTheta t = n π`.

    For `n < N₀`, returns 0 (a sentinel value; the defining property only
    holds for `n ≥ N₀`). -/
noncomputable def gramPoint (n : ℕ) : ℝ :=
  if h : n ≥ N₀ then
    (gramPoint_exists_unique n h).choose
  else
    0

/-- **The defining identity**: `θ_RS(g_n) = n π` for `n ≥ N₀`. -/
theorem gramPoint_eq (n : ℕ) (hn : n ≥ N₀) :
    riemannSiegelTheta (gramPoint n) = n * Real.pi := by
  unfold gramPoint
  rw [dif_pos hn]
  exact ((gramPoint_exists_unique n hn).choose_spec).1.2

/-- Gram points lie in the monotone region: `g_n > 2π` for `n ≥ N₀`. -/
theorem gramPoint_gt_two_pi (n : ℕ) (hn : n ≥ N₀) :
    2 * Real.pi < gramPoint n := by
  unfold gramPoint
  rw [dif_pos hn]
  exact ((gramPoint_exists_unique n hn).choose_spec).1.1

/-- Gram points are positive. -/
theorem gramPoint_pos (n : ℕ) (hn : n ≥ N₀) :
    0 < gramPoint n := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact lt_trans h2pi (gramPoint_gt_two_pi n hn)

/-- Gram points exceed 1.

    Since `2π > 6 > 1` and Gram points are above `2π`, they exceed 1.
    This is what `CCMDiscretization.lean` needs to apply the CCM pincer
    (which is stated for `λ > 1`). -/
theorem gramPoint_gt_one (n : ℕ) (hn : n ≥ N₀) :
    1 < gramPoint n := by
  have h2pi_gt_one : (1 : ℝ) < 2 * Real.pi := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  exact lt_trans h2pi_gt_one (gramPoint_gt_two_pi n hn)

/-- Uniqueness: if `t > 2π` and `θ_RS(t) = nπ`, then `t = g_n`. -/
theorem gramPoint_unique (n : ℕ) (hn : n ≥ N₀) (t : ℝ)
    (ht1 : 2 * Real.pi < t) (ht2 : riemannSiegelTheta t = n * Real.pi) :
    t = gramPoint n := by
  unfold gramPoint
  rw [dif_pos hn]
  exact ((gramPoint_exists_unique n hn).choose_spec).2 t ⟨ht1, ht2⟩

end RHProof.GramPoints
