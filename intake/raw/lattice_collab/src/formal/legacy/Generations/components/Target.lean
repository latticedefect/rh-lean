import Mathlib

/-!
# What is left, stated precisely

`zetaSievePhase X` is ζ's sieve phase at depth `X` (lens `rsTheta` minus the Euler primes `p ≤ X`);
its tooth levels `(2k+1)π/2` are exactly the zeros of the truncated Hardy function
`Re (e^{iθ} E_X)` (`truncatedZ_re_eq_zero_iff`).

* `NoBirths X W`: at depth `X`, every tooth level is met at most once in `W`.
* `NoBirthsSlack α X W`: the same for every level within `α` of a tooth level.
* **`LateRatchet`** (the target): on every bounded window, births stop at late depth.
  `LateRatchetSlack α` is the same with slack `α`; it implies `LateRatchet`.

Proved here, unconditionally:
* `early_noBirthsSlack`: at early depth (prime budget below the lens) there are no births on all of
  `[t₀, ∞)`, with any slack — so on each window the early depths are settled.
* `eulerHalf_ne_zero`: the single-species half `E_X` has no zeros in `Re s > 0`, so the mirror ratio
  `χ(s) E_X(1-s) / E_X(s)` has no interior sources in the critical strip at any depth.

**`LateRatchet` is false as stated** (found 2026-10-26, V49). In a fixed window, as `X → ∞`, ζ's pole
contributes `Re[X^{1/2-it}/(1/2-it)]` to the phase speed, so the phase oscillates with amplitude
`≈ √X/(t log X)`, and births recur at every late depth (14 backward tooth crossings in `[20, 21]` at
`X = 10⁷`). Its robust form is refuted formally (`not_robustTarget`). The corrected target is the
pole-compensated `CompTarget` (`Compensated.lean`), which implies RH (`riemannHypothesis_of_compTarget`).
The early-depth results below stand.
-/

open Real Filter

namespace Generations

/-- At depth `X`, every tooth level is met at most once in `W` (no births in `W`). -/
def NoBirths (X : ℕ) (W : Set ℝ) : Prop :=
  ∀ k : ℤ, {t ∈ W | zetaSievePhase X t = (2 * k + 1) * π / 2}.Subsingleton

/-- No births with slack `α`: every level within `α` of a tooth level is met at most once in `W`. -/
def NoBirthsSlack (α : ℝ) (X : ℕ) (W : Set ℝ) : Prop :=
  ∀ β ∈ Set.Icc (-α) α, ∀ k : ℤ,
    {t ∈ W | zetaSievePhase X t = (2 * k + 1) * π / 2 + β}.Subsingleton

/-- **The target: the late tooth-level ratchet.** On every bounded window `[a, b]`, `1 ≤ a`,
there are no births at all sufficiently large depths. -/
def LateRatchet : Prop :=
  ∀ a b : ℝ, 1 ≤ a → ∀ᶠ X in atTop, NoBirths X (Set.Icc a b)

/-- The target with slack `α` (numerically `α ≈ 0.24π` holds at depths `c ≈ 1–2`, V39). -/
def LateRatchetSlack (α : ℝ) : Prop :=
  ∀ a b : ℝ, 1 ≤ a → ∀ᶠ X in atTop, NoBirthsSlack α X (Set.Icc a b)

lemma NoBirthsSlack.noBirths {α : ℝ} (hα : 0 ≤ α) {X : ℕ} {W : Set ℝ}
    (h : NoBirthsSlack α X W) : NoBirths X W := by
  intro k
  have := h 0 ⟨by linarith, hα⟩ k
  simpa using this

lemma NoBirths.mono {X : ℕ} {W W' : Set ℝ} (h : NoBirths X W) (hW : W' ⊆ W) : NoBirths X W' :=
  fun k => (h k).anti (fun _ ht => ⟨hW ht.1, ht.2⟩)

theorem LateRatchetSlack.lateRatchet {α : ℝ} (hα : 0 ≤ α) (h : LateRatchetSlack α) :
    LateRatchet :=
  fun a b ha => (h a b ha).mono (fun _ hX => hX.noBirths hα)

/-- **Proved boundary: early depths.** If the prime budget is below the lens at `t₀`, there are no
births on `[t₀, ∞)` at depth `X`, with any slack. -/
theorem early_noBirthsSlack (X : ℕ) {t₀ : ℝ} (ht₀ : 1 ≤ t₀)
    (hdom : primeRateSum X < 1 / 2 * Real.log (t₀ / (2 * π)) - 1 / t₀ ^ 2) (α : ℝ) :
    NoBirthsSlack α X (Set.Ici t₀) := by
  intro β _ k a ha b hb
  exact (zetaSieve_strictMonoOn X ht₀ hdom).injOn ha.1 hb.1 (ha.2.trans hb.2.symm)

/-- On a window `[a, b]` with `1 ≤ a`, every depth whose prime budget is below the lens at `a` is
settled: the gap in `LateRatchet` is only the depths above the early threshold. -/
theorem early_settles_window (X : ℕ) {a b : ℝ} (ha : 1 ≤ a)
    (hdom : primeRateSum X < 1 / 2 * Real.log (a / (2 * π)) - 1 / a ^ 2) :
    NoBirths X (Set.Icc a b) :=
  ((early_noBirthsSlack X ha hdom 0).noBirths le_rfl).mono (fun _ ht => ht.1)

/-- **Single species, no interior sources:** the truncated Euler product has no zeros in
`Re s > 0`, at every depth. -/
theorem eulerHalf_ne_zero (X : ℕ) {s : ℂ} (hs : 0 < s.re) : eulerHalf X s ≠ 0 := by
  unfold eulerHalf
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hpp := (Finset.mem_filter.mp hp).2
  apply inv_ne_zero
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have hn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re :=
    Complex.norm_natCast_cpow_of_pos hpp.pos _
  rw [h1, norm_one, Complex.neg_re] at hn
  have hlt : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
  linarith

end Generations
