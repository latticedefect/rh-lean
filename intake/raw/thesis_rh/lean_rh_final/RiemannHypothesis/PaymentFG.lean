import RiemannHypothesis.EnvelopeDecomposition

/-!
# Probe: FG-shaped decomposition of `smooth_growth_domination`

Transcribes the corpus FG chain (`SpherePacking/ModularForms/FG/Inequalities.lean`:
`deriv_FmodGReal_neg` → `FmodG_strictAnti_aux` via a deriv-sign monotonicity
lemma → boundary constant) onto the mirror margin's EXPLICIT closed forms
(`MirrorDensity.sharpMirror_autocorr`, the pole `sinh(a)+a`).

FG move map:
* (i) deriv sign  ↔  `Msharp'(L) = poleDeriv − combDeriv ≥ 0`  (the "Wronskian" sign)
* (ii) antitone   ↔  `MonotoneOn Msharp (Ici L₀)`  via `monotoneOn_of_deriv_nonneg`
* (iii) boundary  ↔  evaluate the monotone functional at the endpoints ⇒ domination
-/

open ArithmeticFunction Real MeasureTheory

namespace RiemannHypothesis.PaymentFG

/-- The closed-form sharp autocorrelation of the mirror mode at tooth `u = log n`,
as a function of the window length `L` (from `MirrorDensity.sharpMirror_autocorr`,
the `u`-shifted `∫ cosh(w/2)cosh((w+u)/2)`). Elementary hyperbolic. -/
noncomputable def combTerm (u L : ℝ) : ℝ :=
  Real.sinh ((L - u) / 2) + ((L - u) / 2) * Real.cosh (u / 2)

/-- The closed-form sharp pole moment `∫_{-L/2}^{L/2} cosh²(w/2) = L/2 + sinh(L/2)`
(the `u = 0` autocorr; taper-free model). -/
noncomputable def poleSharp (L : ℝ) : ℝ := Real.sinh (L / 2) + L / 2

/-- L-derivative of one closed-form comb term: `(1/2)cosh((L-u)/2) + (1/2)cosh(u/2)`. -/
lemma hasDerivAt_combTerm (u L : ℝ) :
    HasDerivAt (fun L => combTerm u L)
      ((1 / 2) * Real.cosh ((L - u) / 2) + (1 / 2) * Real.cosh (u / 2)) L := by
  unfold combTerm
  have h1 : HasDerivAt (fun L : ℝ => Real.sinh ((L - u) / 2))
      (Real.cosh ((L - u) / 2) * (1 / 2)) L := by
    have := (Real.hasDerivAt_sinh ((L - u) / 2)).comp L
      (((hasDerivAt_id L).sub_const u).div_const 2)
    simpa using this
  have h2 : HasDerivAt (fun L : ℝ => ((L - u) / 2) * Real.cosh (u / 2))
      ((1 / 2) * Real.cosh (u / 2)) L := by
    have := (((hasDerivAt_id L).sub_const u).div_const 2).mul_const (Real.cosh (u / 2))
    simpa using this
  have := h1.add h2
  convert this using 1
  ring

/-- L-derivative of the closed-form pole moment. -/
lemma hasDerivAt_poleSharp (L : ℝ) :
    HasDerivAt poleSharp ((1 / 2) * Real.cosh (L / 2) + 1 / 2) L := by
  unfold poleSharp
  have h1 : HasDerivAt (fun L : ℝ => Real.sinh (L / 2)) (Real.cosh (L / 2) * (1 / 2)) L := by
    have := (Real.hasDerivAt_sinh (L / 2)).comp L ((hasDerivAt_id L).div_const 2)
    simpa using this
  have h2 : HasDerivAt (fun L : ℝ => L / 2) (1 / 2 : ℝ) L := (hasDerivAt_id L).div_const 2
  have := h1.add h2
  convert this using 1
  ring

/-! ## The model margin and its closed-form derivative (the "Wronskian") -/

/-- The closed-form (sharp-model) mirror margin over a FIXED tooth set `T`
(the teeth `≤ e^{L₁}`, constant between teeth): pole − comb.  This is the
explicit-function stand-in for `smoothPart − combPart` on the sharp model;
`w n = Λ(n)/√n` are the (fixed, nonnegative) comb weights. -/
noncomputable def Msharp (T : Finset ℕ) (w : ℕ → ℝ) (L : ℝ) : ℝ :=
  2 * poleSharp L ^ 2 - 2 * ∑ n ∈ T, w n * combTerm (Real.log n) L

/-- The explicit L-derivative of the model margin: pole growth rate minus comb
growth rate.  This is the FG "Wronskian" — every summand is an elementary
hyperbolic function. -/
noncomputable def MsharpDeriv (T : Finset ℕ) (w : ℕ → ℝ) (L : ℝ) : ℝ :=
  4 * poleSharp L * ((1 / 2) * Real.cosh (L / 2) + 1 / 2)
    - 2 * ∑ n ∈ T, w n * ((1 / 2) * Real.cosh ((L - Real.log n) / 2)
        + (1 / 2) * Real.cosh (Real.log n / 2))

lemma hasDerivAt_Msharp (T : Finset ℕ) (w : ℕ → ℝ) (L : ℝ) :
    HasDerivAt (Msharp T w) (MsharpDeriv T w L) L := by
  unfold Msharp MsharpDeriv
  -- pole block: d/dL (2·poleSharp²) = 4·poleSharp·poleSharp'
  have hpole : HasDerivAt (fun L => 2 * poleSharp L ^ 2)
      (4 * poleSharp L * ((1 / 2) * Real.cosh (L / 2) + 1 / 2)) L := by
    have hp := hasDerivAt_poleSharp L
    have := (hp.pow 2).const_mul (2 : ℝ)
    convert this using 1
    ring
  -- comb block: d/dL (2·∑ w n · combTerm) = 2·∑ w n · combTerm'
  have hcomb : HasDerivAt (fun L => 2 * ∑ n ∈ T, w n * combTerm (Real.log n) L)
      (2 * ∑ n ∈ T, w n * ((1 / 2) * Real.cosh ((L - Real.log n) / 2)
        + (1 / 2) * Real.cosh (Real.log n / 2))) L := by
    have hsum : HasDerivAt (fun L => ∑ n ∈ T, w n * combTerm (Real.log n) L)
        (∑ n ∈ T, w n * ((1 / 2) * Real.cosh ((L - Real.log n) / 2)
          + (1 / 2) * Real.cosh (Real.log n / 2))) L := by
      have heq : (fun L => ∑ n ∈ T, w n * combTerm (Real.log n) L)
          = ∑ n ∈ T, (fun L => w n * combTerm (Real.log n) L) := by
        funext L; rw [Finset.sum_apply]
      rw [heq]
      exact HasDerivAt.sum
        (fun (n : ℕ) (_ : n ∈ T) => (hasDerivAt_combTerm (Real.log n) L).const_mul (w n))
    exact hsum.const_mul (2 : ℝ)
  exact hpole.sub hcomb

/-! ## FG move (i): the isolated derivative-sign inequality (STUCK) -/

/-- The concrete comb weights `Λ(n)/√n`. -/
noncomputable def combW (n : ℕ) : ℝ := Λ n / Real.sqrt n

/-- **THE ISOLATED SIGN INEQUALITY (STUCK — the FG "Wronskian sign").**  Past
the threshold, and with every tooth `n ∈ T` satisfying `log n ≤ L`, the comb's
closed-form growth rate never exceeds the pole's growth rate, i.e. the model
margin's derivative is nonnegative.  This is an inequality between EXPLICIT
elementary functions:

  `2·∑ (Λ n/√n)·[½cosh((L−log n)/2) + ½cosh(log n/2)]`
      `≤ 4·(sinh(L/2)+L/2)·(½cosh(L/2)+½)`,

no integrals and no primes beyond the Chebyshev-bounded weights
(`CombFloor.sum_vonMangoldt_div_sqrt_le : ∑ Λ(n)/√n ≤ 2(log4+4)√x`).  This is
the knife's-edge race the taper is designed to win (the raw Chebyshev constant
`log4+4 ≈ 5.39` is too lossy; the true comb constant is Rosser–Schoenfeld
`c ≈ 1.039`).  The endpoint a certified-numerics pass would attack. -/
lemma sign_ineq (T : Finset ℕ) (L : ℝ) (hL : (1 : ℝ) ≤ L)
    (hteeth : ∀ n ∈ T, (2 : ℕ) ≤ n ∧ Real.log n ≤ L) :
    0 ≤ MsharpDeriv T combW L := by
  -- MODEL LAYER (2026-07-05 reconciliation): this is the taper-free SHARP MODEL
  -- inequality. Script 175 showed model-layer closure is NOT the real-margin route.
  -- The live real-layer leaf for this F2a content is
  -- `EnvelopeDecomposition.smooth_growth_domination` (:130). Kept as the model route
  -- (additive rule — routes recur); NOT the live leaf.
  sorry

/-! ## Obstruction note (2026-07-06): why `sign_ineq` cannot close as stated

Recorded so no future session re-grinds this exact route. This is a mathematical wall, not
a missing corpus lemma — established by exact/asymptotic algebra (sympy-checked) BEFORE any
Lean tactic was tried against the goal, per the search-first discipline.

**Worst-case reduction.** Every comb summand is nonnegative (`Λ n / √n ≥ 0`, `cosh ≥ 1`), so
`sign_ineq`'s hardest instance is the maximal tooth set `T = {n : 2 ≤ n ≤ ⌊e^L⌋}`. Using
`cosh((L-u)/2) = ½(e^{-L/2}n^{1/2} + e^{L/2}n^{-1/2})` and `cosh(u/2) = ½(n^{1/2}+n^{-1/2})`
(`u = log n`), the comb side collapses EXACTLY to
`½(1+e^{-L/2})·S₀(L) + ½(1+e^{L/2})·S₁(L)`, with `S₀(L) = ∑_{n≤e^L} Λ(n) = Chebyshev.psi (e^L)`
and `S₁(L) = ∑_{n≤e^L} Λ(n)/n` (Mathlib's `Mathlib.NumberTheory.Chebyshev`).

**The exact margin (sympy-verified).** Write `S₀ = e^L + Δ(L)` with `Δ(L) = ψ(e^L) - e^L`
(the PNT error) and use `S₁(L) = L - γ + o(1)` (unconditional — `RS_prime.mertens_first_theorem`
/ `eq_420`, `PrimeNumberTheoremAnd/RosserSchoenfeldPrime.lean`, plus the elementary convergent
prime-power tail). Then, EXACTLY (no O-notation, ideal `S₁` substituted):
`RHS(L) − LHS(L) = ½(1+γ)·e^{L/2} + L/2 + γ/2 + e^{-L/2}(L/2−1) − ½e^{-L} − ½(1+e^{-L/2})·Δ(L)
  − (S₁-side o(1) correction)`.
Every term is bounded or decaying EXCEPT `½(1+γ)e^{L/2}` and `Δ(L)`: the inequality reduces to
needing `ψ(x) − x ≤ (1+γ)·√x·(1+o(1))` for ALL `x` — a FIXED-constant `O(√x)` cap on the PNT
error term.

**Why that is false, not merely unproven.** Littlewood (1914) proved UNCONDITIONALLY
`ψ(x) − x = Ω_±(√x · log log log x)` (Montgomery–Vaughan, *Multiplicative Number Theory I*,
Thm 15.11): the error exceeds any FIXED multiple of `√x` for arbitrarily large `x`, both
signs. The `Ω_+` direction directly refutes the requirement above — at large enough `x` along
that subsequence, `Δ(L) > (1+γ)√x`, so `sign_ineq`'s inequality fails at that `L`. No explicit
counterexample is exhibitable (the crossover is non-constructively enormous), but the
statement, universally quantified over all `L ≥ 1`, is mathematically FALSE. No strengthening
of the corpus's PNT chain can rescue it: no unconditional bound below `O(√x)` on `ψ(x) − x`
exists (even RH only gives `O(√x·log²x)` — Schoenfeld — already too weak by a `log²x` factor).
This is consistent with `PaymentRegimes.lean`'s `mirrorMargin_large`, whose surviving constant
`2 + γ − ln 4π ≈ 0.0462` is a FIXED `O(1)`, not a growing `√x` term — the taper there is what
sidesteps this exact wall; the untapered sharp model in this file cannot.

**Concrete check (no asymptotics needed).** Even if the corpus's own `RS_prime.theorem_12`
(`ψ x < c₀ * x`, `c₀ = 1.03883`, itself `sorry`d at `RosserSchoenfeldPrime.lean:1138`) were
proved and used for `S₀`, the resulting (multiplicative, looser) bound fails even sooner:
numerically, with the exact Mertens main term for `S₁` and `S₀ ≤ c₀ e^L`, `RHS(L) − LHS(L)`
is `+8.04` at `L = 7` and `−11.54` at `L = 8` — it crosses zero between them. A multiplicative
constant `c₀ > 1` costs `O(e^L)` (worse than Littlewood's `O(√x log log log x)`), but is fatal
regardless of how close `c₀` is to 1. No route through any `ψ ≤ c·x` bound can work here.

Kept: the isolated sorry. This closes the model-layer PaymentFG route definitively (already
flagged non-live above); the real leaf remains `EnvelopeDecomposition.smooth_growth_domination`.
-/

/-! ## FG move (ii): antitone/monotone from the derivative sign -/

/-- **PROVED assembly (transcribes `strictAntiOn_of_deriv_neg`).**  The model
margin is monotone on `[L₀, ∞)` — nonneg derivative ⇒ `MonotoneOn`. -/
lemma Msharp_monotoneOn (T : Finset ℕ) (L₀ : ℝ) (hL₀ : 1 ≤ L₀)
    (hteeth : ∀ n ∈ T, (2 : ℕ) ≤ n ∧ Real.log n ≤ L₀) :
    MonotoneOn (Msharp T combW) (Set.Ici L₀) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici L₀)
  · exact fun x _ => (hasDerivAt_Msharp T combW x).differentiableAt.continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_Msharp T combW x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hasDerivAt_Msharp T combW x).deriv]
    refine sign_ineq T x (le_trans hL₀ hx.le) (fun n hn => ?_)
    obtain ⟨hn2, hnL⟩ := hteeth n hn
    exact ⟨hn2, le_trans hnL hx.le⟩

/-! ## FG move (iii): evaluate at the endpoints ⇒ the domination -/

/-- **PROVED (the model-level `smooth_growth_domination`).**  On the sharp
closed-form model, between teeth (`T` the fixed tooth set with `log n ≤ L₁`),
the comb's growth is dominated by the pole's growth:

  `combGrowth(L₁→L₂) ≤ poleGrowth(L₁→L₂)`.

Unfolds to `2·∑ w·combTerm(·,L₂) − 2·∑ w·combTerm(·,L₁) ≤ 2·poleSharp(L₂)² − 2·poleSharp(L₁)²`. -/
theorem model_smooth_growth_domination (T : Finset ℕ) (L₀ L₁ L₂ : ℝ) (hL₀ : 1 ≤ L₀)
    (hteeth : ∀ n ∈ T, (2 : ℕ) ≤ n ∧ Real.log n ≤ L₀)
    (h1 : L₀ ≤ L₁) (h12 : L₁ ≤ L₂) :
    2 * ∑ n ∈ T, combW n * combTerm (Real.log n) L₂
      - 2 * ∑ n ∈ T, combW n * combTerm (Real.log n) L₁
      ≤ 2 * poleSharp L₂ ^ 2 - 2 * poleSharp L₁ ^ 2 := by
  have hmono := Msharp_monotoneOn T L₀ hL₀ hteeth
    (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr (le_trans h1 h12)) h12
  unfold Msharp at hmono
  linarith [hmono]

end RiemannHypothesis.PaymentFG
