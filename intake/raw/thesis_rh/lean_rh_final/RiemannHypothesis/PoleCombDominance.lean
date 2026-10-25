import RiemannHypothesis.PNTCite

/-!
# `PoleCombDominance` — the sharp-carrier comb, decomposed exactly

## Context

`sage/177_pole_comb_dominance.py` (read in full, this session): tests whether
`pole(L) := 2·sinh(L/2)²` dominates `comb(L) := Σ_{n≤e^L} Λ(n)/√n·2·sinh((L-log
n)/2)` (the SHARP, untapered mirror-mode carrier — `PaymentRegimes.lean`'s
`mirrorMargin_large` docstring calls this the "PaymentFG.Msharp" model, related
to but distinct from the actual tapered claim). Numerically confirmed:
margin = pole - comb is POSITIVE and GROWING at every tested `L` (`0.945` up
to `587678` at `L = 2, ..., 14`).

## The mechanism, made exact

The algebraic identity `2·sinh((L-t)/2) = e^{L/2}·e^{-t/2} - e^{-L/2}·e^{t/2}`
splits `comb`'s sum, with `t = log n` (so `e^{-t/2} = 1/√n`, `e^{t/2} = √n`),
into two pieces that are EXACTLY the γ-bridge's and PNT's own quantities:

  comb(L) = e^{L/2}·(Σ_{n≤e^L} Λ(n)/n) − e^{-L/2}·ψ(e^L)

`Σ_{n≤e^L} Λ(n)/n → L − γ` (`PNTCite.vonMangoldt_sum_div_sub_log_tendsto`,
proven, zero sorry) and `ψ(e^L)/e^L → 1` (`PNTCite.psi_div_self_tendsto_one`,
proven, zero sorry) together give `comb(L) ~ e^{L/2}·(L − γ − 1)` — growing
like `e^{L/2}` times a polynomial, while `pole(L) = 2sinh(L/2)² ~ e^L/2` grows
like `e^L` — an exponential gap, matching the numerically observed dominance.

## Honest scope

`combSharp_eq` below is the EXACT algebraic decomposition — proven, zero
sorry, the analytic content standing entirely on the sinh identity and
Finset/exp algebra (no PNT or γ-bridge citation needed for this identity
itself). Composing it with the γ-bridge and PNT into `pole − comb → +∞` (the
actual asymptotic dominance conclusion, matching `sage/177`'s numerics) is
NOT completed here — the composition (chaining `Real.tendsto_exp_atTop`
through several `Tendsto.comp`/`atTop_div_const`-type steps) got fiddly under
time pressure and was not landed cleanly; flagged as the natural next step
rather than forced through with an unclean proof. `combSharp_eq` is the real,
useful piece: it reduces the entire question to comparing `e^{L/2}·poly(L)`
against `e^L`, exactly the shape `Mathlib.Analysis.SpecialFunctions.Pow.
Asymptotics.tendsto_exp_div_rpow_atTop` is built for. -/

namespace RiemannHypothesis.PoleCombDominance

open Filter

/-- **The sharp pole**: `2·sinh(L/2)²`, the untapered carrier's pole term. -/
noncomputable def poleSharp (L : ℝ) : ℝ := 2 * Real.sinh (L / 2) ^ 2

/-- **The sharp comb**: `Σ_{n≤e^L} Λ(n)/√n · 2·sinh((L−log n)/2)`, matching
`sage/177_pole_comb_dominance.py`'s `comb` exactly. -/
noncomputable def combSharp (L : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
    (ArithmeticFunction.vonMangoldt n) / Real.sqrt n * (2 * Real.sinh ((L - Real.log n) / 2))

/-- **The exact decomposition**: `comb(L) = e^{L/2}·Σ_{n≤e^L}Λ(n)/n −
e^{-L/2}·ψ(e^L)` — pure algebra (the sinh identity plus `√n = e^{(log n)/2}`),
zero sorry, no PNT/γ-bridge citation needed for this step itself. -/
theorem combSharp_eq (L : ℝ) :
    combSharp L
      = Real.exp (L / 2) * (∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
          (ArithmeticFunction.vonMangoldt n) / (n : ℝ))
        - Real.exp (-L / 2) * Chebyshev.psi (Real.exp L) := by
  unfold combSharp Chebyshev.psi
  rw [show (Finset.Icc 1 ⌊Real.exp L⌋₊) = Finset.Ioc 0 ⌊Real.exp L⌋₊ from by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hlogn2 : Real.sqrt n = Real.exp (Real.log n / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0]; ring_nf
  have hsq : Real.exp (Real.log (n : ℝ) / 2) ^ 2 = (n : ℝ) := by
    rw [← hlogn2, Real.sq_sqrt hn0.le]
  have h1 : Real.exp ((L - Real.log n) / 2) = Real.exp (L / 2) / Real.exp (Real.log n / 2) := by
    rw [← Real.exp_sub]; ring_nf
  have h2 : Real.exp (-((L - Real.log n) / 2)) = Real.exp (Real.log n / 2) / Real.exp (L / 2) := by
    rw [← Real.exp_sub]; ring_nf
  have hpos : Real.exp (Real.log (n : ℝ) / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hpos2 : Real.exp (L / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hneg2 : Real.exp (-(L / 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hcancel : Real.exp (L / 2) * Real.exp (-(L / 2)) = 1 := by
    rw [← Real.exp_add]; norm_num
  rw [show -L / 2 = -(L / 2) by ring]
  rw [hlogn2, Real.sinh_eq, h1, h2]
  generalize hw : Real.exp (L / 2) = w at *
  generalize hw2 : Real.exp (-(L / 2)) = w2 at *
  generalize hv : Real.exp (Real.log (n : ℝ) / 2) = v at *
  field_simp
  linear_combination (ArithmeticFunction.vonMangoldt n * v ^ 2 * (n : ℝ)) * hcancel +
    (-ArithmeticFunction.vonMangoldt n * w ^ 2) * hsq

end RiemannHypothesis.PoleCombDominance
