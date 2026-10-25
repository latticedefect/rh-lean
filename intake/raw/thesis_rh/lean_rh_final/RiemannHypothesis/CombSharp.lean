import RiemannHypothesis.CombBound
import RiemannHypothesis.PoleCombDominance

/-!
# `CombSharp` — the recon's two free sharpenings, and the census's brick-4 weld

Main-session drive (2026-08-31), executing three named items from the day's record:

1. **The sharpened Chebyshev constant** (recon shelf report, §4): Mathlib's
   `Chebyshev.psi_le` (`ψ(x) ≤ log 4·x + 2√x·log x`, unused by this tree until now) linearizes,
   via the elementary `log t ≤ t/e`, to `ψ(x) ≤ (log 4 + 4/e)·x` — numerically `≈ 2.858·x`
   against the `(log 4 + 4)·x ≈ 5.386·x` the tree has stood on (`Chebyshev.psi_le_const_mul_self`
   through `CombFloor`). The tilted comb law re-runs with the sharp constant:
   `Σ_{n≤x} Λ(n)/n ≤ (log 4 + 4/e)(1 + log x)` — every downstream tilted ceiling's constant
   nearly halves, same Abel machinery (`CombFloor.abel_Icc` + `CombBound.harmonic_shift_le_log`),
   one constant swapped.
2. **The per-tooth bound** (recon shelf report, §4): `ArithmeticFunction.vonMangoldt_le_log`
   (also previously unused tree-wide) gives `|tooth n g| ≤ (log n/√n)·A` at a single tooth —
   sharper than routing a one-tooth estimate through the aggregate sum.
3. **THE WELD — census 2026-08-31, consolidation brick 4**: `PoleCombDominance.combSharp_eq`
   (the exact decomposition `comb(L) = e^{L/2}·ΣΛ(n)/n − e^{−L/2}·ψ(e^L)`, proved 97-line file
   with zero importers) meets the tilted law for the first time:
   `combSharp L ≤ e^{L/2}·(log 4 + 4/e)·(1 + L)` — the first unconditional ceiling on the sharp
   mirror-mode carrier, connecting two files built months apart that had never met. Read against
   `poleSharp L = 2·sinh(L/2)² ~ e^L/2`, this makes the pole/comb gap `e^{L/2}·poly(L)` vs `e^L`
   EXPLICIT at every level (the asymptotic-dominance composition flagged open in
   `PoleCombDominance`'s header remains open; this is the finite-level inequality).

## The rebuild rule, discharged (all three corpora)

Nothing here is rebuilt: every analytic input is a named, already-proved declaration —
`Chebyshev.psi_le` + `Chebyshev.psi_nonneg` (Mathlib `NumberTheory/Chebyshev.lean:248/:75`),
`ArithmeticFunction.vonMangoldt_le_log` (Mathlib `.../VonMangoldt.lean:151`),
`Real.log_le_sub_one_of_pos`/`Real.log_sqrt` (Mathlib log basics),
`CombFloor.abel_Icc`, `CombBound.{harmonic_shift_le_log, abs_tooth_le}`,
`PinningLemma.tooth`, `PoleCombDominance.combSharp_eq` (in-tree, all read whole). The recon
report (2026-08-31) is the SHOWN search: the two Mathlib facts had zero prior in-tree uses
(grep hits: `psi_le` beyond `psi_le_const_mul_self` — 0; `vonMangoldt_le_log` — 0), and the
sharpened linear `ψ` bound below exists in neither Mathlib nor either vendored corpus
(`psi_le_sharp`-shaped statements: 0 hits under `psi_le`, `log_le_div`, `4/e`).

Tier: Theorem-grade throughout (pure trio target, audited at commit). Additive only: no
existing file touched.
-/

namespace RiemannHypothesis.CombSharp

open RiemannHypothesis.PinningLemma RiemannHypothesis.CombBound
open scoped ArithmeticFunction

/-! ## Part A — `log t ≤ t/e`, and the linearized sharp Chebyshev bound -/

/-- The tangent-line bound at `t = e`: `log t ≤ t/e`. One application of
`Real.log_le_sub_one_of_pos` at `t/e`. -/
theorem log_le_div_e {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / Real.exp 1 := by
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < t / Real.exp 1 by positivity)
  rw [Real.log_div ht.ne' he.ne', Real.log_exp] at h
  linarith

/-- The square-root version: `2√x·log x ≤ (4/e)·x` for `x ≥ 1` — the lower-order term of
`Chebyshev.psi_le` is linear after all. -/
theorem two_sqrt_mul_log_le {x : ℝ} (hx : 1 ≤ x) :
    2 * Real.sqrt x * Real.log x ≤ 4 / Real.exp 1 * x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hs0 : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx0.le]; ring
  have hbound : Real.log (Real.sqrt x) ≤ Real.sqrt x / Real.exp 1 := log_le_div_e hs0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  calc 2 * Real.sqrt x * Real.log x = 4 * Real.sqrt x * Real.log (Real.sqrt x) := by
        rw [hlog]; ring
    _ ≤ 4 * Real.sqrt x * (Real.sqrt x / Real.exp 1) := by
        exact mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 4 / Real.exp 1 * x := by
        field_simp
        nlinarith [hsq]

/-- **THE SHARP LINEAR CHEBYSHEV BOUND**: `ψ(x) ≤ (log 4 + 4/e)·x` for `x ≥ 1` —
`log 4 + 4/e ≈ 2.858` against the tree's standing `log 4 + 4 ≈ 5.386`. -/
theorem psi_le_sharp {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (Real.log 4 + 4 / Real.exp 1) * x := by
  have h := Chebyshev.psi_le hx
  have h2 := two_sqrt_mul_log_le hx
  nlinarith [h, h2]

/-! ## Part B — the tilted comb law with the sharp constant -/

/-- **THE SHARP TILTED LAW** (`CombBound.nat_vonMangoldt_div_self_le`, constant swapped):
`Σ_{n≤N} Λ(n)/n ≤ (log 4 + 4/e)(1 + log N)`. Same Abel/harmonic machinery, sharper `ψ` input. -/
theorem nat_vonMangoldt_div_self_le_sharp {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ)
      ≤ (Real.log 4 + 4 / Real.exp 1) * (1 + Real.log N) := by
  have hbridge : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, Λ n = Chebyshev.psi (k : ℝ) := by
    intro k
    have hset : Finset.Icc 1 k = Finset.Ioc 0 k := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    unfold Chebyshev.psi
    rw [Nat.floor_natCast, hset]
  set C := Real.log 4 + 4 / Real.exp 1 with hC
  have hCnn : 0 ≤ C := by
    have h1 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h2 : (0 : ℝ) < 4 / Real.exp 1 := by positivity
    rw [hC]; linarith
  have hAbound : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 k, Λ n) ≤ C * k := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [Finset.Icc_eq_empty (by omega)]
      simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [hbridge k]
      exact psi_le_sharp hk1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have habel := CombFloor.abel_Icc (fun n => (Λ n : ℝ)) (fun n => 1 / (n : ℝ)) N
  push_cast at habel
  rw [show (∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ))
        = ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * (1 / (n : ℝ)) from by
      apply Finset.sum_congr rfl; intro n _; rw [mul_one_div]]
  rw [habel]
  have hterm1 : (∑ n ∈ Finset.Icc 1 N, Λ n) * (1 / (N : ℝ)) ≤ C := by
    calc (∑ n ∈ Finset.Icc 1 N, Λ n) * (1 / (N : ℝ))
        ≤ (C * N) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_right (hAbound N) (by positivity)
      _ = C := by field_simp
  have hterm2 : (∑ k ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Icc 1 k, Λ n)
        * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))) ≤ C * Real.log N := by
    calc (∑ k ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Icc 1 k, Λ n)
            * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)))
        ≤ ∑ k ∈ Finset.Ico 1 N, C * (1 / ((k : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
          have hwk : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            field_simp; ring
          rw [hwk]
          calc (∑ n ∈ Finset.Icc 1 k, Λ n) * (1 / ((k : ℝ) * ((k : ℝ) + 1)))
              ≤ (C * k) * (1 / ((k : ℝ) * ((k : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right (hAbound k) (by positivity)
            _ = C * (1 / ((k : ℝ) + 1)) := by field_simp
      _ = C * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1) := by rw [Finset.mul_sum]
      _ ≤ C * Real.log N :=
          mul_le_mul_of_nonneg_left (harmonic_shift_le_log N hN) hCnn
  have : C + C * Real.log N = C * (1 + Real.log N) := by ring
  linarith [hterm1, hterm2]

/-- The sharp tilted law at a real cutoff. -/
theorem sum_vonMangoldt_div_self_le_sharp {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)
      ≤ (Real.log 4 + 4 / Real.exp 1) * (1 + Real.log x) := by
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hCnn : (0 : ℝ) ≤ Real.log 4 + 4 / Real.exp 1 := by
    have h1 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h2 : (0 : ℝ) < 4 / Real.exp 1 := by positivity
    linarith
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hfl) (Nat.floor_le (by linarith))
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)
      ≤ (Real.log 4 + 4 / Real.exp 1) * (1 + Real.log (⌊x⌋₊ : ℝ)) :=
        nat_vonMangoldt_div_self_le_sharp hfl
    _ ≤ (Real.log 4 + 4 / Real.exp 1) * (1 + Real.log x) := by nlinarith [hCnn, hlog]

/-! ## Part C — the per-tooth logarithmic bound -/

/-- **THE PER-TOOTH BOUND** (`vonMangoldt_le_log`, first tree use): a single tooth is bounded by
`(log n/√n)·A` — sharper at one tooth than any route through the aggregate. -/
theorem abs_tooth_le_log {g : ℝ → ℝ} {A : ℝ} (hA : ∀ t, |autocorr g t| ≤ A)
    {n : ℕ} (hn : 1 ≤ n) : |tooth n g| ≤ Real.log n / Real.sqrt n * A := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  have h1 : |tooth n g| ≤ Λ n / Real.sqrt n * A := abs_tooth_le hA n
  have h2 : Λ n / Real.sqrt n ≤ Real.log n / Real.sqrt n := by
    gcongr
    exact ArithmeticFunction.vonMangoldt_le_log
  calc |tooth n g| ≤ Λ n / Real.sqrt n * A := h1
    _ ≤ Real.log n / Real.sqrt n * A := mul_le_mul_of_nonneg_right h2 hA0

/-! ## Part D — THE WELD (census brick 4): the sharp carrier's first unconditional ceiling -/

/-- **THE WELD.** `PoleCombDominance.combSharp_eq` (never before consumed) meets the sharp
tilted law: the untapered mirror-mode comb obeys
`combSharp L ≤ e^{L/2}·(log 4 + 4/e)·(1 + L)` at every level `L ≥ 0`. Against
`poleSharp L ~ e^L/2` the pole/comb gap is now explicit and unconditional at every finite
level; the asymptotic composition (`pole − comb → +∞`) stays open as flagged in
`PoleCombDominance`'s own header. -/
theorem combSharp_le {L : ℝ} (hL : 0 ≤ L) :
    PoleCombDominance.combSharp L
      ≤ Real.exp (L / 2) * ((Real.log 4 + 4 / Real.exp 1) * (1 + L)) := by
  have hx : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp hL
  have hsum := sum_vonMangoldt_div_self_le_sharp hx
  rw [Real.log_exp] at hsum
  have hψ : 0 ≤ Chebyshev.psi (Real.exp L) := Chebyshev.psi_nonneg _
  rw [PoleCombDominance.combSharp_eq L]
  have hexp : (0 : ℝ) < Real.exp (L / 2) := Real.exp_pos _
  have hneg : 0 ≤ Real.exp (-L / 2) * Chebyshev.psi (Real.exp L) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hexp.le]

end RiemannHypothesis.CombSharp
