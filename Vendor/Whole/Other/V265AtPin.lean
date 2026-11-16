-- VENDORED from intake/raw/lattice_collab/pin/V265AtPin.lean@d3a8bdd5 (whole file, sealed as it is; source sha256 a6fcfd9a11ff0d177d56c1fd6632e016f31047919b1577afabf14a18c8be36b0): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own test (2026-11-08; Tom: "Yes, test it"): Seth Schultz's V265 laid out at the pin (Lean v4.33.1, Mathlib 0df444a)
-- against our sealed RH.Collab.Mellin.riemannHypothesis_of_twisted_bound.
-- Source: seth-schultz/lattice-collab @ bf2ab0ad7704b62da3f9610159157b12a8c3886e (branch seth-gh-2026-10-31),
-- research/candidates/v265-determinant-rh-bridge/MertensNormalization.lean (lines 2-174) followed by
-- DeterminantRHBridge.lean (lines 4-644), both read end to end. Changes: the imports `MertensNormalization` and
-- `OriginalMellinRH` replaced by our frozen door's module; `Generations.` -> `RH.Collab.Mellin.` (our port's namespace,
-- vonM/psum/twist/symTwist character-for-character the same); one drift fix: `simp only at h` in `abs_sum_Ico_le` (source
-- DeterminantRHBridge.lean:341) removed, a no-op at v4.33.1 where `Finset.sum_Ico_consecutive` is already beta-reduced and a
-- no-progress `simp` is an error. Otherwise verbatim. Intake only: not built, not in the DAG.
import Mathlib
import Theorems.Thm_RH_Collab_Mellin_riemannHypothesis_of_twisted_bound

/-!
# V265 Step 0: the Mertens normalization, unconditional and Mathlib-only

For every `N : ℕ`,
`|Σ_{1 ≤ n ≤ N} (Λ(n) − 1)/n| ≤ log 4 + 4` (so also `≤ log 4 + 6`, the paper value).

Proof route (V265 DERIVATION.md, Step 0):
* `log N! = Σ_{d ≤ N} ⌊N/d⌋ Λ(d)` (unique factorization, `ArithmeticFunction.vonMangoldt_sum`);
* `0 ≤ N Σ_{d ≤ N} Λ(d)/d − log N! ≤ ψ(N) ≤ (log 4 + 4) N` (`Chebyshev.psi_le_const_mul_self`);
* `N log N − N ≤ log N! ≤ N log N` (`Nat.factorial_le_pow`, `Real.pow_div_factorial_le_exp`);
* `log (N+1) ≤ H_N ≤ 1 + log N` (`log_add_one_le_harmonic`, `harmonic_le_one_add_log`).

The three lemmas `log_factorial_eq_sum_log`, `card_Icc_filter_dvd` and
`log_factorial_eq_sum_vonMangoldt` are adapted (renamespaced, otherwise the same proofs) from
`formal/legacy/Generations/components/Rigidity.lean`
(sha256 d9701f603408131be31418f01d710d141ef52d1a573fb8223b8604a61fe4320c, lines 68-74,
77-80 and 83-98).
The legacy `Generations` module is not imported.
-/

open Finset

namespace DesertTargetAudit.V265

open ArithmeticFunction

/-- Adapted from Rigidity.lean:68-74 (`Generations.log_factorial_eq_sum_log`). -/
lemma log_factorial_eq_sum_log (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Icc 1 N, Real.log n := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      Finset.sum_Icc_succ_top (by omega)]
    ring

/-- Adapted from Rigidity.lean:77-80 (`Generations.card_Icc_filter_dvd`). -/
lemma card_Icc_filter_dvd (N d : ℕ) : ((Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have h : Icc 1 N = Ioc 0 N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h, Nat.Ioc_filter_dvd_card_eq_div]

/-- `log N! = Σ_{d ≤ N} ⌊N/d⌋ Λ(d)`. Adapted from Rigidity.lean:83-98
(`Generations.log_factorial_eq_sum_vonMangoldt`). -/
lemma log_factorial_eq_sum_vonMangoldt (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * Λ d := by
  rw [log_factorial_eq_sum_log]
  have h1 : ∀ n ∈ Icc 1 N, Real.log n = ∑ d ∈ n.divisors, Λ d := fun n _ => vonMangoldt_sum.symm
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := Icc 1 N) (s' := fun d => (Icc 1 N).filter (fun n => d ∣ n))]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_const, card_Icc_filter_dvd, nsmul_eq_mul]
  · intro n d
    simp only [Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hd, -⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      exact ⟨⟨⟨hn1, hnN⟩, hd⟩, hd0, le_trans (Nat.le_of_dvd (by omega) hd) hnN⟩
    · rintro ⟨⟨⟨hn1, hnN⟩, hd⟩, -, -⟩
      exact ⟨⟨hn1, hnN⟩, hd, by omega⟩

/-- `N Σ_{d ≤ N} Λ(d)/d − log N! = Σ_{d ≤ N} Λ(d) (N/d − ⌊N/d⌋)`. -/
lemma mul_sum_div_sub_log_factorial (N : ℕ) :
    (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / d - Real.log (N.factorial : ℝ) =
      ∑ d ∈ Icc 1 N, Λ d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
  rw [log_factorial_eq_sum_vonMangoldt, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The fractional part `N/d − ⌊N/d⌋` lies in `[0, 1)`. -/
lemma natCast_div_bounds (N d : ℕ) :
    ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d ∧ (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h := Nat.lt_floor_add_one ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at h

/-- `Σ_{d ≤ N} Λ(d) = ψ(N) ≤ (log 4 + 4) N` (Chebyshev's bound in Mathlib). -/
lemma sum_vonMangoldt_Icc_le (N : ℕ) : ∑ d ∈ Icc 1 N, Λ d ≤ (Real.log 4 + 4) * N := by
  have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  have he : Chebyshev.psi (N : ℝ) = ∑ d ∈ Icc 1 N, Λ d := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    rfl
  rw [he] at h
  exact h

/-- `0 ≤ N Σ Λ(d)/d − log N! ≤ (log 4 + 4) N`. -/
lemma mul_sum_div_sub_log_factorial_bounds (N : ℕ) :
    0 ≤ (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / d - Real.log (N.factorial : ℝ) ∧
      (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / d - Real.log (N.factorial : ℝ) ≤ (Real.log 4 + 4) * N := by
  rw [mul_sum_div_sub_log_factorial]
  constructor
  · refine Finset.sum_nonneg fun d _ => ?_
    have := (natCast_div_bounds N d).1
    exact mul_nonneg vonMangoldt_nonneg (by linarith)
  · refine le_trans (Finset.sum_le_sum fun d _ => ?_) (sum_vonMangoldt_Icc_le N)
    have := (natCast_div_bounds N d).2
    exact mul_le_of_le_one_right vonMangoldt_nonneg (by linarith)

lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with h0 | _
  · subst h0; simp
  have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  calc Real.log (N.factorial : ℝ) ≤ Real.log ((N : ℝ) ^ N) := Real.log_le_log hpos h1
    _ = N * Real.log N := by rw [Real.log_pow]

lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  have h := Real.pow_div_factorial_le_exp (x := (N : ℝ)) (Nat.cast_nonneg N) N
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (N : ℝ) ^ N ≤ Real.exp N * N.factorial := by
    rw [div_le_iff₀ hpos] at h; exact h
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at h3
  linarith

lemma sum_one_div_eq_harmonic (N : ℕ) : ∑ n ∈ Icc 1 N, (1 : ℝ) / n = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [one_div]

/-- Two-sided form: `−2 ≤ Σ_{n ≤ N} (Λ(n) − 1)/n ≤ log 4 + 4`. -/
theorem sum_vonMangoldt_sub_one_div_bounds (N : ℕ) :
    -2 ≤ ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n ∧
      ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n ≤ Real.log 4 + 4 := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    constructor <;> linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [sub_div, Finset.sum_sub_distrib]
  set S := ∑ d ∈ Icc 1 N, Λ d / d with hS
  rw [sum_one_div_eq_harmonic]
  have hH1 := log_add_one_le_harmonic N
  have hH2 := harmonic_le_one_add_log N
  have hlogN : Real.log N ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log hNpos (by push_cast; linarith)
  obtain ⟨hg0, hg1⟩ := mul_sum_div_sub_log_factorial_bounds N
  rw [← hS] at hg0 hg1
  have hL1 := log_factorial_le N
  have hL2 := log_factorial_ge N
  have hS1 : Real.log N - 1 ≤ S := by
    have : (N : ℝ) * (Real.log N - 1) ≤ N * S := by linarith
    exact le_of_mul_le_mul_left this hNpos
  have hS2 : S ≤ Real.log N + (Real.log 4 + 4) := by
    have : (N : ℝ) * S ≤ N * (Real.log N + (Real.log 4 + 4)) := by linarith
    exact le_of_mul_le_mul_left this hNpos
  constructor <;> linarith

/-- **Explicit normalization**: `|Σ_{n ≤ N} (Λ(n) − 1)/n| ≤ log 4 + 4` for every `N`. -/
theorem abs_sum_vonMangoldt_sub_one_div_le_explicit (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n| ≤ Real.log 4 + 4 := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨h1, h2⟩ := sum_vonMangoldt_sub_one_div_bounds N
  exact abs_le.mpr ⟨by linarith, h2⟩

/-- The paper value `log 4 + 6` (DERIVATION.md Step 0). -/
theorem abs_sum_vonMangoldt_sub_one_div_le_paper (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n| ≤ Real.log 4 + 6 := by
  have := abs_sum_vonMangoldt_sub_one_div_le_explicit N
  linarith

/-- **The normalization** (packet statement). -/
theorem abs_sum_vonMangoldt_sub_one_div_le :
    ∃ B : ℝ, ∀ N : ℕ,
      |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n| ≤ B :=
  ⟨Real.log 4 + 4, abs_sum_vonMangoldt_sub_one_div_le_explicit⟩

end DesertTargetAudit.V265


/-!
# V265 (P-DB1): the two-width determinant bound implies RH (conditional bridge)

Objects (packet definitions, verbatim): `f n = Λ(n) − 1`; the block `blk x w = Ico ⌈x⌉₊ ⌈w x⌉₊`
(`n ∈ blk x w ↔ x ≤ n < w x`); the determinant `detBlk x w = h·S1 − H·Sh` with
`h = Σ n^{-1/2}`, `H = Σ 1/n`, `S1 = Σ f(n)/n`, `Sh = Σ f(n) n^{-1/2}` over the block; the mean
`meanBlk x = S1/H` on `blk x 2`.

`TwoWidthBound` is a stated `Prop` (not asserted): for every `ε > 0`, eventually
`|detBlk x 2| + |detBlk x 4| ≤ C x^ε`.

Unconditional: `mem_blk`, `adjacent_identity` (exact), `coef_lower` (explicit),
`cutoff_recovery` (from any block bound), `psum_symTwist_zero` (interface reading).
Conditional on `TwoWidthBound`: `mean_bound`, `block_bound`, `riemannHypothesis_of_twoWidthBound`
(through `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound 0`, unchanged `OriginalMellinRH`).
The normalization is `MertensNormalization.abs_sum_vonMangoldt_sub_one_div_le_explicit`.
-/

open Finset Filter Asymptotics

namespace DesertTargetAudit.V265

noncomputable def f (n : ℕ) : ℝ := (ArithmeticFunction.vonMangoldt n : ℝ) - 1

noncomputable def blk (x w : ℝ) : Finset ℕ := Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊

noncomputable def detBlk (x w : ℝ) : ℝ :=
  (∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk x w, f n / n) -
    (∑ n ∈ blk x w, (1 : ℝ) / n) * (∑ n ∈ blk x w, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)))

def TwoWidthBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → |detBlk x 2| + |detBlk x 4| ≤ C * x ^ ε

noncomputable def meanBlk (x : ℝ) : ℝ :=
  (∑ n ∈ blk x 2, f n / n) / (∑ n ∈ blk x 2, (1 : ℝ) / n)

/-! ### Blocks -/

theorem mem_blk (x w : ℝ) (n : ℕ) : n ∈ blk x w ↔ x ≤ n ∧ (n : ℝ) < w * x := by
  simp only [blk, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

lemma pos_of_mem_blk {x w : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ∈ blk x w) : (0 : ℝ) < n :=
  lt_of_lt_of_le hx ((mem_blk x w n).1 hn).1

lemma card_blk_ge (y w : ℝ) (hy : 0 ≤ y) (hw : 1 ≤ w) :
    (w - 1) * y - 1 ≤ ((blk y w).card : ℝ) := by
  have hle : ⌈y⌉₊ ≤ ⌈w * y⌉₊ := Nat.ceil_mono (by nlinarith)
  rw [blk, Nat.card_Ico, Nat.cast_sub hle]
  have h1 := Nat.le_ceil (w * y)
  have h2 := Nat.ceil_lt_add_one hy
  nlinarith

lemma card_blk_le (y w : ℝ) (hy : 0 ≤ y) (hw : 1 ≤ w) :
    ((blk y w).card : ℝ) ≤ (w - 1) * y + 1 := by
  have hle : ⌈y⌉₊ ≤ ⌈w * y⌉₊ := Nat.ceil_mono (by nlinarith)
  rw [blk, Nat.card_Ico, Nat.cast_sub hle]
  have h1 := Nat.le_ceil y
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ w * y by nlinarith)
  nlinarith

lemma H_ge (y w : ℝ) (hy : 0 < y) (hw : 1 ≤ w) :
    ((w - 1) * y - 1) / (w * y) ≤ ∑ n ∈ blk y w, (1 : ℝ) / n := by
  have hwy : 0 < w * y := mul_pos (by linarith) hy
  calc ((w - 1) * y - 1) / (w * y) ≤ ((blk y w).card : ℝ) / (w * y) :=
        div_le_div_of_nonneg_right (card_blk_ge y w hy.le hw) hwy.le
    _ = ∑ n ∈ blk y w, (1 : ℝ) / (w * y) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ n ∈ blk y w, (1 : ℝ) / n := Finset.sum_le_sum fun n hn => by
        have := (mem_blk y w n).1 hn
        exact one_div_le_one_div_of_le (lt_of_lt_of_le hy this.1) this.2.le

lemma H_le (y w : ℝ) (hy : 0 < y) (hw : 1 ≤ w) :
    ∑ n ∈ blk y w, (1 : ℝ) / n ≤ ((w - 1) * y + 1) / y := by
  calc ∑ n ∈ blk y w, (1 : ℝ) / n ≤ ∑ n ∈ blk y w, (1 : ℝ) / y :=
        Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le hy ((mem_blk y w n).1 hn).1
    _ = ((blk y w).card : ℝ) / y := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((w - 1) * y + 1) / y := div_le_div_of_nonneg_right (card_blk_le y w hy.le hw) hy.le

lemma H_nonneg (y w : ℝ) (hy : 0 < y) : 0 ≤ ∑ n ∈ blk y w, (1 : ℝ) / n :=
  Finset.sum_nonneg fun _ hn => (one_div_pos.2 (pos_of_mem_blk hy hn)).le

lemma H_pos (y w : ℝ) (hy : 1 ≤ y) (hw : 2 ≤ w) : 0 < ∑ n ∈ blk y w, (1 : ℝ) / n := by
  apply Finset.sum_pos
  · intro n hn; exact one_div_pos.2 (pos_of_mem_blk (by linarith) hn)
  · refine ⟨⌈y⌉₊, (mem_blk y w _).2 ⟨Nat.le_ceil y, ?_⟩⟩
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    nlinarith

/-- `H_{blk y 2} ≥ 1/4` for `y ≥ 2`. -/
lemma H2_ge (y : ℝ) (hy : 2 ≤ y) : 1 / 4 ≤ ∑ n ∈ blk y 2, (1 : ℝ) / n := by
  refine le_trans ?_ (H_ge y 2 (by linarith) (by norm_num))
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- `H_{blk y 2} ≤ 2` for `y ≥ 1`. -/
lemma H2_le (y : ℝ) (hy : 1 ≤ y) : ∑ n ∈ blk y 2, (1 : ℝ) / n ≤ 2 := by
  refine le_trans (H_le y 2 (by linarith) (by norm_num)) ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- `H_{blk y 4} ≤ 4` for `y ≥ 1`. -/
lemma H4_le (y : ℝ) (hy : 1 ≤ y) : ∑ n ∈ blk y 4, (1 : ℝ) / n ≤ 4 := by
  refine le_trans (H_le y 4 (by linarith) (by norm_num)) ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma blk_union (x : ℝ) (hx : 0 ≤ x) : blk x 2 ∪ blk (2 * x) 2 = blk x 4 := by
  have h : (2 : ℝ) * (2 * x) = 4 * x := by ring
  simp only [blk]
  rw [h]
  exact Finset.Ico_union_Ico_eq_Ico (Nat.ceil_mono (by linarith)) (Nat.ceil_mono (by linarith))

lemma blk_disjoint (x : ℝ) : Disjoint (blk x 2) (blk (2 * x) 2) := by
  simp only [blk]
  exact Finset.Ico_disjoint_Ico_consecutive _ _ _

lemma sum_blk_four (x : ℝ) (hx : 0 ≤ x) (g : ℕ → ℝ) :
    Finset.sum (blk x 4) g = Finset.sum (blk x 2) g + Finset.sum (blk (2 * x) 2) g := by
  rw [← blk_union x hx, Finset.sum_union (blk_disjoint x)]

/-! ### Step 1: the exact adjacent-block identity -/

/-- **Adjacent-block identity** (law of total covariance), with `A = blk x 2`, `B = blk (2x) 2`,
`U = blk x 4`: `(h_B H_A − h_A H_B)(a(x) − a(2x)) = Δ_U − (H_U/H_A) Δ_A − (H_U/H_B) Δ_B`. -/
theorem adjacent_identity (x : ℝ) (hx : 1 ≤ x) :
    ((∑ n ∈ blk (2 * x) 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk x 2, (1 : ℝ) / n) -
        (∑ n ∈ blk x 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk (2 * x) 2, (1 : ℝ) / n)) *
      (meanBlk x - meanBlk (2 * x)) =
    detBlk x 4 - ((∑ n ∈ blk x 4, (1 : ℝ) / n) / (∑ n ∈ blk x 2, (1 : ℝ) / n)) * detBlk x 2 -
      ((∑ n ∈ blk x 4, (1 : ℝ) / n) / (∑ n ∈ blk (2 * x) 2, (1 : ℝ) / n)) * detBlk (2 * x) 2 := by
  have hA := (H_pos x 2 hx le_rfl).ne'
  have hB := (H_pos (2 * x) 2 (by linarith) le_rfl).ne'
  simp only [detBlk, meanBlk, sum_blk_four x (by linarith)]
  field_simp
  ring

/-! ### The coefficient lower bound -/

lemma rpow_neg_half_eq {n : ℝ} (hn : 0 < n) : n ^ (-(1 / 2 : ℝ)) = Real.sqrt n / n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
    div_eq_div_iff hs.ne' hn.ne', one_mul, Real.mul_self_sqrt hn.le]

lemma rpow_neg_half_le {n s : ℝ} (hn : 0 < n) (hs : Real.sqrt n ≤ s) :
    n ^ (-(1 / 2 : ℝ)) ≤ s / n := by
  rw [rpow_neg_half_eq hn]; exact div_le_div_of_nonneg_right hs hn.le

lemma le_rpow_neg_half {n s : ℝ} (hn : 0 < n) (hs : s ≤ Real.sqrt n) :
    s / n ≤ n ^ (-(1 / 2 : ℝ)) := by
  rw [rpow_neg_half_eq hn]; exact div_le_div_of_nonneg_right hs hn.le

/-- `h_{blk y 2} ≤ √(2y) H_{blk y 2}` for `y > 0`. -/
lemma h2_le (y : ℝ) (hy : 0 < y) :
    ∑ n ∈ blk y 2, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt (2 * y) * ∑ n ∈ blk y 2, (1 : ℝ) / n := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hm := (mem_blk y 2 n).1 hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hy hm.1
  have := rpow_neg_half_le hn0 (Real.sqrt_le_sqrt hm.2.le)
  rw [mul_one_div]; exact this

lemma blk_three_subset (x : ℝ) : blk (3 * x) (4 / 3) ⊆ blk (2 * x) 2 := by
  intro n hn
  rw [mem_blk] at hn ⊢
  constructor <;> nlinarith [hn.1, hn.2]

/-- **Coefficient lower bound**, `x ≥ 2`:
`(√3 − √2)/32 · √x ≤ h_B H_A − h_A H_B`. -/
theorem coef_lower (x : ℝ) (hx : 2 ≤ x) :
    (Real.sqrt 3 - Real.sqrt 2) / 32 * Real.sqrt x ≤
      (∑ n ∈ blk (2 * x) 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk x 2, (1 : ℝ) / n) -
        (∑ n ∈ blk x 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk (2 * x) 2, (1 : ℝ) / n) := by
  have hx0 : 0 < x := by linarith
  set hA := ∑ n ∈ blk x 2, (n : ℝ) ^ (-(1 / 2 : ℝ)) with hhA
  set HA := ∑ n ∈ blk x 2, (1 : ℝ) / n with hHA
  set hB := ∑ n ∈ blk (2 * x) 2, (n : ℝ) ^ (-(1 / 2 : ℝ)) with hhB
  set HB := ∑ n ∈ blk (2 * x) 2, (1 : ℝ) / n with hHB
  set HC := ∑ n ∈ blk (3 * x) (4 / 3), (1 : ℝ) / n with hHC
  set c := Real.sqrt (3 * x) - Real.sqrt (2 * x) with hc
  have hc0 : 0 ≤ c := sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))
  have hceq : c = (Real.sqrt 3 - Real.sqrt 2) * Real.sqrt x := by
    rw [hc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hAup : hA ≤ Real.sqrt (2 * x) * HA := h2_le x hx0
  have hHA4 : 1 / 4 ≤ HA := H2_ge x hx
  have hHB0 : 0 ≤ HB := H_nonneg _ _ (by linarith)
  have hHC8 : 1 / 8 ≤ HC := by
    refine le_trans ?_ (H_ge (3 * x) (4 / 3) (by linarith) (by norm_num))
    rw [le_div_iff₀ (by linarith)]
    linarith
  -- `h_B ≥ √(2x) H_B + c H_C`
  have hBlow : Real.sqrt (2 * x) * HB + c * HC ≤ hB := by
    set g : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 / 2 : ℝ)) - Real.sqrt (2 * x) / n with hg
    have hsplit : hB = Real.sqrt (2 * x) * HB + ∑ n ∈ blk (2 * x) 2, g n := by
      rw [hhB, hHB, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hg]; ring
    have hg0 : ∀ n ∈ blk (2 * x) 2, 0 ≤ g n := fun n hn => by
      have hm := (mem_blk _ _ n).1 hn
      have hn0 : (0 : ℝ) < n := by linarith [hm.1]
      exact sub_nonneg.2 (le_rpow_neg_half hn0 (Real.sqrt_le_sqrt hm.1))
    have hsub : ∑ n ∈ blk (3 * x) (4 / 3), g n ≤ ∑ n ∈ blk (2 * x) 2, g n :=
      Finset.sum_le_sum_of_subset_of_nonneg (blk_three_subset x)
        (fun n hn _ => hg0 n hn)
    have hCg : c * HC ≤ ∑ n ∈ blk (3 * x) (4 / 3), g n := by
      rw [hHC, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hm := (mem_blk _ _ n).1 hn
      have hn0 : (0 : ℝ) < n := by linarith [hm.1]
      have h3 := le_rpow_neg_half hn0 (Real.sqrt_le_sqrt hm.1)
      rw [hg, hc]
      simp only
      rw [mul_one_div, sub_div]
      linarith
    linarith
  have e1 := mul_le_mul_of_nonneg_right hBlow (show 0 ≤ HA by linarith)
  have e2 := mul_le_mul_of_nonneg_right hAup hHB0
  have e3 : c * (1 / 8) ≤ c * HC := mul_le_mul_of_nonneg_left hHC8 hc0
  have e4 : c * HC * (1 / 4) ≤ c * HC * HA :=
    mul_le_mul_of_nonneg_left hHA4 (mul_nonneg hc0 (by linarith))
  have hgoal : (Real.sqrt 3 - Real.sqrt 2) / 32 * Real.sqrt x = c / 32 := by rw [hceq]; ring
  rw [hgoal]
  nlinarith

/-! ### Step 1 consequence: the adjacent difference of means -/

lemma coef_const_pos : 0 < (Real.sqrt 3 - Real.sqrt 2) / 32 := by
  have : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma two_mul_rpow_le {x δ : ℝ} (hx : 0 ≤ x) (hδ1 : δ ≤ 1) :
    (2 * x) ^ δ ≤ 2 * x ^ δ := by
  rw [Real.mul_rpow (by norm_num) hx]
  have : (2 : ℝ) ^ δ ≤ 2 := by
    calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx _)

lemma step1 (h : TwoWidthBound) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C D₁ X₁ : ℝ, 0 ≤ C ∧ 0 ≤ D₁ ∧ 2 ≤ X₁ ∧
      (∀ x, X₁ ≤ x → |detBlk x 2| ≤ C * x ^ δ) ∧
      (∀ x, X₁ ≤ x → |meanBlk x - meanBlk (2 * x)| ≤ D₁ * x ^ (δ - 1 / 2)) := by
  obtain ⟨C, X₀, hC⟩ := h δ hδ0
  set C' := max C 0
  set X₁ := max X₀ 2
  set c := (Real.sqrt 3 - Real.sqrt 2) / 32
  have hc := coef_const_pos
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hbound : ∀ x, X₁ ≤ x → |detBlk x 2| + |detBlk x 4| ≤ C' * x ^ δ := fun x hx => by
    have hx0 : 0 ≤ x := by linarith [le_max_right X₀ 2]
    exact le_trans (hC x (le_trans (le_max_left _ _) hx))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0 _))
  refine ⟨C', 49 * C' / c, X₁, hC'0, div_nonneg (by linarith) hc.le, le_max_right _ _,
    fun x hx => by linarith [hbound x hx, abs_nonneg (detBlk x 4)], fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hb1 := hbound x hx
  have hb2 := hbound (2 * x) (by linarith)
  have h2x := two_mul_rpow_le hx0.le hδ1
  have hxδ : 0 ≤ x ^ δ := Real.rpow_nonneg hx0.le _
  have hid := adjacent_identity x (by linarith)
  have hco := coef_lower x hx2
  set coef := (∑ n ∈ blk (2 * x) 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk x 2, (1 : ℝ) / n) -
        (∑ n ∈ blk x 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk (2 * x) 2, (1 : ℝ) / n)
  set HU := ∑ n ∈ blk x 4, (1 : ℝ) / n
  set HA := ∑ n ∈ blk x 2, (1 : ℝ) / n
  set HB := ∑ n ∈ blk (2 * x) 2, (1 : ℝ) / n
  have hHU0 : 0 ≤ HU := H_nonneg _ _ hx0
  have hHU4 : HU ≤ 4 := H4_le x (by linarith)
  have hHA : 1 / 4 ≤ HA := H2_ge x hx2
  have hHB : 1 / 4 ≤ HB := H2_ge (2 * x) (by linarith)
  have hr1 : |HU / HA| ≤ 16 := by
    rw [abs_of_nonneg (div_nonneg hHU0 (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  have hr2 : |HU / HB| ≤ 16 := by
    rw [abs_of_nonneg (div_nonneg hHU0 (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hcoefpos : 0 < c * Real.sqrt x := mul_pos hc hsqrt
  -- |RHS| ≤ 49 C' x^δ
  have hRHS : |detBlk x 4 - HU / HA * detBlk x 2 - HU / HB * detBlk (2 * x) 2| ≤
      49 * C' * x ^ δ := by
    have t1 : |HU / HA * detBlk x 2| ≤ 16 * |detBlk x 2| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
    have t2 : |HU / HB * detBlk (2 * x) 2| ≤ 16 * |detBlk (2 * x) 2| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr2 (abs_nonneg _)
    have t3 := abs_sub (detBlk x 4 - HU / HA * detBlk x 2) (HU / HB * detBlk (2 * x) 2)
    have t4 := abs_sub (detBlk x 4) (HU / HA * detBlk x 2)
    have hB4 := abs_nonneg (detBlk (2 * x) 4)
    have hA4 := abs_nonneg (detBlk x 4)
    have hA2 := abs_nonneg (detBlk x 2)
    have hpos : 0 ≤ C' * x ^ δ := mul_nonneg hC'0 hxδ
    have : C' * (2 * x) ^ δ ≤ C' * (2 * x ^ δ) := mul_le_mul_of_nonneg_left h2x hC'0
    linarith
  have hprod : (c * Real.sqrt x) * |meanBlk x - meanBlk (2 * x)| ≤ 49 * C' * x ^ δ := by
    have hcoef0 : 0 < coef := lt_of_lt_of_le hcoefpos hco
    calc (c * Real.sqrt x) * |meanBlk x - meanBlk (2 * x)|
        ≤ coef * |meanBlk x - meanBlk (2 * x)| :=
          mul_le_mul_of_nonneg_right hco (abs_nonneg _)
      _ = |coef * (meanBlk x - meanBlk (2 * x))| := by
          rw [abs_mul, abs_of_pos hcoef0]
      _ = |detBlk x 4 - HU / HA * detBlk x 2 - HU / HB * detBlk (2 * x) 2| := by rw [hid]
      _ ≤ 49 * C' * x ^ δ := hRHS
  have hexp : x ^ (δ - 1 / 2) = x ^ δ / Real.sqrt x := by
    rw [Real.rpow_sub hx0, ← Real.sqrt_eq_rpow]
  rw [hexp, show 49 * C' / c * (x ^ δ / Real.sqrt x) = 49 * C' * x ^ δ / (c * Real.sqrt x) by
    field_simp, le_div_iff₀ hcoefpos]
  linarith

/-! ### Step 2: the mean is forced to zero (no limits) -/

lemma sum_blocks (g : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    ∑ k ∈ range K, ∑ n ∈ blk (2 ^ k * x) 2, g n = ∑ n ∈ Ico ⌈x⌉₊ ⌈2 ^ K * x⌉₊, g n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, blk, show (2 : ℝ) * (2 ^ K * x) = 2 ^ (K + 1) * x by ring]
    refine Finset.sum_Ico_consecutive _ (Nat.ceil_mono ?_) (Nat.ceil_mono ?_)
    · exact le_mul_of_one_le_left hx (one_le_pow₀ (by norm_num))
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)) hx

lemma abs_sum_Ico_one (M : ℕ) : |∑ n ∈ Ico 1 M, f n / n| ≤ Real.log 4 + 4 := by
  cases M with
  | zero =>
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    simp only [Finset.sum_empty, abs_zero, Finset.Ico_eq_empty_of_le,
      zero_le_one]
    linarith
  | succ m =>
    rw [Finset.Ico_add_one_right_eq_Icc]
    exact abs_sum_vonMangoldt_sub_one_div_le_explicit m

lemma abs_sum_Ico_le (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    |∑ n ∈ Ico a b, f n / n| ≤ 2 * (Real.log 4 + 4) := by
  have h := Finset.sum_Ico_consecutive (fun n => f n / n) ha hab
  have hA := abs_le.mp (abs_sum_Ico_one a)
  have hB := abs_le.mp (abs_sum_Ico_one b)
  exact abs_le.mpr ⟨by linarith [hA.1, hA.2, hB.1, hB.2], by linarith [hA.1, hA.2, hB.1, hB.2]⟩

lemma two_pow_mul_rpow (x e : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (2 ^ k * x) ^ e = ((2 : ℝ) ^ e) ^ k * x ^ e := by
  rw [Real.mul_rpow (pow_nonneg (by norm_num) k) hx, ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (k : ℝ) e, Real.rpow_mul_natCast (by norm_num)]

lemma S1_eq_mean_mul (y : ℝ) (hy : 1 ≤ y) :
    ∑ n ∈ blk y 2, f n / n = meanBlk y * ∑ n ∈ blk y 2, (1 : ℝ) / n := by
  rw [meanBlk, div_mul_cancel₀ _ (H_pos y 2 hy le_rfl).ne']

lemma step2 {D₁ X₁ e : ℝ} (hD : 0 ≤ D₁) (hX : 2 ≤ X₁) (he : e < 0)
    (h1 : ∀ x, X₁ ≤ x → |meanBlk x - meanBlk (2 * x)| ≤ D₁ * x ^ e) :
    ∀ x, X₁ ≤ x → |meanBlk x| ≤ D₁ / (1 - 2 ^ e) * x ^ e := by
  intro x hx
  have hx2 : 2 ≤ x := le_trans hX hx
  have hx0 : 0 ≤ x := by linarith
  set r : ℝ := 2 ^ e with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have hxe : 0 ≤ x ^ e := Real.rpow_nonneg hx0 _
  set E := D₁ / (1 - r) * x ^ e with hE
  have hk1 : ∀ k : ℕ, x ≤ 2 ^ k * x := fun k =>
    le_mul_of_one_le_left hx0 (one_le_pow₀ (by norm_num))
  -- telescoping
  have htel : ∀ k : ℕ, |meanBlk (2 ^ k * x) - meanBlk x| ≤
      D₁ * x ^ e * ∑ j ∈ range k, r ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := h1 (2 ^ k * x) (le_trans hx (hk1 k))
      rw [show (2 : ℝ) * (2 ^ k * x) = 2 ^ (k + 1) * x by ring,
        two_pow_mul_rpow x e hx0 k] at hstep
      rw [abs_sub_comm] at hstep
      rw [sum_range_succ]
      calc |meanBlk (2 ^ (k + 1) * x) - meanBlk x|
          ≤ |meanBlk (2 ^ (k + 1) * x) - meanBlk (2 ^ k * x)| +
              |meanBlk (2 ^ k * x) - meanBlk x| := abs_sub_le _ _ _
        _ ≤ D₁ * (r ^ k * x ^ e) + D₁ * x ^ e * ∑ j ∈ range k, r ^ j := add_le_add hstep ih
        _ = D₁ * x ^ e * (∑ j ∈ range k, r ^ j + r ^ k) := by ring
  have hgeom : ∀ k : ℕ, ∑ j ∈ range k, r ^ j ≤ 1 / (1 - r) := fun k => by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hr0 hr1
    rwa [pow_zero, ← Finset.range_eq_Ico] at this
  have hdev : ∀ k : ℕ, |meanBlk (2 ^ k * x) - meanBlk x| ≤ E := fun k => by
    refine le_trans (htel k) ?_
    rw [hE, show D₁ / (1 - r) * x ^ e = D₁ * x ^ e * (1 / (1 - r)) by ring]
    exact mul_le_mul_of_nonneg_left (hgeom k) (mul_nonneg hD hxe)
  have hblocks := sum_blocks (fun n => f n / n) x hx0
  have hsumbound : ∀ K : ℕ, |∑ k ∈ range K, ∑ n ∈ blk (2 ^ k * x) 2, f n / n| ≤
      2 * (Real.log 4 + 4) := fun K => by
    rw [hblocks K]
    exact abs_sum_Ico_le _ _ (Nat.one_le_ceil_iff.2 (by linarith))
      (Nat.ceil_mono (hk1 K))
  have hHk : ∀ k : ℕ, 1 / 4 ≤ ∑ n ∈ blk (2 ^ k * x) 2, (1 : ℝ) / n := fun k =>
    H2_ge _ (le_trans hx2 (hk1 k))
  have hS1k : ∀ k : ℕ, ∑ n ∈ blk (2 ^ k * x) 2, f n / n =
      meanBlk (2 ^ k * x) * ∑ n ∈ blk (2 ^ k * x) 2, (1 : ℝ) / n := fun k =>
    S1_eq_mean_mul _ (by linarith [hk1 k])
  set B := 2 * (Real.log 4 + 4) with hB
  rw [abs_le]
  constructor
  · by_contra hneg
    push_neg at hneg
    set η := -E - meanBlk x with hη
    have hη0 : 0 < η := by linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (4 * B / η)
    have hterm : ∀ k ∈ range K, ∑ n ∈ blk (2 ^ k * x) 2, f n / n ≤ -(η / 4) := fun k _ => by
      rw [hS1k k]
      have hd := (abs_le.mp (hdev k)).2
      have hmk : meanBlk (2 ^ k * x) ≤ -η := by linarith
      have := hHk k
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have habs := (abs_le.mp (hsumbound K)).1
    have : 4 * B < K * η := by rwa [div_lt_iff₀ hη0] at hK
    nlinarith
  · by_contra hpos
    push_neg at hpos
    set η := meanBlk x - E with hη
    have hη0 : 0 < η := by linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (4 * B / η)
    have hterm : ∀ k ∈ range K, η / 4 ≤ ∑ n ∈ blk (2 ^ k * x) 2, f n / n := fun k _ => by
      rw [hS1k k]
      have hd := (abs_le.mp (hdev k)).1
      have hmk : η ≤ meanBlk (2 ^ k * x) := by linarith
      have := hHk k
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have habs := (abs_le.mp (hsumbound K)).2
    have : 4 * B < K * η := by rwa [div_lt_iff₀ hη0] at hK
    nlinarith

/-! ### The δ-level conditional bounds -/

lemma delta_bounds (h : TwoWidthBound) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ∃ C D₂ X₁ : ℝ, 0 ≤ C ∧ 0 ≤ D₂ ∧ 2 ≤ X₁ ∧
      (∀ x, X₁ ≤ x → |detBlk x 2| ≤ C * x ^ δ) ∧
      (∀ x, X₁ ≤ x → |meanBlk x| ≤ D₂ * x ^ (δ - 1 / 2)) := by
  obtain ⟨C, D₁, X₁, hC, hD, hX, hdet, hdiff⟩ := step1 h hδ0 (by linarith)
  have he : δ - 1 / 2 < 0 := by linarith
  have hr1 : (2 : ℝ) ^ (δ - 1 / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  exact ⟨C, D₁ / (1 - 2 ^ (δ - 1 / 2)), X₁, hC, div_nonneg hD (by linarith), hX, hdet,
    step2 hD hX he hdiff⟩

lemma delta_of_eps {ε : ℝ} (hε : 0 < ε) :
    0 < min (ε / 2) (1 / 4) ∧ min (ε / 2) (1 / 4) < 1 / 2 ∧ min (ε / 2) (1 / 4) ≤ ε := by
  refine ⟨lt_min (by linarith) (by norm_num), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · exact le_trans (min_le_left _ _) (by linarith)

/-- **Mean bound** (conditional on `TwoWidthBound`). -/
theorem mean_bound (h : TwoWidthBound) :
    ∀ ε : ℝ, 0 < ε → ∃ D X₁ : ℝ, ∀ x : ℝ, X₁ ≤ x → |meanBlk x| ≤ D * x ^ (ε - 1 / 2) := by
  intro ε hε
  obtain ⟨hδ0, hδ, hδε⟩ := delta_of_eps hε
  obtain ⟨C, D₂, X₁, -, hD, hX, -, hmean⟩ := delta_bounds h hδ0 hδ
  refine ⟨D₂, X₁, fun x hx => le_trans (hmean x hx) ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hD

/-! ### Step 3: the block sums -/

/-- **Block bound** (conditional on `TwoWidthBound`). -/
theorem block_bound (h : TwoWidthBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ blk x 2, f n * (n : ℝ) ^ (-(1 / 2 : ℝ))| ≤ C * x ^ ε := by
  intro ε hε
  obtain ⟨hδ0, hδ, hδε⟩ := delta_of_eps hε
  set δ := min (ε / 2) (1 / 4)
  obtain ⟨C, D₂, X₁, hC, hD, hX, hdet, hmean⟩ := delta_bounds h hδ0 hδ
  refine ⟨2 * Real.sqrt 2 * D₂ + 4 * C, X₁, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans hX hx
  have hx0 : 0 < x := by linarith
  set hA := ∑ n ∈ blk x 2, (n : ℝ) ^ (-(1 / 2 : ℝ))
  set HA := ∑ n ∈ blk x 2, (1 : ℝ) / n
  set ShA := ∑ n ∈ blk x 2, f n * (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hHApos : 0 < HA := H_pos x 2 (by linarith) le_rfl
  have hHA4 : 1 / 4 ≤ HA := H2_ge x hx2
  have hHA2 : HA ≤ 2 := H2_le x (by linarith)
  have hA0 : 0 ≤ hA := Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hAup : hA ≤ Real.sqrt (2 * x) * HA := h2_le x hx0
  have hrepr : ShA = hA * meanBlk x - detBlk x 2 / HA := by
    have hd : detBlk x 2 = hA * (meanBlk x * HA) - HA * ShA := by
      rw [← S1_eq_mean_mul x (by linarith)]; rfl
    rw [hd]
    field_simp
    ring
  have hsq : Real.sqrt x * x ^ (δ - 1 / 2) = x ^ δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; ring_nf
  have hsq2 : Real.sqrt (2 * x) = Real.sqrt 2 * Real.sqrt x :=
    Real.sqrt_mul (by norm_num) x
  have hxδ : 0 ≤ x ^ δ := Real.rpow_nonneg hx0.le _
  have hm := hmean x hx
  have hdt := hdet x hx
  -- the two pieces
  have p1 : hA * |meanBlk x| ≤ 2 * Real.sqrt 2 * D₂ * x ^ δ := by
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    calc hA * |meanBlk x| ≤ (Real.sqrt 2 * Real.sqrt x * 2) * (D₂ * x ^ (δ - 1 / 2)) := by
          apply mul_le_mul _ hm (abs_nonneg _) (by positivity)
          rw [← hsq2]
          exact le_trans hAup (mul_le_mul_of_nonneg_left hHA2 (Real.sqrt_nonneg _))
      _ = 2 * Real.sqrt 2 * D₂ * (Real.sqrt x * x ^ (δ - 1 / 2)) := by ring
      _ = 2 * Real.sqrt 2 * D₂ * x ^ δ := by rw [hsq]
  have p2 : |detBlk x 2 / HA| ≤ 4 * C * x ^ δ := by
    rw [abs_div, abs_of_pos hHApos, div_le_iff₀ hHApos]
    have : C * x ^ δ * 1 ≤ C * x ^ δ * (4 * HA) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hxδ)
    linarith
  have hfinal : |ShA| ≤ (2 * Real.sqrt 2 * D₂ + 4 * C) * x ^ δ := by
    rw [hrepr]
    have := abs_sub (hA * meanBlk x) (detBlk x 2 / HA)
    rw [abs_mul, abs_of_nonneg hA0] at this
    linarith
  refine le_trans hfinal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hδε) ?_)
  have := Real.sqrt_nonneg 2
  positivity

/-! ### Step 4: every cutoff, exact floor endpoint -/

/-- **Cutoff recovery**: an eventual `O(x^ε)` bound on every block `blk x 2` gives
`Σ_{n ∈ Icc 1 ⌊X⌋₊} f(n) n^{-1/2} = O(X^ε)`. -/
theorem cutoff_recovery
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ blk x 2, f n * (n : ℝ) ^ (-(1 / 2 : ℝ))| ≤ C * x ^ ε) :
    ∀ ε : ℝ, 0 < ε → (fun X : ℝ => ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      =O[Filter.atTop] fun X => X ^ ε := by
  intro ε hε
  obtain ⟨C, X₀, hC⟩ := hb ε hε
  set g : ℕ → ℝ := fun n => f n * (n : ℝ) ^ (-(1 / 2 : ℝ)) with hg
  set C' := max C 0
  set X₀' := max X₀ 1
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hX₀' : 1 ≤ X₀' := le_max_right _ _
  have hblock : ∀ x, X₀' ≤ x → |∑ n ∈ blk x 2, g n| ≤ C' * x ^ ε := fun x hx => by
    have hx0 : 0 ≤ x := by linarith
    exact le_trans (hC x (le_trans (le_max_left _ _) hx))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0 _))
  set Kh := ∑ n ∈ Ico 1 ⌈2 * X₀'⌉₊, |g n| with hKh
  have hKh0 : 0 ≤ Kh := Finset.sum_nonneg fun n _ => abs_nonneg _
  have h2ε : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  set C'' := C' / (2 ^ ε - 1) with hC''
  have hC''0 : 0 ≤ C'' := div_nonneg hC'0 (by linarith)
  have hC''eq : (C'' + C') / 2 ^ ε = C'' := by
    have hne : (2 : ℝ) ^ ε - 1 ≠ 0 := by linarith
    have hmul : C'' * (2 ^ ε - 1) = C' := div_mul_cancel₀ _ hne
    rw [div_eq_iff (by linarith)]
    linear_combination (-1 : ℝ) * hmul
  -- base: `Y < 2 X₀'`
  have hbase : ∀ Y : ℝ, 0 < Y → Y < 2 * X₀' → |∑ n ∈ Ico 1 ⌈Y⌉₊, g n| ≤ Kh + C'' * Y ^ ε := by
    intro Y hY hYX
    have hsub : Ico 1 ⌈Y⌉₊ ⊆ Ico 1 ⌈2 * X₀'⌉₊ :=
      Finset.Ico_subset_Ico_right (Nat.ceil_mono hYX.le)
    have h1 := Finset.abs_sum_le_sum_abs g (Ico 1 ⌈Y⌉₊)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => abs_nonneg (g n))
    have : 0 ≤ C'' * Y ^ ε := mul_nonneg hC''0 (Real.rpow_nonneg hY.le _)
    linarith
  have hind : ∀ m : ℕ, ∀ Y : ℝ, 0 < Y → Y < 2 ^ m * (2 * X₀') →
      |∑ n ∈ Ico 1 ⌈Y⌉₊, g n| ≤ Kh + C'' * Y ^ ε := by
    intro m
    induction m with
    | zero => intro Y hY hYm; exact hbase Y hY (by simpa using hYm)
    | succ m ih =>
      intro Y hY hYm
      by_cases hsmall : Y < 2 * X₀'
      · exact hbase Y hY hsmall
      push_neg at hsmall
      have hY2 : 0 < Y / 2 := by linarith
      have hIH := ih (Y / 2) hY2 (by rw [pow_succ] at hYm; linarith)
      have hblk := hblock (Y / 2) (by linarith)
      have hsplit : ∑ n ∈ Ico 1 ⌈Y⌉₊, g n =
          ∑ n ∈ Ico 1 ⌈Y / 2⌉₊, g n + ∑ n ∈ blk (Y / 2) 2, g n := by
        rw [blk, show (2 : ℝ) * (Y / 2) = Y by ring]
        exact (Finset.sum_Ico_consecutive g (Nat.one_le_ceil_iff.2 hY2)
          (Nat.ceil_mono (by linarith))).symm
      have hpow : (Y / 2) ^ ε = Y ^ ε / 2 ^ ε := Real.div_rpow hY.le (by norm_num) ε
      rw [hsplit]
      calc |∑ n ∈ Ico 1 ⌈Y / 2⌉₊, g n + ∑ n ∈ blk (Y / 2) 2, g n|
          ≤ |∑ n ∈ Ico 1 ⌈Y / 2⌉₊, g n| + |∑ n ∈ blk (Y / 2) 2, g n| := abs_add_le _ _
        _ ≤ (Kh + C'' * (Y / 2) ^ ε) + C' * (Y / 2) ^ ε := add_le_add hIH hblk
        _ = Kh + (C'' + C') / 2 ^ ε * Y ^ ε := by rw [hpow]; ring
        _ = Kh + C'' * Y ^ ε := by rw [hC''eq]
  have hall : ∀ Y : ℝ, 0 < Y → |∑ n ∈ Ico 1 ⌈Y⌉₊, g n| ≤ Kh + C'' * Y ^ ε := by
    intro Y hY
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Y / (2 * X₀')) (by norm_num : (1 : ℝ) < 2)
    exact hind m Y hY (by rwa [div_lt_iff₀ (by linarith)] at hm)
  refine IsBigO.of_bound (Kh + C'' * 2 ^ ε) (Filter.eventually_atTop.2 ⟨1, fun X hX => ?_⟩)
  have hX0 : 0 ≤ X := by linarith
  set Y : ℝ := ((⌊X⌋₊ + 1 : ℕ) : ℝ) with hYdef
  have hY0 : 0 < Y := by rw [hYdef]; positivity
  have hYX : Y ≤ 2 * X := by
    rw [hYdef]; push_cast; linarith [Nat.floor_le hX0]
  have hT : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      ∑ n ∈ Ico 1 ⌈Y⌉₊, g n := by
    rw [hYdef, Nat.ceil_natCast, Finset.Ico_add_one_right_eq_Icc]
  have hXε : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hYε : Y ^ ε ≤ 2 ^ ε * X ^ ε := by
    rw [← Real.mul_rpow (by norm_num) hX0]
    exact Real.rpow_le_rpow hY0.le hYX hε.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hX0 _), hT]
  have h1 := hall Y hY0
  have h2 : C'' * Y ^ ε ≤ C'' * (2 ^ ε * X ^ ε) := mul_le_mul_of_nonneg_left hYε hC''0
  have h3 : Kh ≤ Kh * X ^ ε := le_mul_of_one_le_right hKh0 hXε
  nlinarith

/-! ### The interface reading at `t = 0` and RH -/

/-- At `t = 0` the symmetric twist of `Λ − 1` is `2 (Λ(n) − 1) n^{-1/2}`, real. -/
theorem psum_symTwist_zero (X : ℝ) :
    RH.Collab.Mellin.psum (RH.Collab.Mellin.symTwist (RH.Collab.Mellin.vonM - 1) 0) X =
      2 * ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  simp only [RH.Collab.Mellin.psum]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [RH.Collab.Mellin.symTwist, Pi.add_apply, RH.Collab.Mellin.twist, Pi.sub_apply, Pi.one_apply,
    RH.Collab.Mellin.vonM, f, Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  ring

/-- **Main theorem (conditional bridge)**: `TwoWidthBound → RiemannHypothesis`. -/
theorem riemannHypothesis_of_twoWidthBound (h : TwoWidthBound) : RiemannHypothesis := by
  apply RH.Collab.Mellin.riemannHypothesis_of_twisted_bound 0
  intro ε hε
  have hT := cutoff_recovery (block_bound h) ε hε
  have e : RH.Collab.Mellin.psum (RH.Collab.Mellin.symTwist (RH.Collab.Mellin.vonM - 1) 0) =
      fun X => 2 * ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
    funext psum_symTwist_zero
  rw [e]
  have h2 : (fun X : ℝ =>
      2 * ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =O[atTop]
      (fun X : ℝ => ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine IsBigO.of_bound 2 (Filter.Eventually.of_forall fun X => ?_)
    rw [norm_mul, Complex.norm_real]
    simp
  exact h2.trans hT

end DesertTargetAudit.V265

#print axioms DesertTargetAudit.V265.abs_sum_vonMangoldt_sub_one_div_le_explicit
#print axioms DesertTargetAudit.V265.riemannHypothesis_of_twoWidthBound
